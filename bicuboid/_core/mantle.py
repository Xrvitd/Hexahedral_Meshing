"""A ten-cell layer tunes a cap ratio. All calculations use exact fractions."""

from itertools import combinations

from .assemble import SPECIAL, coordinates, plan, ratios, vol
from .linear import Q, add, dot, hom, mul, sub, xyz

TOP = (3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8)
BOTTOM = (9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2)
ENDS = {"top": TOP, "bottom": BOTTOM}
MODES = ("joint", "adaptive", "mantle", "twin", "compass", "triple", "halves", "auto")


def opened(points, side):
    a, b, _, d, x, *_ = ENDS[side]
    return bool(vol(*(hom(points[i]) for i in (a, b, d, x))))


def side_coeff(A, B, X, Y):
    """Solve r A - s B = X - Y using a nonsingular two-coordinate minor."""
    z = sub(X, Y)
    for i, j in combinations(range(4), 2):
        h = A[i] * B[j] - A[j] * B[i]
        if h:
            r = (z[i] * B[j] - z[j] * B[i]) / h
            s = (z[i] * A[j] - z[j] * A[i]) / h
            assert r > 0 and s > 0 and sub(mul(r, A), mul(s, B)) == z
            return r, s
    raise ValueError("Coincident cap vertices")


def frame(points, center, side):
    order = ENDS[side]
    raw = [points[i] for i in order]
    O = hom(center)
    A, B, C, D = [hom(p, w) for p, w in zip(raw[:4], (Q(1), *ratios(raw[:4])))]
    den = vol(A, B, D, O)

    def level(x):
        h = vol(A, B, D, hom(x)) / den
        if h <= 0:
            raise ValueError("Cap and waist must have strict separation for a turn.")
        return hom(x, 1 / h)

    X, Y, Z, W = map(level, raw[4:8])
    a, b = side_coeff(A, B, X, Y)
    e, g = side_coeff(B, C, Y, Z)
    c, d = side_coeff(C, D, Z, W)
    i, j = side_coeff(D, A, W, X)
    k = b - e
    assert k == c - g == d - i == a - j
    P = sub(mul(a, A), X)
    R = sub(mul(c, C), Z)
    assert R == add(P, mul(k, sub(D, A)))
    xi = (max(k, Q(0)) + min(a, b)) / 2
    u, v = ((y - xi) / (y * (xi - k)) for y in (a, b))
    assert min(u, v, 1 + k * u, 1 + k * v) > 0
    assert (1 + k * u) * a * (1 + b * v) == (1 + k * v) * b * (1 + a * u)
    L = mul(2 + abs(P[3]) + abs(R[3]), O)
    return dict(
        order=order,
        cap=(A, B, C, D),
        waist=(X, Y, Z, W),
        coefficients=(a, b, c, d),
        kappa=k,
        xi=xi,
        u=u,
        v=v,
        P=P,
        Q=R,
        L=L,
    )


def turn(points, center, side):
    main = "bottom" if side == "bottom" else "top"
    data = frame(points, center, main)
    order = data["order"]
    A, B, C, D = data["cap"]
    X, Y, Z, W = data["waist"]
    a, b, c, d = data["coefficients"]
    k, u, v, P, R, L = (data[x] for x in ("kappa", "u", "v", "P", "Q", "L"))
    s = t = Q(0)
    if side in ("sync", "anticipate", "fan"):
        assert k <= 0
        if side == "anticipate":
            far = frame(points, center, "bottom")
            e, _, _, h = far["coefficients"]
            m = far["u"]
            x, _, _, w = far["waist"]
            alpha, beta = (1 + e * m) * w[3] / Y[3], (1 + h * m) * x[3] / Z[3]
        else:
            j = ratios([points[i] for i in SPECIAL[5]])[0]
            alpha, beta = 1 / Y[3], j / Z[3]
        assert min(alpha, beta) > 0
        ca = alpha * (1 + b * v)
        cb = beta * (1 + c * v)
        s = (max(ca, cb) - ca) / ((b - k) * alpha)
        t = (max(ca, cb) - cb) / ((c - k) * beta)
        assert min(s, t) == 0
        data["target"] = (alpha, beta)
    p, q, r, w = a * u + (a - k) * s, b * v + (b - k) * s, c * v + (c - k) * t, d * u + (d - k) * t
    if "target" in data:
        assert (1 + q) * alpha == (1 + r) * beta

    # Evaluate the linear form by its values on A, B, D, X.
    def n(x):
        return dot((u + s, v + s, u + t, p), coordinates((A, B, D, X), x))

    assert n(P) == k * s and n(R) == k * t and n(hom(center)) > 0
    assert (n(X), n(Y), n(Z), n(W)) == (p, q, r, w)
    if side == "fan":
        # In the flat end, the three sectors around point 10 fill a plane.
        # The leading vector pulls the common apex into the positive side
        # of every support through this point. See Cone.LowAim and LowMove.
        assert not opened(points, "bottom")
        lead = sub(mul(1 + q, B), mul(v + s, Y))
        aim = sub(sub(lead, Y), Z)
        faces = [[hom(points[i]) for i in (h, j, l)] for h, j, _, l in SPECIAL]
        O = hom(center)
        e = Q(1, 2)
        while True:
            H = add(hom(points[10]), mul(e, aim))
            if H[3] > 0 and n(H) > 0 and all(vol(*face, H) * vol(*face, O) > 0 for face in faces):
                break
            e /= 2
        new = xyz(H)
        level = vol(A, B, D, hom(new)) / vol(A, B, D, O)
        assert level > 0
        L = mul(1 + 1 / level + abs(P[3]) + abs(R[3]), hom(new))
        data.update(apex=new, opening=e, L=L)
    result = [None] * 12
    for ix, U, steps, offset, V in zip(
        order, (A, B, C, D), (u, v, v, u), (s, s, t, t), (P, P, R, R)
    ):
        result[ix] = xyz(add(mul(1 - k * offset, U), mul(steps + offset, add(V, L))))
    for ix in order[4:]:
        H = hom(points[ix])
        wt = n(H)
        assert wt > 0
        result[ix] = xyz(add(H, mul(wt, L)))
    assert list(plan(result, "adaptive"))[0 if main == "top" else 3][-1]
    return tuple(result), dict(
        data, side=side, s=s, t=t, n_at_input=[n(hom(x)) for x in points], inner=result
    )


def agree(points):
    return sum(int(row[-1]) << i for i, row in enumerate(plan(points, "adaptive")))


IDENTITY = tuple(range(12))
MIRROR = (1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10)
QUARTER = (3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10)
SWAP = (10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1)


def reorder(items, perm):
    return tuple(items[i] for i in perm)


def headings(points, center, top, bot):
    for ok, perm in ((top, IDENTITY), (bot, SWAP)):
        if not ok:
            continue
        if frame(reorder(points, perm), center, "top")["kappa"] > 0:
            perm = reorder(perm, QUARTER)
        yield perm


def choose(points, center, mode, mask):
    if mode not in MODES:
        raise ValueError("Unknown assembly mode.")
    if mode in ("adaptive", "joint"):
        return points, [], mask, IDENTITY
    if mask is not None:
        raise ValueError("Manual selection is only available for adaptive.")
    top, bot = opened(points, "top"), opened(points, "bottom")
    if not top and not bot:
        raise ValueError("Neither cap can be turned.")
    if mode in ("twin", "triple") and not (top and bot):
        raise ValueError("Two turns require both caps to be separated from the waist.")

    def candidate(order, steps, forced=None):
        p = reorder(points, order)
        layers = []
        at = center
        for name in steps:
            if name == "crown":
                from .crown import crown

                p, g = crown(p, at)
            elif name == "bridge":
                from .bridge import bridge

                p, g = bridge(p, at)
                if p is None:
                    return None
                at = g["apex"]
            else:
                p, g = turn(p, at, name)
            layers.append(g)
        m = agree(p)
        if "anticipate" in steps:
            assert m & 13 == 13
        if "sync" in steps or "fan" in steps:
            assert m & 5 == 5
        if forced is not None:
            assert not forced & ~m
            m = forced
        return p, layers, m, order

    if mode == "mantle":
        return candidate(IDENTITY, ["top" if top else "bottom"], 1 if top else 8)
    if mode == "twin":
        return candidate(IDENTITY, ["top", "bottom"], 9)
    ways = headings(points, center, top, bot)
    if mode == "compass":
        return candidate(next(ways), ["sync"], 5)
    if mode == "triple":
        return candidate(next(ways), ["anticipate", "bottom"], 13)
    options = [candidate(IDENTITY, [])]
    if top:
        options.append(candidate(IDENTITY, ["top"]))
    if bot:
        options.append(candidate(IDENTITY, ["bottom"]))
    if top and bot:
        options.append(candidate(IDENTITY, ["top", "bottom"]))
    for order in ways:
        if not (top and bot):
            for _ in range(4):
                for perm in (order, reorder(order, MIRROR)):
                    options.append(candidate(perm, ["crown"]))
                order = reorder(order, QUARTER)
            continue
        side = "sync"
        options.append(candidate(order, [side]))
        options.append(candidate(reorder(order, MIRROR), [side]))
        from .window import available, crease

        cand = candidate(order, ["anticipate", "bottom"])
        if not available(cand[0]) and frame(reorder(points, order), center, "bottom")["kappa"] <= 0:
            # SkewBar.skew_free excludes simultaneous blockage at opposite edges.
            order = reorder(reorder(order, QUARTER), QUARTER)
            cand = candidate(order, ["anticipate", "bottom"])
            assert available(cand[0])
        options.append(cand)

    def size(z):
        rows = plan(z[0], "directed", z[2])
        port = bool(z[1] and z[1][-1].get("port"))
        tight = sum(
            not direct and left[0] > right[0]
            for _, _, left, right, direct in (rows[:4] if port else rows)
        )
        window = bool(z[1] and z[1][-1].get("window"))
        return (
            835
            - 109 * z[2].bit_count()
            + sum(6 if l["side"] == "crown" else 10 for l in z[1])
            - 8 * int(port)
            - 8 * tight
            - 8 * int(window or any(l["side"] in ("fan", "crown") for l in z[1]))
        )

    for p, ls, m, perm in options:
        if top and bot and ls and ls[0]["side"] == "anticipate" and available(p):
            assert all(
                not bool(crease0) == (not bool(crease1))
                for crease0, crease1 in (
                    (crease(reorder(points, perm), i), crease(p, i)) for i in range(4)
                )
            )
            ls[-1]["window"] = True
            if not m & 16:
                ls[-1]["port"] = True
    return min(options, key=size)
