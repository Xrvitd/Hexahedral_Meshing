"""Cross-check against direct physical-coordinate formulas, without evaluating a table.

Cap data, diagonal ratios and the tree weights come from the input schedule.
All internal coordinates and cell incidences below are built independently of
the symbolic generator and the assembler's charts. The comparison includes
every face on every cell, up to indexing and cyclic order.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm

from .precise import integer


class V(tuple):
    def __add__(s, r):
        return V(x + y for x, y in zip(s, r))

    def __sub__(s, r):
        return V(x - y for x, y in zip(s, r))

    def __mul__(s, u):
        return V(x * u for x in s)

    __rmul__ = __mul__

    def __truediv__(s, u):
        return s * Q(1, u)


def hom(x):
    return V((*x, Q(1)))


def edges(xs):
    return zip(xs, xs[1:] + xs[:1])


def four(r, b, o):
    x = (r + o) / 2
    y = (2 * b + o) / 3
    z = (b + 2 * o) / 3
    i = (21 * r + 14 * b + 13 * o) / 48
    j = (15 * r + 10 * b + 23 * o) / 48
    return [(r, b, y, i), (x, j, z, o), (r, i, j, x), (i, y, z, j)]


def solve(axes, x):
    # Four ordinary Gauss-Jordan pivots over Q.
    rows = list(map(list, zip(*axes, x)))
    for i in range(4):
        j = next(j for j in range(i, 4) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [t / rows[i][i] for t in rows[i]]
        for j in range(4):
            if j != i:
                rows[j] = [u - rows[j][i] * v for u, v in zip(rows[j], rows[i])]
    return V(a[-1] for a in rows)


a, b, s, o = [V(Q(i == j) for i in range(4)) for j in range(4)]
c = b + s - a


def sweep(A, B, S, T, O, plates, walk):
    @lru_cache(None)
    def path(x):
        u, v, q, w = x
        src = u * A + v * B + q * S + w * O
        dst = u * A + v * B + q * T + w * O
        return walk(src, dst, sum(x), q), q == 0

    for f in [(a, b, c, s)] + plates:
        ps = [path(x) for x in f]
        for i in range(4):
            yield [p[k] for k in (i, i + 1) for p, _ in ps]
        for (p, on), (r, other) in edges(ps):
            if on and other:
                yield p[:4] + r[:4]


def joined(A, B, S, T, O, k, l, m):
    u, v, h, w = solve((A, B, S, O), T)
    assert h < 0
    x, y, z = (t / (1 - h) for t in (u, v, w))
    cross = (T - h * S) / (1 - h)
    r = 1 + abs(x) + abs(y) + abs(z)
    dep = 4 * (1 + 4 * r + x + y + z)
    K = dep * (A + B + O)

    def walk(src, dst, n, q):
        t = n / (24 * dep)
        return [
            src,
            src + t * (K + S - cross),
            src + q * (K + cross - S) + 2 * t * K,
            dst + t * (K + T - cross),
            dst,
        ]

    return sweep(
        A, B, S, T, O, four(c / m, k * b, o) + four(c / m, l * s, o) + four(a, l * s, o), walk
    )


def interlocked(A, B, S, T, O, left, right, offset, left_steps, right_steps, plates, skip):
    # Compute spacings as linear forms in the physical homogeneous basis.
    one = V(left_steps)
    two = V(right_steps)

    def amount(x, axes, step):
        return sum(v * w for v, w in zip(solve(axes, x), step))

    @lru_cache(None)
    def path(x):
        u, v, q, w = x
        p = u * A + v * B + q * S + w * O
        r = u * A + v * B + q * T + w * O
        h = amount(p, (A, B, S, O), one)
        j = amount(r, (A, B, T, O), two)
        l = p + h * left
        d = r + j * right
        z = d + (h + q / offset) * left
        assert z == l + (j + q / offset) * right
        return [p, l, z, d, r]

    for g, plate in enumerate([[(a, b, c, s)]] + plates):
        for f in plate:
            ps = [path(x) for x in f]
            for i in range(4):
                if (g, i) != skip and (g, i) not in skip:
                    yield [p[k] for k in (i, i + 1) for p in ps]
            for x, y in edges(f):
                if x[2] == y[2] == 0:
                    yield path(x)[:4] + path(y)[:4]


def layer_points(points, center, side, query=None, opening=None):
    # Independent computation. Normalize C by elimination, then get the
    # weights of the two opposite support planes by their own bases.
    ids = (3, 2, 1, 0, 7, 6, 5, 4) if side != "bottom" else (9, 8, 11, 10, 5, 4, 7, 6)
    raw = list(map(hom, points))
    A, B, C, D, X, Y, Z, W = [raw[i] for i in ids]
    O = hom(center)
    r, s, t, h = solve((A, B, D, O), C)
    assert h == 0 and r < 0 and min(s, t) > 0
    B, C, D = (-s / r) * B, (-1 / r) * C, (-t / r) * D
    assert A + C == B + D
    X, Y, Z, W = [v / solve((A, B, D, O), v)[3] for v in (X, Y, Z, W)]

    def side_pair(A, B, X, Y):
        p, q, _, l = solve((A, B, X, O), Y)
        assert l == 0 and p < 0 < q
        return -p, q

    ca, cb = side_pair(A, B, X, Y)
    rb, rc = side_pair(B, C, Y, Z)
    cc, cd = side_pair(C, D, Z, W)
    rd, ra = side_pair(D, A, W, X)
    k = ca - ra
    assert k == cb - rb == cc - rc == cd - rd
    xi = (min(ca, cb) + max(Q(0), k)) / 2
    u = (1 - xi / ca) / (xi - k)
    v = (1 - xi / cb) / (xi - k)
    if query is not None:
        # Evaluate the pullback of the new cap plane on the requested vectors.
        def level(x):
            return (
                solve((A, B, D, O), x)[3]
                + u * solve((A, B, C, Y), x)[0]
                + v * solve((B, D, A, W), x)[0]
            )

        return list(map(level, query))
    s = t = Q(0)
    if side in ("sync", "anticipate", "fan"):
        if side == "anticipate":
            dY, dZ = layer_points(points, center, "bottom", (Y, Z))
        else:
            # The opposite edge is the line through 9,10. Find how the
            # two waist representatives project onto its annihilator.
            dY = solve((Y, raw[9], raw[10], O), Y)[0]
            dZ = solve((Y, raw[9], raw[10], O), Z)[0]
        assert dY > 0 and dZ > 0
        q = (1 + cb * v) / dY
        r = (1 + cc * v) / dZ
        s = (max(q, r) - q) * dY / (cb - k)
        t = (max(q, r) - r) * dZ / (cc - k)

    def n(x):
        return (
            u * solve((A, B, C, Y), x)[0]
            + v * solve((B, D, A, W), x)[0]
            + s * solve((A, C, D, Z), x)[0]
            + t * solve((C, A, B, X), x)[0]
        )

    L = (2 + abs(cb * B[3] - Y[3]) + abs(cd * D[3] - W[3])) * O
    if side == "fan":
        # Reconstruct the second center from the recorded positive scalar.
        x = raw[10] + opening * ((1 + n(Y)) * B - (1 + n(B)) * Y - Z)
        assert x[3] > 0 and opening > 0
        apex = x / x[3]
        height = solve((A, B, D, O), apex)[3]
        L = (1 + 1 / height + abs(ca * A[3] - X[3]) + abs(cc * C[3] - Z[3])) * apex
    inner = [x + n(x) * L for x in raw]
    for i, p, x in zip(ids, (A, B, C, D), (X, Y, Z, W)):
        inner[i] = (1 + n(x)) * p + n(p) * (L - x)
    assert all(t[3] > 0 for t in inner)
    result = tuple(tuple((p / p[3])[:3]) for p in inner)
    return (result, apex) if side == "fan" else result


def bridged(points, O, e):
    # Use four independent linear constraints for the four offsets. The
    # input starts with the opposite rotation from the Lean array.
    raw = list(map(hom, points))

    def lift(t, x):
        return x / solve((*t, O), x)[3]

    A = [lift(raw[8:11], x) for x in raw[:4]]
    W = [lift(raw[:3], x) for x in raw[4:8]]
    U = [lift(raw[:3], x) for x in raw[8:]]
    rows = []
    rhs = []
    for i in range(4):
        j = (i + 1) % 4
        basis = U[i], U[j], W[i], O

        def w(x):
            return solve(basis, x)[2]

        r = [Q(0)] * 4
        r[i] = w(W[i] - U[i])
        r[j] = w(U[j] - W[j])
        rows.append(r)
        rhs.append(w(A[i] - A[j]))
    try:
        z = solve(list(zip(*rows)), rhs)
    except StopIteration:
        rows[3] = [Q(1), Q(0), Q(0), Q(0)]
        rhs[3] = Q(0)
        z = solve(list(zip(*rows)), rhs)
    V = [a + t * (u - w) for a, t, u, w in zip(A, z, U, W)]
    inner = (
        [w - e * a + 2 * O for a, w in zip(A, W)]
        + [w - e * a + O for a, w in zip(A, W)]
        + [u - e * v + O for u, v in zip(U, V)]
    )
    apex = inner[5] + inner[7] + O
    assert e > 0 and all(x[3] > 0 for x in inner)
    return tuple(tuple((v / v[3])[:3]) for v in inner), apex / apex[3]


def crowned(points, O, e):
    # Recover the ratio via a basis on the lower sector, and the weights via
    # two different four-vector decompositions. No assembler data is used.
    P = tuple(map(hom, points))
    beta, minus, delta, zero = solve((P[5], P[9], P[10], O), P[6])
    assert zero == 0 and min(beta, -minus, delta, e) > 0

    def advance(X):
        a = solve((P[0], P[1], P[5], P[6]), X)[3]
        b = solve((P[2], P[3], P[6], P[5]), X)[3]
        v = X + (beta * a + b) * O
        return v / v[3]

    T = tuple(map(advance, P[:8]))
    cells = [
        [P[j] for j in q] + [T[j] for j in q]
        for q in ((0, 1, 2, 3), (0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7))
    ]
    cells.append(list(T))
    H = P[10] + e * T[6] - e * P[6] - e * P[5]
    assert H[3] > 0
    return tuple(v[:3] for v in T[4:] + P[4:]), cells, H / H[3]


def exposed(points, center, sides, pairs):
    O = hom(center)
    from .shell import QUADS

    slabs = []
    for side in sides:
        if side == "crown":
            points, added, O = crowned(points, O, Q(pairs[0]["opening"]))
            slabs.extend(added)
            continue
        if side == "bridge":
            next_pts, O = bridged(points, O, Q(pairs[0]["bridge_step"]))
        elif side == "fan":
            next_pts, O = layer_points(points, O[:3], side, opening=Q(pairs[0]["opening"]))
        else:
            next_pts = layer_points(points, center, side)
        for face in QUADS:
            slabs.append([hom(row[i]) for row in (points, next_pts) for i in face])
        points = next_pts
    return points, slabs, O


def focused(A, B, C, D, O, T, k, l, m, z, e):
    # Reverse the second frame relative to the assembly routine. The
    # third panel is omitted on the near side in this indexing.
    alpha, _, d, _ = solve((A, B, D, O), T)
    assert d < 0 and m > 1 and e > 0
    v = min(Q(1, 8), (m - 1) / 8, -d / (8 * (1 + abs(alpha))))
    x = (m + 1 - 4 * v) / 8
    P = B / e + D + O
    E, F, G, H = A + m * P, B + P, C + P, D + m * P
    U = e * A / 4 + v * B + e * (v + e * x) * D + O
    V = U + F - A
    rate = m * (1 - e * (m + Q(1, 4)))
    scale = -m * e * e / (d * (1 + 16 * m))
    W = V + rate * (D / m - B)
    Z = U + scale * (T - E)
    yield [A, B, C, D, E, F, G, H]
    yield from interlocked(
        C,
        G,
        B,
        D / m,
        O,
        V,
        W,
        rate,
        (1, m + 1, 8 / e - m, e**2),
        (1, 1, 8 / (m * e), 1),
        [four(c, k * b, o), four(c, m * k * s, o), four(z * a, m * k * s, o)],
        (1, 0),
    )
    yield from interlocked(
        E,
        H,
        A,
        F,
        O,
        U,
        V,
        Q(1),
        (1, 1, 16 * m / e, 1),
        (8 / e - m, 1, 8 / e, e**2),
        [four(b / m, k * c, o), four(s, k * c, o), four(s, l * a, o)],
        ((3, 0), (2, 3)),
    )
    yield from interlocked(
        A,
        m * B,
        E,
        T,
        O,
        U,
        Z,
        scale,
        (16 * m / e, 16 * m / e + 1, 1, 1),
        (1, 1, 1, 1),
        [four(c / m, k * b, o), four(c / m, l * s, o), four(a, l * s, o)],
        (3, 0),
    )


def paired_rim(A, B, S, T, O, L, e, plates, cut):
    # Eliminate the third coordinate to find the crossing on the rim.
    i, j, rho, w = solve((A, B, S - T, O), L)
    assert min(i, j, rho, w, e) > 0
    R = i * A + j * B + w * O
    assert R == L + rho * (T - S)
    yield from interlocked(
        A,
        B,
        S,
        T,
        O,
        L,
        R,
        rho,
        (e * A[3], e * B[3], e * S[3], e * O[3]),
        (1, 1, 1 / e, 1),
        plates,
        (cut, 0),
    )


def port_back(A, B, C, D, O, S, k, l, m, z, row, L):
    w = Q(row["tilt"])
    u = Q(row["inner_eta"])
    e = Q(row["inner_spacing"])
    P = w * B + D + O
    E, F, G, H = A + m * P, B + P, C + P, D + m * P
    yield from paired_rim(
        A,
        m * B,
        S,
        E,
        O,
        L,
        Q(row["spacing"]),
        [four(c / m, k * b, o), four(c / m, l * s, o), four(a, l * s, o)],
        3,
    )
    yield [A, B, C, D, E, F, G, H]
    V = F - A + u * (E + H) + O
    assert V == V_check(row["joint"])
    yield from paired_rim(
        C,
        G,
        B,
        D / m,
        O,
        V,
        e,
        [four(c, k * b, o), four(c, m * k * s, o), four(z * a, m * k * s, o)],
        1,
    )
    yield from paired_rim(
        H, E, G, D, O, V, e, [four(c, l * b, o), four(c, k * s, o), four(a / m, k * s, o)], 2
    )


def V_check(t):
    return V(map(Q, t))


def four_sweeps(P, O, tasks, row):
    # The anchor on the first sweep is reconstructed from Q and
    # the other poles are found by following physical differences.
    T, e, z0, r8, r9, eps = (Q(row[u]) for u in ("T", "e", "raise_by", "free8", "free9", "step"))
    assert min(T, e, z0, r8, r9, eps) > 0

    def axes(j):
        f, g = tasks[j : j + 2]
        pos = [w * f[3] * P[i] for i, w in zip(f[0], (1, *f[2]))]
        return *pos, g[2][2] * f[3] * P[g[0][3]]

    K, R, I, J, Z = axes(6)
    A, X, Y, S, D = axes(8)
    a6, b6, _, _, m6, _, _, _ = tasks[6][5]
    k, l, _, _, m, _, w, _ = tasks[8][5]
    B = X / m
    C = B + D - A
    W = R + Z - K
    i = I[3] / A[3]
    h = i * C[3] / W[3]
    assert I == i * A and W * h == C * i
    s9 = 2 * T / (1 + 2 * h)
    y = 1 / m
    x = (s9 + 1 + y) / s9
    g = (h - T) / (x + y)
    k18 = m * e + 1 + y * g
    roof = x * A + y * B + e * D + O
    E, F, G, H = A + m * roof, B + roof, C + roof, D + m * roof
    Q0 = (1 + e * g) * D + ((m + 1) * e - T) * A + (g + z0) * O
    L = Q0 - (h / i) * (Z - J)
    U = L + k18 * (F - A)
    N = Q0 + s9 * (B - D / m)
    s8 = solve((A, X, E - S, O), U)[2]
    V0 = U - s8 * (E - S)
    assert s8 > 0 and solve((A, X, S, O), V0)[2] == 0
    ell = (2 * m) / (k18 - m * e + g)

    def block(a0, b0, c0, d0, first, second, rho, fs, gs, red, blue, red2, blue2, left, right):
        def moves(f, l):
            return tuple(v + eps * y[3] for v, y in zip(f + (0,), (a0, b0, l, O)))

        return interlocked(
            a0,
            b0,
            c0,
            d0,
            O,
            first,
            second,
            rho,
            moves(fs, c0),
            moves(gs, d0),
            [
                four(red2 * c, blue * b, o),
                four(red2 * c, blue2 * s, o),
                four(red * a, blue2 * s, o),
            ],
            ((left, 0), (right, 3)),
        )

    yield from block(
        K,
        R,
        J,
        Z,
        L,
        Q0,
        h / i,
        (R[3] / D[3], R[3] / D[3], 2 * i / T),
        (0, 0, i / T),
        1,
        a6,
        1 / m6,
        b6,
        1,
        1,
    )
    yield [A, B, C, D, E, F, G, H]
    yield from block(
        A, X, S, E, V0, U, s8, (0, 0, r8), (0, m**2 * ell, m * ell), 1, k, 1 / m, l, -1, 2
    )
    yield from block(
        C, G, B, D / m, N, Q0, s9, (0, 0, r9), (h / T, h / T, 0), w, k, 1, m * k, -1, 3
    )
    yield from block(
        H, E, G, D, U, L, k18, (0, m * ell, ell), (0, 2 / T - 1, 1), 1 / m, l, 1, k, 1, 2
    )


def direct(points, schedule, mode, mask, sides=(), pairs=()):
    original = list(map(hom, points))
    O = sum(original[1:], original[0]) / len(original)
    if mode == "halves":
        yield original[:8]
        yield original[4:]
        return
    points, slabs, O = exposed(points, O[:3], sides, pairs)
    yield from slabs
    P = list(map(hom, points))
    if pairs and "window" in pairs[0]:
        k = Q(pairs[0]["window"])
        assert 0 <= k < 1
        if "apex_step" in pairs[0]:
            j = Q(pairs[0]["apex_step"])
            U = P[10] + P[2] - k * P[6] if pairs[0]["lean_bend"] else P[6] + k * O
            H = P[10] + j * U
            O = H / H[3]
        elif k:
            O = (P[10] + P[2] - k * P[6]) / (2 - k)
    tasks = list(schedule(points, "directed" if pairs else mode, mask))
    for i in range(0, 10, 2):
        f, branch, (db, dc, dd), r, _, (k, l, _, _, m, _, z, _) = tasks[i]
        g, _, (b2, c2, d2), _, _, _ = tasks[i + 1]
        A, B, C, D = (w * r * P[j] for w, j in zip((1, b2, c2, d2), g))
        S = dd * r * P[f[3]]
        if pairs and "trident" in pairs[i // 2]:
            assert i in (6, 8)
            if i == 6:
                for key in ("T", "e", "raise_by", "free8", "free9", "step"):
                    assert pairs[3][key] == pairs[4][key]
                yield from four_sweeps(P, O, tasks, pairs[3])
            continue
        if pairs and "port" in pairs[i // 2]:
            row = pairs[i // 2]
            if i == 6:
                assert branch == "direct"
                u = Q(row["tau"])
                L = u * (B + S - A) + (1 - u) * S + O
                assert 0 < u < 1 and L == V_check(row["left"])
                yield from paired_rim(
                    A,
                    B,
                    S,
                    D,
                    O,
                    L,
                    Q(row["spacing"]),
                    [four(c / m, k * b, o), four(c / m, l * s, o), four(a, l * s, o)],
                    2,
                )
            else:
                assert i == 8 and L == V_check(row["left"]) and branch == "tilted"
                yield from port_back(A, B, C, D, O, S, k, l, m, z, row, L)
            continue
        if branch == "direct":
            assert db == b2
            if pairs and "omitted" in pairs[i // 2]:
                row = pairs[i // 2]
                e = Q(row["spacing"])
                eta = Q(row["eta"])
                if i == 0:
                    L = B + O + eta * (dc * r * P[f[2]] - 2 * C)
                assert i in (0, 4) and e > 0 and eta > 0
                # Solve for the point on the common triangle using a separate basis.
                rho = -solve((A, B, D - S, O), L)[2]
                R = L + rho * (D - S)
                assert rho > 0
                yield from interlocked(
                    A,
                    B,
                    S,
                    D,
                    O,
                    L,
                    R,
                    rho,
                    (e * A[3], e * B[3], e * S[3], e * O[3]),
                    (1, 1, 1 / e, 1),
                    [four(c / m, k * b, o), four(c / m, l * s, o), four(a, l * s, o)],
                    (1 if i == 0 else 2, 0),
                )
            else:
                yield from joined(A, B, S, D, O, k, l, m)
            continue
        if pairs and m > 1:
            yield from focused(A, B, C, D, O, S, k, l, m, z, Q(pairs[i // 2]["epsilon"]))
            continue
        U = A + B + C + D + O
        E, F, G, H = A + m * U, B + U, C + U, D + m * U
        yield from joined(A, m * B, S, E, O, k, l, m)
        yield [A, B, C, D, E, F, G, H]
        ratio = m / (1 + m)
        small = ratio * (A + B + 2 * D + 2 * O) / 8
        common = F - A + small
        far = common + ratio * (D / m - B)
        q = 1 + m
        height = 16 * q * q / m
        yield from interlocked(
            C,
            G,
            B,
            D / m,
            O,
            common,
            far,
            ratio,
            (q, q, height, 1),
            (1, 1, height, 1),
            [four(c, k * b, o), four(c, m * k * s, o), four(z * a, m * k * s, o)],
            (1, 0),
        )
        yield from interlocked(
            E,
            H,
            A,
            F,
            O,
            small,
            common,
            Q(1),
            (1, 1, 6 + 4 * m, 1),
            (height - m, 1, height, 1),
            [four(b / m, k * c, o), four(s, k * c, o), four(s, l * a, o)],
            (2, 3),
        )


@lru_cache(None)
def canon(v):
    D = lcm(*(x.denominator for x in v))
    q = [int(D * x) for x in v]
    assert q[-1] > 0
    g = gcd(*q)
    return tuple(x // g for x in q)


def key(cell):
    sides = ((0, 1, 2, 3), (4, 5, 6, 7), (0, 1, 4, 5), (1, 2, 5, 6), (2, 3, 6, 7), (3, 0, 7, 4))
    return frozenset(frozenset(cell[i] for i in face) for face in sides)


def check(
    points,
    schedule,
    mesh,
    mode="adaptive",
    mask=None,
    sides=(),
    permutation=tuple(range(12)),
    pairs=(),
):
    points = tuple(points[i] for i in permutation)
    lines = iter(mesh.splitlines())
    n, m = map(int, next(lines).split())
    rows = [tuple(map(integer, next(lines).split())) for i in range(n)]
    blocks = Counter(key([rows[j] for j in map(int, row.split())]) for row in lines)
    closed = Counter(
        key(list(map(canon, cell))) for cell in direct(points, schedule, mode, mask, sides, pairs)
    )
    assert len(blocks) == len(closed) == m and blocks == closed
    canon.cache_clear()
