"""Two joints through a single apex. Implementations of Guides, Landing and FlapRim."""

from fractions import Fraction as Q

from .assemble import SPECIAL, coordinates, vol
from .focus import fits, sweep
from .linear import add, flatten, hom, mul, sub, xyz
from .union import route
from .window import available, crease


def below(x):
    assert x > 0
    return Q(1, 1 << max(1, x.denominator.bit_length() - x.numerator.bit_length() + 1))


def interior(lo, hi):
    assert 0 <= lo < hi <= 1
    d = 2 * below(hi - lo).denominator
    t = Q(int(lo * d) + 1, d)
    assert lo < t < hi
    return t


def apex(p, center):
    """Choose S, then use J + step*S. Each restriction is linear."""
    assert available(p)
    h = tuple(map(hom, p))
    B, Y, Z, W, I, J, K, R, X = (h[i] for i in (2, 6, 5, 4, 11, 10, 9, 8, 7))
    O = hom(center)

    def plane(a, b, c, y):
        s = vol(a, b, c, y)
        assert s
        return lambda v: vol(a, b, c, v) / s

    n = plane(Z, W, I, Y)
    l = plane(K, I, W, J)
    m = plane(X, J, R, Y)
    assert n(K) < 0 and n(J) == 0 and m(I) < 0 and m(J) == 0
    supports = [plane(h[a], h[b], h[d], O) for a, b, _, d in SPECIAL]
    bend = bool(crease(p, 1))
    a, b = (add(B, J), mul(-1, Y)) if bend else (Y, O)
    # Positivity on the two guides must hold in addition to the ten supports.
    e = Q(1, 2)
    for f in supports + [n, m]:
        i, j = f(a), f(b)
        assert i > 0 or (not bend and i == 0 and j > 0)
        if j < 0:
            e = min(e, below(-i / (2 * j)))
    S = add(a, mul(e, b))
    assert min(f(S) for f in supports + [n, m]) > 0
    t = Q(1, 2) if l(S) >= 0 else below(-1 / (2 * l(S)))
    H = add(J, mul(t, S))
    assert min(f(H) for f in supports + [n, m, l]) > 0
    assert H[3] > 0
    return xyz(H), e, dict(lean_bend=bend, apex_step=t)


def pair_of_routes(frames, L, cuts):
    rims = [route(p, L, i, coordinates) for p, i in zip(frames, cuts)]
    assert all(rims)
    e = Q(1, 2)
    while True:
        plans = []
        for (A, B, S, T, O), (R, rho), cut in zip(frames, rims, cuts):
            short = tuple(e * x[3] for x in (A, B, S, O))
            plans.append((A, B, S, T, O, L, R, rho, short, (1, 1, 1 / e, 1), cut, 0))
        if all(fits(z, coordinates) for z in plans):
            return e, plans
        e /= 2


def make(points, apex, tasks):
    O = hom(apex)

    def base(i):
        f, g = tasks[2 * i : 2 * i + 2]
        r = f[3]
        A, B, C, D = (hom(points[a], w * r) for a, w in zip(f[0], (1, *f[2])))
        T = hom(points[g[0][3]], r * g[2][2])
        assert add(A, C) == add(B, D)
        k, l, _, _, m, _, _, _ = f[5]
        return A, B, C, D, T, (1, k, 1 / m, l)

    assert tasks[6][1] == "direct" and tasks[8][1] == "tilted"
    K, R, I, J, Z, low = base(3)
    u, v, d, h = coordinates((K, R, J, O), Z)
    assert v < 0 and d < 0 and h > 0 and u + v > 0 and 1 - d + v > 0
    tau = interior(-v / (1 - d), min(Q(1), u / (1 - d)))
    L = add(add(mul(tau, I), mul(1 - tau, J)), O)
    A, X, Y, S, D, front = base(4)
    k, l, _, _, m, _, z, _ = tasks[8][5]
    a, b, c, w = coordinates((A, X, S, O), D)
    assert a > 0 and c < 0 and w > 0
    # Any positive e with e + m*b > 0 works.
    e = Q(1 << max(0, abs(m * b).numerator.bit_length() - (m * b).denominator.bit_length() + 1))
    assert e + m * b > 0
    B = mul(1 / m, X)
    C = sub(add(B, D), A)
    P = add(add(mul(e, B), D), O)
    E, F, G, H = (add(i, mul(j, P)) for i, j in zip((A, B, C, D), (m, 1, 1, m)))
    outer = [(K, R, J, Z, O), (A, X, S, E, O)]
    spacing, parts = pair_of_routes(outer, L, (2, 3))
    inner = [(C, G, B, mul(1 / m, D), O), (H, E, G, D, O)]
    # The first rim has coefficients that are affine in eta.
    eta = Q(1, 2)
    while True:
        V = add(add(sub(F, A), mul(eta, add(H, E))), O)
        if route(inner[0], V, 1, coordinates):
            break
        eta /= 2
    delta, inside = pair_of_routes(inner, V, (1, 2))
    assert inside[1][6] == add(mul(eta, add(H, E)), O)
    cells6 = list(sweep(parts[0], low))
    cells8 = list(sweep(parts[1], front))
    cells8.append(tuple(map(flatten, (A, B, C, D, E, F, G, H))))
    cells8.extend(sweep(inside[0], (z, k, 1, m * k)))
    cells8.extend(sweep(inside[1], (1 / m, l, 1, k)))
    assert len(cells6) == 54 and len(cells8) == 163
    return {
        3: (
            dict(port=True, tau=tau, spacing=spacing, omitted=2, left=L, right=parts[0][6]),
            cells6,
        ),
        4: (
            dict(
                port=True,
                tilt=e,
                inner_eta=eta,
                inner_spacing=delta,
                spacing=spacing,
                omitted=3,
                left=L,
                right=parts[1][6],
                joint=V,
            ),
            cells8,
        ),
    }
