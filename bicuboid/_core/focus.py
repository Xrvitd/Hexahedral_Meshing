"""The two-seam block with 159 cells. Matches Cone.Layout and Cone.SweepBlocks."""

from fractions import Fraction as Q
from functools import lru_cache

from .linear import add, dot, flatten, mul, sub


def combine(basis, coeffs):
    return tuple(dot(c, coeffs) for c in zip(*basis))


def layout(A, B, D, O, T, m, alpha, lam, e):
    C = sub(add(B, D), A)
    v = min(Q(1, 8), (m - 1) / 8, lam / (8 * (1 + abs(alpha))))
    x = (m / 4 - v + Q(1, 4)) / 2
    assert 0 < v <= Q(1, 8) and x > Q(1, 4) and 4 * (v + x) < m and 4 * alpha * v + lam > 4 * v
    k = m - e * (m * m + m / 4)
    j = e * e * m / ((16 * m + 1) * lam)
    P = add(mul(1 / e, B), add(D, O))
    E, F, G, H = (add(a, mul(c, P)) for a, c in zip((A, B, C, D), (m, 1, 1, m)))
    U = combine((A, B, D, O), (e / 4, v, e * v + e * e * x, 1))
    V = sub(add(U, F), A)
    W = add(V, mul(k, sub(mul(1 / m, D), B)))
    Z = add(U, mul(j, sub(T, E)))
    cap = (A, B, C, D, E, F, G, H)
    plans = [
        (
            C,
            G,
            B,
            mul(1 / m, D),
            O,
            V,
            W,
            k,
            (1, m + 1, 8 / e - m, e * e),
            (1, 1, 8 / (e * m), 1),
            1,
            0,
        ),
        (H, E, D, G, O, U, V, Q(1), (1, 1, 16 * m / e, 1), (1, 8 / e - m, m + 1, e * e), 1, 2),
        (A, mul(m, B), E, T, O, U, Z, j, (16 * m / e, 1 + 16 * m / e, 1, 1), (1, 1, 1, 1), 3, 0),
    ]
    return cap, plans


def seams(hole):
    """The patches whose first step is left open. 0 stands for none, a tuple for several."""
    return hole if isinstance(hole, tuple) else (hole,)


def fits(plan, coordinates):
    """Both layers of each side, including the physical chart and the six-cell ring."""
    A, B, S, T, O, L, R, r, s, t, i, j = plan
    if min(r, L[3], R[3]) <= 0:
        return False
    assert sub(R, L) == mul(r, sub(T, S))

    def signs(v):
        a, b, d, o = v
        return o, a + d, a + b, b

    for active, other, D, steps, hole in ((L, R, S, s, i), (R, L, T, t, j)):
        if min(*steps, steps[1] + steps[2] - steps[0]) <= 0:
            return False
        frame = A, B, D, O
        if min(*(v[3] for v in frame), B[3] + D[3] - A[3]) <= 0:
            return False
        x = coordinates(frame, active)
        y = coordinates(frame, other)
        if any(w <= 0 and (not n or n not in seams(hole)) for n, w in enumerate(signs(x))):
            return False
        after = sub(mul(1 + dot(steps, x), y), mul(dot(steps, y), x))
        if min(signs(after)) <= 0:
            return False
        if active == L and any(x[2] * y[h] <= x[h] * y[2] for h in (0, 1, 3)):
            return False
    return True


def patch(a, b, o):
    x = add(a, o)
    y = add(mul(2, b), o)
    z = add(b, mul(2, o))
    v = combine((a, b, o), (21, 14, 13))
    w = combine((a, b, o), (15, 10, 23))
    return [(a, b, y, v), (x, w, z, o), (a, v, w, x), (v, y, z, w)]


def sweep(plan, weights):
    A, B, S, T, O, L, R, r, s, t, i, j = plan
    a, b, d, o = [tuple(Q(u == v) for u in range(4)) for v in range(4)]
    c = sub(add(b, d), a)
    rr, bb, cc, dd = (mul(w, u) for w, u in zip(weights, (a, b, c, d)))

    @lru_cache(None)
    def path(x):
        y = combine((A, B, S, O), x)
        z = combine((A, B, T, O), x)
        f = dot(x, s)
        g = dot(x, t)
        u = add(y, mul(f, L))
        v = add(z, mul(g, R))
        mid = add(u, mul(g + x[2] / r, R))
        assert mid == add(v, mul(f + x[2] / r, L))
        assert min(y[3], u[3], mid[3], v[3], z[3]) > 0
        return tuple(map(flatten, (y, u, mid, v, z)))

    for n, panels in enumerate(
        ([(a, b, c, d)], patch(cc, bb, o), patch(cc, dd, o), patch(rr, dd, o))
    ):
        for face in panels:
            columns = list(map(path, face))
            for h in range(4):
                if n and ((h == 0 and n in seams(i)) or (h == 3 and n in seams(j))):
                    continue
                yield tuple(col[k] for k in (h, h + 1) for col in columns)
    rim = [rr, bb, add(mul(2, bb), o), add(bb, mul(2, o)), o, add(rr, o)]
    for u, v in zip(rim, rim[1:] + rim[:1]):
        yield path(u)[:4] + path(v)[:4]


def make(axes, T, args, coordinates):
    k, l, _, _, m, _, z, _ = args
    alpha, beta, d, gamma = coordinates(axes, T)
    assert d < 0 and m > 1
    # Cone.Sweep.Layout.blocks proves all six tests hold in a right
    # neighborhood of 0. Only exact rational comparisons are used here.
    e = Q(1, 2)
    while True:
        cap, plans = layout(*axes, T, m, alpha, -d, e)
        if all(fits(p, coordinates) for p in plans):
            break
        e /= 2
    info = dict(epsilon=e, disk_parameter=m, transverse=(alpha, beta, d, gamma))
    colors = ((z, k, 1, m * k), (1 / m, l, 1, k), (1, k, 1 / m, l))
    groups = [[tuple(map(flatten, cap))]] + [list(sweep(p, w)) for p, w in zip(plans, colors)]
    assert list(map(len, groups)) == [1, 54, 50, 54]
    return info, groups
