"""Two adjacent matched pairs with a common first step. All tests are rational."""

from fractions import Fraction as Q

from .focus import fits, sweep
from .linear import add, hom, mul, sub


def route(frame, L, cut, coordinates):
    A, B, S, T, O = frame
    vec = (A, B, S, O)
    a, b, d, o = coordinates(vec, L)
    if min(d, o, L[3]) <= 0:
        return None
    if any(w <= 0 and j != cut for j, w in enumerate((a + d, a + b, b), 1)):
        return None
    other = coordinates(vec, T)[2]
    assert other < 0
    rho = d / (1 - other)
    R = add(L, mul(rho, sub(T, S)))
    u, v, z, w = coordinates(vec, R)
    assert z == 0
    if min(u, v, w) <= 0:
        return None
    return R, rho


def make(points, apex, tasks, opening, coordinates):
    frames = {}
    colors = {}
    O = hom(apex)
    for i in (0, 2):
        f, g = tasks[2 * i : 2 * i + 2]
        assert f[1] == g[1] == "direct"
        r = f[3]
        a, b, _, d = f[0]
        k, l, _, _, m, _, _, _ = f[5]
        A = hom(points[a], r)
        B = hom(points[b], r * f[2][0])
        S = hom(points[d], r * f[2][2])
        T = hom(points[g[0][3]], r * g[2][2])
        frames[i] = A, B, S, T, O
        colors[i] = 1, k, 1 / m, l
    A, B, S, T, O = frames[0]
    C = sub(add(B, S), A)
    Y = sub(add(B, T), A)
    u, v, d, w = coordinates((frames[2][0], frames[2][1], frames[2][2], O), frames[2][3])
    assert u > 0 and d < 0 and min(v, w) >= 0
    eta = Q(1, 2)
    cuts = {0: 1, 2: 2}
    while True:
        L = add(add(B, mul(eta, sub(C, mul(2, Y)))), O)
        rims = {i: route(frame, L, cuts[i], coordinates) for i, frame in frames.items()}
        if all(rims.values()):
            break
        eta /= 2
    # Keep the pole fixed when the spacing tends to zero.
    e = Q(1, 2)
    while True:
        plans = {}
        for i, frame in frames.items():
            A, B, S, T, O = frame
            R, rho = rims[i]
            short = tuple(e * x[3] for x in (A, B, S, O))
            plans[i] = (*frame, L, R, rho, short, (1, 1, 1 / e, 1), cuts[i], 0)
        if all(fits(z, coordinates) for z in plans.values()):
            break
        e /= 2
    output = {}
    for i, p in plans.items():
        data = dict(
            opening=opening, eta=eta, spacing=e, omitted=cuts[i], left=L, right=p[6], offset=p[7]
        )
        cells = list(sweep(p, colors[i]))
        assert len(cells) == 54
        output[i] = data, cells
    return output
