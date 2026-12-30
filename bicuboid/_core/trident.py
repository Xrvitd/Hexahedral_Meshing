"""Three coupled interfaces RI, WR, EF. Local frame for projected caps."""

from fractions import Fraction as Q

from .assemble import coordinates
from .focus import combine, fits, sweep
from .linear import add, dot, flatten, hom, mul, sub


def base(q, ap, tasks):
    O = hom(ap)

    def k(i):
        f, g = tasks[2 * i : 2 * i + 2]
        r = f[3]
        A, B, C, D = (hom(q[a], w * r) for a, w in zip(f[0], (1, *f[2])))
        T = hom(q[g[0][3]], r * g[2][2])
        return A, B, C, D, T

    K, R, I, J, Z = k(3)
    A, X, Y, S, D = k(4)
    m = tasks[8][5][4]
    B = mul(1 / m, X)
    C = sub(add(B, D), A)
    W = sub(add(R, Z), K)
    i = I[3] / A[3]
    t = i * D[3] / R[3]
    h = i * C[3] / W[3]
    assert (
        min(m, i, t, h) > 0 and mul(i, A) == I and mul(t, R) == mul(i, D) and mul(h, W) == mul(i, C)
    )
    u, v, d, f = coordinates((K, R, J, O), Z)
    a, b, c, w = coordinates((A, X, S, O), D)
    assert v < 0 and d < 0 and c < 0 and f > 0 and w > 0 and 1 - d - u > 0 and t - h * (u + v) > 0
    return K, R, I, J, Z, A, B, C, D, S, O, m, i, t, h, u, v, d, f, a, b, c, w


def initial(frame, T, e):
    K, R, I, J, Z, A, B, C, D, S, O, m, i, t, h, u, v, d, f, a, b, c, w = frame
    y = 1 / m
    s = T / (h + Q(1, 2))
    x = 1 + (1 + y) / s
    # x and y are independent of the final small displacement.
    r = (h - T) / (x + y)
    k = 1 + y * r + m * e
    p = (k + r) / m
    P = combine((A, B, D, O), (x, y, e, Q(1)))
    E, F, G, H = (add(l, mul(v, P)) for l, v in zip((A, B, C, D), (m, 1, 1, m)))
    X = mul(m, B)
    U = combine((A, X, P), (e, e, p * m))
    L = sub(U, mul(k, sub(F, A)))
    Q0 = add(L, mul(h / i, sub(Z, J)))
    N = add(Q0, mul(s, sub(B, mul(1 / m, D))))
    rr = p * (-m * e * c) / (1 - m * e * c)
    V = add(U, mul(rr, sub(S, E)))
    assert Q0 == combine((A, D, O), (-(T - (m + 1) * e), 1 + r * e, r))
    l = 2 / ((1 + (1 + y) * r) / m)
    return (A, B, C, D, E, F, G, H), [
        (K, R, J, Z, O, L, Q0, h / i, (i / t, i / t, 2 * i / T, 0), (0, 0, i / T, 0), 1, 1),
        (A, X, S, E, O, V, U, rr, None, (0, m * m * l, m * l, 0), 0, 2),
        (C, G, B, mul(1 / m, D), O, N, Q0, s, None, (h / T, h / T, 0, 0), 0, 3),
        (H, E, G, D, O, U, L, k, (0, m * l, l, 0), (0, 2 / T - 1, 1, 0), 1, 2),
    ]


def norms(v):
    a, b, d, o = v
    return (a + d, a + b, b)


def check(plans):
    steps = []
    height = Q(1)
    for k, plan in enumerate(plans):
        A, B, S, T, O, L, R, r, t0, t1, i, j = plan
        assert sub(R, L) == mul(r, sub(T, S)) and r > 0
        pair = []
        for p, (active, other, D, f, skip) in enumerate(((L, R, S, t0, i), (R, L, T, t1, j))):
            x = coordinates((A, B, D, O), active)
            y = coordinates((A, B, D, O), other)

            def test(v, n):
                if v <= 0:
                    raise ValueError((k, p, n, float(v)))

            for n, value in enumerate(norms(x), 1):
                if n != skip:
                    test(value, ("first", n))
            if not p:
                for j0 in (0, 1):
                    test(x[2] * y[j0] - y[2] * x[j0], ("rim", j0))
                test(x[2] - y[2], "rimO")
                height = max(height, (x[3] * y[2] - x[2] * y[3]) / (x[2] - y[2]) + 1)
            if f is None:
                r0 = Q(1)
                test(x[2] - y[2], "free")
                for xx, yy in zip(norms(x), norms(y)):
                    w = x[2] * yy - y[2] * xx
                    test(w, "free tangential")
                    r0 = max(r0, 1 - yy / w)
                f = (0, 0, r0, 0)
            pair.append(f)
            z = sub(mul(1 + dot(f, x), y), mul(dot(f, y), x))
            for n, value in enumerate(norms(z), 1):
                test(value, ("second", n))
            w = 1 + dot(f, x) - dot(f, y)
            test(w, "afterO")
            height = max(height, 1 - x[3], 1 - active[3] / O[3], 1 - z[3] / w)
        steps.append(pair)
    return height, steps


def lift(plans, height, steps, ep):
    out = []
    for (A, B, S, T, O, L, R, r, t0, t1, i, j), (f, g) in zip(plans, steps):

        def short(D, f):
            return add(f, mul(ep, tuple(a[3] for a in (A, B, D, O))))

        out.append(
            (
                A,
                B,
                S,
                T,
                O,
                add(L, mul(height, O)),
                add(R, mul(height, O)),
                r,
                short(S, f),
                short(T, g),
                i,
                j,
            )
        )
    return out


def find(frame):
    *_, m, i, t, h, u, v, d, f, a, b, c, w = frame
    T = min(h / 2, t / 2, Q(1, 8), m / 8, t * (-d) / (2 * (1 + abs(u + v))))
    assert min(T, h - T, t - T, Q(1, 4) - T, m - 4 * T, (-d) * t - T * (u + v)) > 0
    e = T / 16
    while True:
        cap, plans = initial(frame, T, e)
        try:
            H, st = check(plans)
        except ValueError:
            e /= 2
            continue
        break
    ep = Q(1)
    while True:
        hh = lift(plans, H, st, ep)
        if all(fits(y, coordinates) for y in hh):
            break
        ep /= 2
    return dict(T=T, e=e, raise_by=H, free8=st[1][0][2], free9=st[2][0][2], step=ep), cap, hh


def make(pts, o, tasks):
    assert tasks[6][1] == "direct" and tasks[8][1] == "tilted"
    aa, bb, _, _, mm, _, _, _ = tasks[6][5]
    k, l, _, _, m, _, z, _ = tasks[8][5]
    data, cap, plans = find(base(pts, o, tasks))
    colors = [(1, aa, 1 / mm, bb), (1, k, 1 / m, l), (z, k, 1, m * k), (1 / m, l, 1, k)]
    groups = [list(sweep(p, col)) for p, col in zip(plans, colors)]
    assert list(map(len, groups)) == [50, 54, 54, 50]
    return {
        3: (dict(trident=True, **data), groups[0]),
        4: (dict(trident=True, **data), [tuple(map(flatten, cap))] + sum(groups[1:], [])),
    }
