"""A parallel deformation of the flat end. See Cone.Circulation and Cone.DriftBound."""

from math import prod

from .assemble import SPECIAL, ratios, vol
from .linear import Q, add, hom, mean, mul, sub, xyz


def bridge(p, O=None, E=Q(1, 8)):
    from .mantle import agree

    if O is None:
        O = mean(*p)
    O = hom(O)
    raw = list(map(hom, p))

    def normalized(a, b, d):
        w = vol(a, b, d, O)
        return lambda x: vol(a, b, d, x) / w

    l = normalized(raw[3], raw[2], raw[0])
    m = normalized(raw[9], raw[8], raw[10])
    assert all(m(y) == 0 and l(y) > 0 for y in raw[4:])
    A = [mul(1 / m(x), x) for x in raw[:4]]
    W = [mul(1 / l(x), x) for x in raw[4:8]]
    U = [mul(1 / l(x), x) for x in raw[8:]]

    def slope(y, x):
        d = next(y0 / x0 for x0, y0 in zip(x, y) if x0)
        assert mul(d, x) == y
        return d

    def ne(i):
        return (i + 1) % 4

    eta = [slope(sub(A[ne(i)], A[i]), sub(W[ne(i)], W[i])) for i in range(4)]
    alpha = [
        ratios([p[j] for j in (4 + i, 4 + ne(i), 8 + ne(i), 8 + i)])[0] * W[i][3] / W[ne(i)][3]
        for i in range(4)
    ]
    a = Q(1)
    b = Q(0)
    for x, y in zip(eta, alpha):
        a = y * a
        b = x + y * (b - x)
    if a == 1 and b != 0:
        return None, None
    z = [b / (1 - a) if a != 1 else Q(0)]
    for x, y in zip(eta, alpha):
        z.append(x + y * (z[-1] - x))
    assert z[0] == z[4]
    V = [add(ai, mul(t, sub(ui, wi))) for ai, t, ui, wi in zip(A, z, U, W)]
    tau = [slope(sub(V[ne(i)], V[i]), sub(U[ne(i)], U[i])) for i in range(4)]
    L = O
    while True:
        e = E
        F = [sub(x, mul(e, y)) for x, y in zip(W, A)]
        H = [sub(x, mul(e, y)) for x, y in zip(U, V)]
        I = [add(x, mul(2, L)) for x in F] + [add(x, L) for x in F + H]
        o = add(add(F[1], F[3]), mul(3, L))
        if min(min(x[3] for x in I), o[3]) > 0 and all(1 - e * g > 0 for g in eta + z + tau):
            ok = True
            inner = tuple(map(xyz, I))
            for f in SPECIAL:
                a1, b1, c1, d1 = (raw[i] for i in f)
                a2, b2, c2, d2 = (I[i] for i in f)
                sign = vol(a1, b1, d1, O)
                if (
                    min(
                        sign * vol(a1, b1, d1, a2),
                        sign * vol(a1, b1, d1, o),
                        sign * vol(a2, b2, d2, o),
                    )
                    <= 0
                ):
                    ok = False
                    break
                if any(sign * vol(a2, b2, d2, z) < 0 for z in I):
                    ok = False
                    break
                try:
                    ratios([inner[i] for i in f])
                    for i, j in zip(f, f[1:] + f[:1]):
                        ratios([p[i], p[j], inner[j], inner[i]])
                except (StopIteration, AssertionError, ZeroDivisionError):
                    ok = False
                    break
            if ok:
                break
        E /= 2
    assert agree(inner) & 2 == 2
    return inner, dict(
        product=prod(alpha),
        eta=eta,
        alpha=alpha,
        tau=tau,
        z=z[:4],
        redraw=e,
        inner=inner,
        apex=xyz(o),
        L=L,
        side="bridge",
    )
