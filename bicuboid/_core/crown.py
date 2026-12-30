"""Six cells replace the top of a bicuboid with a planar lower disk.
All computations here, including the side-of-plane tests, are rational.
See Cone/Crown*.lean for the real-arithmetic proof.
"""

from .assemble import SPECIAL, ratios, vol
from .linear import Q, add, hom, mul, sub, xyz


def crown(points, center):
    from .mantle import agree, opened

    assert opened(points, "top") and not opened(points, "bottom")
    P = tuple(map(hom, points))
    L = hom(center)

    def plane(a, b, c, ref):
        den = vol(P[a], P[b], P[c], P[ref])
        return lambda x: vol(P[a], P[b], P[c], x) / den

    f = plane(1, 0, 4, 6)
    g = plane(3, 2, 7, 5)
    ratio = ratios([points[i] for i in SPECIAL[5]])[0]

    def n(x):
        return ratio * f(x) + g(x)

    weights = tuple(map(n, P))
    assert min(weights) > 0 and n(L) > 0 and weights[5] == 1 and weights[6] == ratio
    shift = tuple(xyz(add(u, mul(t, L))) for u, t in zip(P, weights))
    inner = shift[4:8] + tuple(points[4:])
    assert agree(inner) & 7 == 7
    # Remain strictly inside the new top, four sides and the bottom disk.
    I = tuple(map(hom, inner))
    lead = sub(sub(I[2], I[6]), I[5])
    e = Q(1, 2)
    planes = []
    for a, b, _, d in SPECIAL:
        r = vol(P[a], P[b], P[d], L)
        assert r
        planes.append((I[a], I[b], I[d], r))
    while True:
        H = add(I[10], mul(e, lead))
        if H[3] > 0 and all(vol(a, b, d, H) * r > 0 for a, b, d, r in planes):
            break
        e /= 2
    return inner, dict(
        side="crown", n_at_input=weights, shift=shift[:8], opening=e, inner=inner, apex=xyz(H), L=L
    )
