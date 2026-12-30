"""A single interior point for two adjacent projections after both end motions."""

from .assemble import SPECIAL, coordinates, vol
from .linear import Q, add, hom, mul, sub, xyz


def crease(p, i):
    """Zero iff the two corresponding side faces share a plane."""
    return vol(*(hom(p[t]) for t in (7 - i, 7 - ((i + 1) % 4), 3 - i, 11 - i)))


def available(p):
    return not crease(p, 1) or bool(crease(p, 0))


def choose(p, center):
    # For a flat crease at YZ the old center already works. Otherwise
    # J+B lies strictly inside, so use the ten linear bounds on J+B-eY.
    assert available(p)
    h = tuple(map(hom, p))
    B, Y, Z, J = (h[i] for i in (2, 6, 5, 10))
    O = hom(center)
    e = Q(0)
    if crease(p, 1):
        e = Q(1, 2)
        joint = add(J, B)
        for i, j, _, k in SPECIAL:
            frame = h[i], h[j], h[k]
            base = vol(*frame, O)
            a = vol(*frame, joint) / base
            b = vol(*frame, Y) / base
            assert a > 0 and b >= 0
            if b:
                # A dyadic step keeps the intermediate numerators much shorter.
                bound = a / (2 * b)
                if e > bound:
                    n = bound.denominator.bit_length() - bound.numerator.bit_length() + 1
                    e = Q(1, 1 << n)
                    assert e <= bound
        assert e > 0
        O = hom(xyz(sub(joint, mul(e, Y))))
    for i, j, _, k in SPECIAL:
        frame = h[i], h[j], h[k]
        assert vol(*frame, O) * vol(*frame, hom(center)) > 0
    x, y, z, v = coordinates((Y, Z, B, O), J)
    assert x > 0 and y >= 0 and z < 0 and v >= 0
    return xyz(O), e
