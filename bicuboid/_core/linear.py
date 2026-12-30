"""Elementary rational geometry. Vectors have three affine or four homogeneous entries."""

from fractions import Fraction as Q
from math import gcd, lcm


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(r, p):
    return tuple(x * r for x in p)


def mean(*p):
    return tuple(sum(a) / Q(len(p)) for a in zip(*p))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(a, b, c, d):
    return dot(cross(sub(b, a), sub(c, a)), sub(d, a))


def flatten(x):
    r = lcm(*(u.denominator for u in x))
    out = [int(u * r) for u in x]
    d = gcd(*out)
    return tuple(u // d for u in out)


def hom(p, w=1):
    return tuple(w * x for x in p) + (Q(w),)


def xyz(h):
    assert h[-1] > 0
    return tuple(Q(c, h[-1]) for c in h[:3])
