"""Exact determinant certificates and a scaled Jacobian diagnostic."""

from itertools import product
from math import lcm, ldexp

from .linear import cross, dot, sub
from .precise import integer

BITS = ((0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1))
SIDES = tuple(product(range(2), repeat=2))
EDGES = tuple(
    tuple((BITS.index(b[:a] + (0,) + b[a:]), BITS.index(b[:a] + (1,) + b[a:])) for b in SIDES)
    for a in range(3)
)
AT = tuple(tuple(SIDES.index(b[:a] + b[a + 1 :]) for a in range(3)) for b in BITS)
GRID = tuple(product(range(3), repeat=3))
TRIPLES = tuple(
    (i, j, k, 9 * (u + w) + 3 * (s + x) + t + v)
    for i, (s, t) in enumerate(SIDES)
    for j, (u, v) in enumerate(SIDES)
    for k, (w, x) in enumerate(SIDES)
)
WEIGHT = tuple(8 // (2 ** b.count(1)) for b in GRID)


def read(data):
    """Parse homogeneous integer coordinates and connectivity without rounding."""
    lines = iter(data.splitlines())
    try:
        n, m = map(int, next(lines).split())
        if n < 8 or m < 1:
            raise ValueError("Invalid vertex or cell count.")
        pts = [tuple(map(integer, next(lines).split())) for _ in range(n)]
        cells = [tuple(map(int, next(lines).split())) for _ in range(m)]
    except StopIteration as exc:
        raise ValueError("Truncated mesh.") from exc
    if any(len(p) != 4 or p[3] <= 0 for p in pts):
        raise ValueError("Expected four homogeneous integers with positive weight.")
    if any(len(set(h)) != 8 or len(h) != 8 or min(h) < 0 or max(h) >= n for h in cells):
        raise ValueError("Invalid cell vertex indices.")
    if any(line.strip() for line in lines):
        raise ValueError("Extra rows after the cell table.")
    return pts, cells


def affine(p):
    w = lcm(*(t[3] for t in p))
    x = [tuple(a * (w // q[3]) for a in q[:3]) for q in p]
    return w, tuple(tuple(sub(x[b], x[a]) for a, b in axis) for axis in EDGES)


def corners(E):
    lengths = [[dot(d, d) for d in row] for row in E]
    for i, j, k in AT:
        a, b, c = E[0][i], E[1][j], E[2][k]
        p, q, r = lengths[0][i], lengths[1][j], lengths[2][k]
        det = dot(cross(a, b), c)
        if det <= 0:
            raise ValueError("Nonpositive corner determinant")
        # Squared scaled Jacobian, stored as a numerator and denominator.
        yield (det**2, p * q * r)


def bernstein(E):
    # Each derivative of the trilinear map is bilinear in the other two
    # parameters. Collect the 4^3 terms of their determinant directly in
    # tensor-product Bernstein form. All 27 coefficients share 8*w^3.
    a, b, c = E
    h = [0] * 27
    cr = [[cross(x, y) for y in b] for x in a]
    for i, j, k, s in TRIPLES:
        h[s] += dot(cr[i][j], c[k])
    return [x * w for x, w in zip(h, WEIGHT)]


def minrat(ratios):
    it = iter(ratios)
    n, d = next(it)
    for u, v in it:
        # Comparing the first 80 quotient bits resolves almost all pairs.
        # Equal prefixes fall back to exact cross multiplication.
        k = max(d.bit_length() - n.bit_length(), v.bit_length() - u.bit_length()) + 80
        if k < 0:
            k = 0
        a = (u << k) // v
        b = (n << k) // d
        if a < b or (a == b and u * d < n * v):
            n, d = u, v
    return n, d


def check(pts, cells):
    """Certify the determinant on each closed cube and report a corner diagnostic.

    Both sign tests are integer tests. The square root is only for display and
    may underflow for poorly shaped cells. It never participates in acceptance.
    """
    scores = []
    for index, cell in enumerate(cells):
        _, edges = affine([pts[j] for j in cell])
        if min(bernstein(edges)) <= 0:
            raise ValueError(f"Cell {index} has no strict Bernstein certificate.")
        scores.extend(corners(edges))
    n, d = minrat(scores)
    e = (d.bit_length() - n.bit_length()) // 2
    return ldexp(((n << max(2 * e, 0)) / (d << max(-2 * e, 0))) ** 0.5, -e)
