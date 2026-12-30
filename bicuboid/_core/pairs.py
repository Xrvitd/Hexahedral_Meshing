"""Independent all-pairs test for planar convex hexahedral cells.

No mesher, global orientation, input classification, neighborhood theorem,
or relative tetrahedralization is used. Separates whole families with exact
integer bounds, then clips every undecided edge against the other solid.
The boundary and volume must be verified separately by verify.py.
"""

from collections import Counter
from io import BytesIO
from itertools import product
from math import comb, gcd

from .precise import integer

FACES = ((0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7))
EDGES = tuple(sorted({(min(i, j), max(i, j)) for f in FACES for i, j in zip(f, f[1:] + f[:1])}))
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1)) + tuple(
    d
    for d in product((0, 1, -1), repeat=3)
    if sum(x != 0 for x in d) > 1 and next(x for x in d if x) == 1
)


def support(P, a, b, c):
    x, y, z, w = P[a]
    u, v, r, s = P[b]
    i, j, k, l = P[c]
    u, v, r = w * u - s * x, w * v - s * y, w * r - s * z
    i, j, k = w * i - l * x, w * j - l * y, w * k - l * z
    h, t, q = v * k - r * j, r * i - u * k, u * j - v * i
    n = (w * h, w * t, w * q, -x * h - y * t - z * q)
    d = gcd(*n)
    if not d:
        raise ValueError("Degenerate wall")
    return tuple(x // d for x in n)


def at(p, n):
    return p[0] * n[0] + p[1] * n[1] + p[2] * n[2] + p[3] * n[3]


class Cell:
    __slots__ = ("corners", "v", "q", "s", "walls", "lo", "hi", "center")

    def __init__(self, p, proj, h):
        self.corners = h
        self.v = frozenset(h)
        assert len(h) == len(self.v) == 8 and min(h) >= 0 and max(h) < len(p)
        self.s = {frozenset((h[a], h[b])) for a, b in EDGES}
        self.q = tuple(p[j] for j in h)
        self.walls = []
        for f in FACES:
            face = tuple(h[j] for j in f)
            self.s.add(frozenset(face))
            n = support(p, *face[:3])
            for j in h:
                if j in face:
                    assert at(p[j], n) == 0
                else:
                    assert at(p[j], n) < 0
            for i in (1, 2, 3):
                assert support(p, *(face[i:] + face[:i])[:3]) == n
            self.walls.append(n)
        d = tuple(zip(*(proj[j] for j in h)))
        self.lo = tuple(map(min, d))
        self.hi = tuple(map(max, d))
        self.center = tuple(self.lo[i] + self.hi[i] for i in range(3))


def clipping(A, B, common):
    """Return True if a single wall separates the pair, False if all
    A-edges were clipped without an extra point. Reject any other contact."""
    active = [j for j, i in enumerate(A.corners) if i not in common]
    rows = []
    codes = [0] * 8
    for k, (x, y, z, w) in enumerate(B.walls):
        row = tuple(x * a + y * b + z * c + w * d for a, b, c, d in A.q)
        if all(row[j] > 0 for j in active) and (not common or min(row) == 0):
            return True
        rows.append(row)
        mask = 1 << k
        for i in active:
            if row[i] > 0:
                codes[i] |= mask
    if any(not codes[j] for j in active):
        raise ValueError("Nonshared corner lies in the other closed solid.")
    for i, j in EDGES:
        if codes[i] & codes[j]:
            continue
        if not codes[i]:
            if not codes[j]:
                continue
            i, j = j, i
        if not codes[j]:
            # Only the common endpoint may meet B.
            if not any(r[i] > 0 and r[j] == 0 for r in rows):
                raise ValueError("An edge enters the other solid from a shared corner.")
            continue
        # Both endpoints outside. Their positive homogeneous representatives
        # sweep the same segment as their Euclidean normalizations.
        low, dlo, high, dhi = 0, 1, 1, 1
        for row in rows:
            a, b = row[i], row[j]
            # Require (1-t)*a+t*b <= 0.
            if a > 0:
                if a * dlo > low * (a - b):
                    low, dlo = a, a - b
            elif b > 0:
                if -a * dhi < high * (b - a):
                    high, dhi = -a, b - a
            if low * dhi > high * dlo:
                break
        else:
            raise ValueError("An edge with two external endpoints meets the opposite solid.")
    return False


def contact(a, b):
    common = a.v & b.v
    k = len(common)
    if k > 1 and (common not in a.s or common not in b.s):
        raise ValueError("Listed common vertices are not a full common face.")
    if not clipping(a, b, common):
        clipping(b, a, common)
    return k


def load(data):
    with BytesIO(data) as f:
        n, m = map(int, f.readline().split())
        p = [tuple(map(integer, f.readline().split())) for _ in range(n)]
        assert n == len(set(p)) and all(len(q) == 4 and q[3] > 0 and gcd(*q) == 1 for q in p)
        # Floor is monotone. A strict gap of floored extrema proves a strict
        # gap in true values. Precision affects the work but never correctness.
        bits = max(0, max(max(abs(t) for t in q[:3]).bit_length() - q[3].bit_length() for q in p))
        scale = 1 << max(0, 54 - bits)
        proj = [tuple((a * x + b * y + c * z) * scale // w for a, b, c in AXES) for x, y, z, w in p]
        cells = [Cell(p, proj, tuple(map(int, f.readline().split()))) for _ in range(m)]
        assert not f.read().strip()
        assert {i for c in cells for i in c.corners} == set(range(n))
    return cells


def check(data):
    """Classify all unordered cell pairs by their number of common corners."""
    c = load(data)
    n = len(c)
    # A binary tree. All unordered pairs occur in one disjoint branch.
    node = []

    def build(ids):
        s = len(ids)
        if s == 1:
            i = ids[0]
            j = len(node)
            node.append((i, -1, 1, c[i].lo, c[i].hi))
            return j
        a = max(
            range(3),
            key=lambda k: max(c[i].center[k] for i in ids) - min(c[i].center[k] for i in ids),
        )
        ids.sort(key=lambda i: c[i].center[a])
        u = build(ids[: s // 2])
        v = build(ids[s // 2 :])
        lo = tuple(map(min, zip(node[u][3], node[v][3])))
        hi = tuple(map(max, zip(node[u][4], node[v][4])))
        node.append((u, v, s, lo, hi))
        return len(node) - 1

    root = build(list(range(n)))
    todo = [(root, root)]
    broad = 0
    counts = Counter()
    axes = range(len(AXES))
    while todo:
        i, j = todo.pop()
        a, b, m, x, y = node[i]
        if i == j:
            if m > 1:
                todo.extend(((a, a), (a, b), (b, b)))
            continue
        d, e, l, u, v = node[j]
        for k in axes:
            if y[k] < u[k] or v[k] < x[k]:
                broad += m * l
                break
        else:
            if m == l == 1:
                try:
                    counts[contact(c[a], c[d])] += 1
                except (AssertionError, ValueError) as exc:
                    raise ValueError(f"Improper intersection of cells {a} and {d}. {exc}") from exc
            elif m >= l:
                todo.extend(((a, j), (b, j)))
            else:
                todo.extend(((i, d), (i, e)))
    assert sum(counts.values()) + broad == comb(n, 2)
    if broad:
        counts[0] += broad
    return counts
