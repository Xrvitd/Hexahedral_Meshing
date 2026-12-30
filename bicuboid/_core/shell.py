"""Read and certify an embedded twelve-corner bicuboid boundary, without any volume mesher.

Short format: twelve [x,y,z] points in cap/waist/cap order.
General: {"vertices": [...], "faces": [...]} using any labelling, any order
of faces, and cycles up to independent reversal and rotation. Indices start
at zero. Integers, decimal literals and fractional strings are exact.
"""

import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

A, M, D = tuple(range(4)), tuple(range(4, 8)), tuple(range(8, 12))
QUADS = (A, D) + tuple(
    (i, j, j + 4, i + 4) for k in (0, 4) for u in range(4) for i, j in [(k + u, k + (u + 1) % 4)]
)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    r, s, t = b
    return (y * t - z * s, z * r - x * t, x * s - y * r)


def normal(p, q, r):
    return cross(sub(q, p), sub(r, p))


def det(p, q, r, s):
    return dot(normal(p, q, r), sub(s, p))


def cycle(f):
    return zip(f, f[1:] + f[:1])


def token(f):
    """Rotation- and reversal-independent, but not permutation-independent."""
    k = f.index(min(f))
    g = f[k:] + f[:k]
    return min(g, (g[0],) + g[:0:-1])


def labels(v, faces):
    """Infer the central four-cycle by degrees and follow the transverse edges."""
    if len(faces) != 10 or any(
        len(q) != 4 or any(type(i) is not int or not 0 <= i < 12 for i in q) or len(set(q)) != 4
        for q in faces
    ):
        raise ValueError("Expected 10 cyclic faces with four distinct indices in 0..11 each.")
    neighbors = [set() for _ in v]
    count = Counter()
    for q in faces:
        for i, j in cycle(q):
            neighbors[i].add(j)
            neighbors[j].add(i)
            count[min(i, j), max(i, j)] += 1
    if len(count) != 20 or set(count.values()) != {2}:
        raise ValueError("Every one of the 20 edges must border exactly two faces.")
    waist = {i for i, n in enumerate(neighbors) if len(n) == 4}
    caps = [q for q in faces if waist.isdisjoint(q)]
    if (
        len(waist) != 4
        or sorted(map(len, neighbors)) != [3] * 8 + [4] * 4
        or len(caps) != 2
        or not set(caps[0]).isdisjoint(caps[1])
    ):
        raise ValueError("Not the two-cap bicuboid incidence pattern.")
    # Keep labelled input in its original order. Otherwise break ties by
    # coordinates, so arbitrary face order and orientation do not matter.
    target = Counter(map(token, faces))
    if target == Counter(map(token, QUADS)):
        return tuple(range(12))
    top = {*min(caps, key=lambda g: min(v[j] for j in g))}

    def one(group):
        if len(group) != 1:
            raise ValueError("Missing or ambiguous transverse edge.")
        return next(iter(group))

    a = min(top, key=v.__getitem__)
    nb = top & neighbors[a]
    if len(nb) != 2:
        raise ValueError("Invalid first cap.")
    b = min(nb, key=v.__getitem__)
    d = one(nb - {b})
    upper = (a, b, one(top - {a, b, d}), d)
    middle = tuple(one(neighbors[j] & waist) for j in upper)
    lower = tuple(one(neighbors[j] - waist - top) for j in middle)
    perm = upper + middle + lower
    if len(set(perm)) != 12 or target != Counter(token(tuple(perm[i] for i in f)) for f in QUADS):
        raise ValueError("The ten cycles do not match a bicuboid.")
    return perm


def plane_data(v, f, j):
    a, b, c, d = (v[i] for i in f)
    n = normal(a, b, c)
    if not any(n):
        raise ValueError(f"Face {j} has a flat or repeated corner.")
    if dot(n, sub(d, a)):
        raise ValueError(f"Face {j} is not exactly planar. Use exact rational coordinates.")
    side = []
    for i, k in cycle(f):
        u = cross(n, sub(v[k], v[i]))
        if any(dot(u, sub(v[q], v[i])) <= 0 for q in f if q not in (i, k)):
            raise ValueError(f"Face {j} is not a strictly convex cyclic quadrilateral.")
        side.append((v[i], u))
    # Both halfspaces of the actual face plane, and its four edge halfspaces.
    return [(a, n), (a, tuple(-x for x in n))] + side


def proper(v, edge, other, planes):
    """Clip a closed edge against a closed planar quadrilateral. Allowed contacts
    are exactly its common endpoints or the entire common edge."""
    i, j = edge
    if i in other and j in other:
        return any({i, j} == {a, b} for a, b in cycle(other))
    left, right = F(0), F(1)
    p, q = v[i], v[j]
    for x, n in planes:
        a = dot(n, sub(p, x))
        b = dot(n, sub(q, x))
        if a < 0 and b < 0:
            return True
        if a < 0:
            left = max(left, a / (a - b))
        if b < 0:
            right = min(right, a / (a - b))
        if left > right:
            return True
    return (i in other and right == 0) or (j in other and left == 1)


def embedded(v, faces):
    planes = [plane_data(v, f, i) for i, f in enumerate(faces)]
    for i, j in combinations(range(10), 2):
        for a, b in [(i, j), (j, i)]:
            for e in cycle(faces[a]):
                if not proper(v, e, faces[b], planes[b]):
                    raise ValueError(f"Faces {i} and {j} have an improper contact on edge {e}.")


def signed(v, faces):
    # Oriented triangular fans closed to the origin.
    return (
        sum(dot(v[a], cross(v[b], v[c])) + dot(v[a], cross(v[c], v[d])) for a, b, c, d in faces) / 6
    )


def orient(v, faces):
    aligned = {0: faces[0]}
    active = [0]
    while active:
        f = aligned[active.pop()]
        for a, b in cycle(f):
            for j, g in enumerate(faces):
                if j in aligned or a not in g or b not in g:
                    continue
                aligned[j] = g if (b, a) in cycle(g) else g[::-1]
                active.append(j)
    if len(aligned) != 10:
        raise ValueError("Disconnected boundary.")
    out = tuple(aligned[j] for j in range(10))
    total = signed(v, out)
    if total < 0:
        total = -total
        out = tuple(q[::-1] for q in out)
    directed = Counter(e for f in out for e in cycle(f))
    if not total or len(directed) != 40 or any(directed[j, i] != 1 for i, j in directed):
        raise ValueError("Nonorientable or zero-volume shell.")
    return out, total


def scalar(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, F)):
        raise ValueError("Use integers, exact decimals in JSON, or rational strings.")
    try:
        return F(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("Invalid rational scalar.") from exc


@dataclass(frozen=True)
class Shell:
    points: tuple
    faces: tuple
    order: tuple
    volume: F

    @property
    def labelled(self):
        return tuple(self.points[i] for i in self.order)

    @property
    def warped(self):
        return bool(det(*self.labelled[4:8]))


def parse(data):
    if isinstance(data, dict):
        vertices = data.get("vertices")
        faces = data.get("faces", data.get("quads"))
        if not isinstance(faces, (tuple, list)) or not all(
            isinstance(f, (tuple, list)) for f in faces
        ):
            raise ValueError("Expected a list of 10 face cycles.")
        faces = tuple(map(tuple, faces))
    else:
        vertices = data
        faces = QUADS
    if (
        not isinstance(vertices, (tuple, list))
        or len(vertices) != 12
        or not all(isinstance(p, (tuple, list)) and len(p) == 3 for p in vertices)
    ):
        raise ValueError("Expected 12 coordinate triples, or an object with vertices and faces.")
    v = tuple(tuple(map(scalar, p)) for p in vertices)
    if len(set(v)) != 12:
        raise ValueError("The twelve corners must be distinct.")
    order = labels(v, faces)
    embedded(v, faces)
    out, total = orient(v, faces)
    return Shell(v, out, order, total)


def read(path):
    if isinstance(path, (dict, list, tuple)):
        return parse(path)
    return parse(json.loads(Path(path).read_text(encoding="utf-8"), parse_float=str))
