"""Independent integer-only certificate checker for rational polyhedra.
No imports from the generator or geometric libraries. h = 8 cube corner
indices. 0,1,2,3 make a cycle on one face and 4,5,6,7 on the opposite face.
0--4, 1--5 etc. are edges. Each point (x,y,z,w) denotes (x/w,y/w,z/w).
"""

from collections import Counter
from io import BytesIO
from math import gcd

from .precise import integer

# Cycles go counterclockwise when seen from the OUTSIDE of a positive cell.
CUBE = (
    (0, 3, 2, 1),
    (4, 5, 6, 7),
    (0, 1, 5, 4),
    (1, 2, 6, 5),
    (2, 3, 7, 6),
    (3, 0, 4, 7),
)


def rotation(q):
    k = q.index(min(q))
    return q[k:] + q[:k]


def plane(a, b, c):
    """Integer plane normal with the orientation of a,b,c."""
    x, y, z, w = a
    u, v, r, s = b
    i, j, k, ell = c
    # 3x3 minors of the homogeneous rows
    m1 = r * ell - s * k
    m2 = v * ell - s * j
    m3 = v * k - r * j
    m4 = u * ell - s * i
    m5 = u * k - r * i
    m6 = u * j - v * i
    return (
        y * m1 - z * m2 + w * m3,
        -x * m1 + z * m4 - w * m5,
        x * m2 - y * m4 + w * m6,
        -x * m3 + y * m5 - z * m6,
    )


def ev(ell, p):
    return ell[0] * p[0] + ell[1] * p[1] + ell[2] * p[2] + ell[3] * p[3]


def verify(data, shell):
    """Check every support plane, oriented face pairing, edge link and vertex link."""
    with BytesIO(data) as f:
        n, m = map(int, f.readline().split())
        assert n >= 8 and m >= 1
        p = [tuple(map(integer, f.readline().split())) for i in range(n)]
        assert all(len(a) == 4 and a[3] > 0 and gcd(*a) == 1 for a in p)
        assert len(set(p)) == n
        orig, faces = shell.points, shell.faces
        from math import lcm

        def packed(q):
            d = lcm(*(u.denominator for u in q))
            return tuple(int(u * d) for u in q) + (d,)

        lookup = {packed(v): j for j, v in enumerate(orig)}
        corners = [None] * len(orig)
        for i, r in enumerate(p):
            if r in lookup:
                corners[lookup[r]] = i
        assert None not in corners, "Missing an input corner"
        assert len(set(corners)) == len(orig)
        ext = [tuple(corners[i] for i in q) for q in faces]
        # Extra coplanar vertices are allowed precisely when they are already
        # input vertices, for example on an explicitly gridded planar side.
        original = set(corners)
        assert {v for q in ext for v in q} == original
        edge_count = Counter((q[j - 1], v) for q in ext for j, v in enumerate(q))
        assert all(k == edge_count[(v, u)] == 1 for (u, v), k in edge_count.items())
        chi = len(orig) - len(edge_count) // 2 + len(ext)
        assert chi == 2
        for j, q in enumerate(ext):
            ell = plane(*(p[i] for i in q[:3]))
            assert ev(ell, p[q[3]]) == 0
            for i, v in enumerate(p):
                val = ev(ell, v)
                assert val <= 0 and (val < 0 or i in original), (
                    "extra or outside boundary vertex",
                    q,
                    i,
                )
            # The prescribed polygons within one supporting plane have
            # disjoint interiors. A separating axis can be taken along an edge.
            axis = next(j for j in range(3) if ell[j])
            sign = ell[axis]
            for g in ext[:j]:
                if not all(ev(ell, p[i]) == 0 for i in g):
                    continue
                assert any(
                    all(plane(p[w[k - 1]], p[a], p[b])[axis] * sign <= 0 for b in z)
                    for w, z in ((q, g), (g, q))
                    for k, a in enumerate(w)
                ), ("overlap", q, g)
        expected = {rotation(q) for q in ext}
        seen = set()
        pending = {}
        used = set()
        # Every corner contributes a triangle to its vertex link. Every cell
        # on an edge contributes one arc to that edge's link.
        stars = [[] for _ in p]
        around = {}
        for r in range(m):
            h = tuple(map(int, f.readline().split()))
            assert len(h) == 8 and len(set(h)) == 8 and min(h) >= 0 and max(h) < n
            used.update(h)
            pts = [p[i] for i in h]
            for face in CUBE:
                a, b, c, d = face
                A, B, C, D = pts[a], pts[b], pts[c], pts[d]
                pl = plane(A, B, C)
                assert ev(pl, D) == 0, ("warped", r, face, h)
                # The four other points must be strictly behind this plane.
                for k in range(8):
                    if k not in face:
                        assert ev(pl, pts[k]) < 0, ("support", r, face, h, k)
                # Nonzero and consistently oriented turns in the plane.
                pivot = next(j for j in range(3) if pl[j])
                v = pl[pivot]
                assert all(
                    plane(x, y, z)[pivot] * v > 0 for x, y, z in ((B, C, D), (C, D, A), (D, A, B))
                ), ("corner", r, face, h)
                q = (h[a], h[b], h[c], h[d])
                key = tuple(sorted(q))
                assert key not in seen, ("multiplicity", r, q)
                if key in pending:
                    old = pending.pop(key)
                    assert rotation(q[::-1]) == old, ("paired orientation", r, q, old)
                    seen.add(key)
                else:
                    pending[key] = rotation(q)
            for j, i in enumerate(h):
                start = 4 * (j // 4)
                stars[i].append((h[start + (j - 1) % 4], h[start + (j + 1) % 4], h[j ^ 4]))
            local = {}
            for F0 in CUBE:
                q = tuple(h[i] for i in F0)
                token = tuple(sorted(q))
                for j, a in enumerate(q):
                    b = q[j - 1]
                    e = (min(a, b), max(a, b))
                    if e in local:
                        around.setdefault(e, []).append((local.pop(e), token))
                    else:
                        local[e] = token
            assert not local
        assert not f.read().strip()
    assert len(used) == n
    actual = set(pending.values())
    assert actual == expected and len(pending) == len(ext), (
        "boundary",
        len(pending),
        len(actual - expected),
        len(expected - actual),
    )
    assert 6 * m == 2 * len(seen) + len(ext)
    boundary_edges = {tuple(sorted((a, q[j - 1]))) for q in ext for j, a in enumerate(q)}
    for e, arcs in around.items():
        d = {}
        for x, y in arcs:
            d.setdefault(x, []).append(y)
            d.setdefault(y, []).append(x)
        assert all(len(ell) in {1, 2} for ell in d.values())
        assert sum(len(ell) == 1 for ell in d.values()) == (2 if e in boundary_edges else 0)
        work = [arcs[0][0]]
        while work:
            work.extend(d.pop(work.pop(), ()))
        assert not d
    # Edge links already imply that every vertex link is a surface,
    # locally a disk or a half disk. Now check each surface globally.
    for i, star in enumerate(stars):
        assert len({tuple(sorted(q)) for q in star}) == len(star)
        graph = {}
        uses = Counter()
        for q in star:
            for j, u in enumerate(q):
                v = q[j - 1]
                graph.setdefault(u, set()).add(v)
                graph.setdefault(v, set()).add(u)
                uses[min(u, v), max(u, v)] += 1
        assert set(uses.values()) <= {1, 2}
        rim = {e for e, k in uses.items() if k == 1}
        expected_rim = set()
        if i in original:
            for q in ext:
                if i in q:
                    k = q.index(i)
                    expected_rim.add(tuple(sorted((q[k - 1], q[(k + 1) % 4]))))
        assert rim == expected_rim
        assert len(graph) - len(uses) + len(star) == (1 if i in original else 2)
        queue = [star[0][0]]
        while queue:
            queue.extend(graph.pop(queue.pop(), ()))
        assert not graph
    assert n - len(around) + len(seen) + len(ext) - m == chi // 2
    return {
        "vertices": n,
        "cells": m,
        "interior_quads": len(seen),
        "exterior_quads": len(ext),
        "input_vertices_in_mesh": corners,
        "input_faces_in_mesh": ext,
    }
