"""Exact assembly in a convex shell. No optimization solver or floating point."""

import gzip
import json
from math import gcd, lcm, prod
from pathlib import Path

from . import shell
from .linear import Q, add, cross, flatten, hom, mean, mul, sub
from .precise import integer_text

ROOT = Path(__file__).resolve().parent
# Consecutive pairs meet at their first edge, A->B.
SPECIAL = (
    (3, 2, 1, 0),
    (3, 2, 6, 7),
    (4, 0, 1, 5),
    (4, 0, 3, 7),
    (6, 5, 1, 2),
    (6, 5, 9, 10),
    (9, 8, 11, 10),
    (9, 8, 4, 5),
    (11, 7, 6, 10),
    (11, 7, 4, 8),
)


def ratios(points):
    a, b, c, d = points
    u, v, w = sub(c, a), sub(d, b), sub(b, a)
    h = cross(u, v)
    j = next(i for i in range(3) if h[i])
    t = cross(w, v)[j] / h[j]
    s = cross(w, u)[j] / h[j]
    assert 0 < t < 1 and 0 < s < 1
    q, r, p = (1 - s) / (1 - t), t / (1 - t), s / (1 - t)
    assert add(hom(a), hom(c, r)) == add(hom(b, q), hom(d, p))
    return q, r, p


def plan(pts, mode, mask=None):
    assert {frozenset(f) for f in SPECIAL} == {frozenset(f) for f in shell.QUADS}
    vals = [ratios([pts[i] for i in f]) for f in SPECIAL]
    agree = sum(int(vals[i][0] == vals[i + 1][0]) << (i // 2) for i in range(0, 10, 2))
    if mode not in ("joint", "adaptive", "directed"):
        raise ValueError("Expected joint, adaptive or directed.")
    if mask is None:
        mask = agree if mode == "adaptive" else 0
    if not 0 <= mask < 32 or mask & ~agree or (mode == "joint" and mask):
        raise ValueError("A selected edge lacks exact agreement.")
    flags = [bool(mask >> i & 1) for i in range(5)]
    a, b, c, d, e = flags
    swap = [b, a, a or b or d or e, False, (a or b) and not d]
    if mode == "directed" and mask in (5, 7) and vals[6][0] < vals[7][0]:
        # ChainMesh.lean and Slide.lean check either orientation of the last tilt.
        swap[3] = True
        swap[4] = vals[8][0] < vals[9][0]
    rows = []
    for j in range(5):
        i = 2 * j
        if not flags[j] and swap[j]:
            i += 1
        rows.append((SPECIAL[i], SPECIAL[i ^ 1], vals[i], vals[i ^ 1], flags[j]))
    return rows


def solve(eqs):
    weights = {}
    for a, b, _ in eqs:
        weights.setdefault(a, None)
        weights.setdefault(b, None)
    assert len(weights) == 6
    weights[min(weights)] = Q(1)
    for _ in range(5):
        for a, b, t in eqs:
            if weights[a] is not None:
                weights[b] = weights[a] / t
            elif weights[b] is not None:
                weights[a] = weights[b] * t
    assert all(x is not None and x > 0 for x in weights.values())
    assert all(weights[a] == t * weights[b] for a, b, t in eqs)
    return weights


def schedule(points, mode, mask=None):
    """Solve the two weight systems before constructing any shared interface."""
    yield from weigh(plan(points, mode, mask))


def weigh(rows):
    """Both faces of every pair with the weights that make neighboring blocks agree."""
    re = []
    be = []
    for (a, b, c, d), (_, _, y, z), (u, v, w), (t, g, h), direct in rows:
        if direct:
            assert u == t
            re.append((y, c, g / v))
            be.append((z, d, h / w))
        else:
            re.append((a, c, u / (t * v)))
            be.append((z, b, h / u))
    red = solve(re)
    blue = solve(be)
    for f, g, (u, v, w), (t, cc, dd), direct in rows:
        a, b, c, d = f
        aa, bb, y, z = g
        assert (a, b) == (aa, bb)
        r = red[a]
        k = blue[b] / (r * u)
        l = blue[d] / (r * w)
        m = r * v / red[c] if direct else u / t
        zz = red[y] / (r * cc)
        assert red[c] * m == r * v
        if direct:
            assert blue[z] == l * r * dd and zz * m == 1
        else:
            assert blue[z] == k * r * dd
        args = (k, l, Q(1), Q(1), m, Q(1), zz, Q(1))
        assert min(args) > 0
        for q, rat in zip((f, g), ((u, v, w), (t, cc, dd))):
            yield (
                q,
                "direct" if direct else "tilted",
                rat,
                r,
                (red[q[2]], blue[b], blue[q[3]]),
                args,
            )


def integers(rows):
    den = lcm(*(t.denominator for row in rows for t in row))
    return [tuple(int(t * den) for t in r) for r in rows]


def draw(table, axes, params):
    """Evaluate a homogeneous template. Its exponent tuples are packed in base 32."""
    v, cells = table
    a, b, d, o = axes
    matrix = list(zip(*integers([sub(b, a), sub(d, a), sub(o, a), a])))
    E = sorted(set(i for row in v for p in row for i, c in p))
    assert all(i < 32 ** len(params) for i in E)
    values = dict(
        zip(
            E,
            integers([[prod(x ** (i // 32**j % 32) for j, x in enumerate(params)) for i in E]])[0],
        )
    )
    pts = []
    for row in v:
        x, y, z, w = (sum(t * values[j] for j, t in p) for p in row)
        loc = tuple(x * a + y * b + z * c + w * d for a, b, c, d in matrix)
        g = gcd(*loc)
        assert loc[-1] > 0
        pts.append(tuple(t // g for t in loc))
    return pts, cells


def tables(mode):
    assert mode in ("joint", "adaptive")
    return json.loads((ROOT / "tables.json").read_text())


def vol(a, b, c, d):
    # Oriented homogeneous volume. Positive on the ordered unit simplex.
    def minor(i, j, k):
        return (
            a[i] * (b[j] * c[k] - b[k] * c[j])
            - a[j] * (b[i] * c[k] - b[k] * c[i])
            + a[k] * (b[i] * c[j] - b[j] * c[i])
        )

    return (
        d[0] * minor(1, 2, 3)
        - d[1] * minor(0, 2, 3)
        + d[2] * minor(0, 1, 3)
        - d[3] * minor(0, 1, 2)
    )


def coordinates(axes, x):
    den = vol(*axes)
    values = tuple(vol(*(axes[:i] + (x,) + axes[i + 1 :])) / den for i in range(4))
    assert tuple(sum(a * b for a, b in zip(values, row)) for row in zip(*axes)) == x
    return values


def blocks_at(pts, o, first, second):
    a, b, c, d = first[0]
    _, _, y, z = second[0]
    assert first[0][:2] == second[0][:2]
    assert first[3] == second[3] and first[5] == second[5]
    r = first[3]
    u, v, w = first[2]
    u1, v1, w1 = second[2]
    args = first[5]
    k, l, _, _, m, _, zz, _ = args
    A, B, C, S = tuple(hom(pts[i], r * t) for i, t in zip((a, b, c, d), (1, u, v, w)))
    B1, Y, Z = tuple(hom(pts[i], r * t) for i, t in zip((b, y, z), (u1, v1, w1)))
    O = hom(o)
    direct = first[1] == "direct"
    assert B == (B1 if direct else mul(m, B1))
    assert add(A, C) == add(B, S) and add(A, Y) == add(B1, Z)
    P = add(add(A, B1), add(Y, add(Z, O)))
    T = Z if direct else add(A, mul(m, P))
    lead = A, B, S, O
    mate = A, B, T, O
    core = A, B1, Z, O
    x0, x1, d0, x2 = coordinates(lead, T)
    lam = -d0
    assert lam > 0
    alpha, beta, gamma = [v / (1 + lam) for v in (x0, x1, x2)]
    t0 = 1 + abs(alpha) + abs(beta) + abs(gamma)
    v = (k, l, t0, t0 + alpha, m, t0 + beta, zz, t0 + gamma)
    dep = 4 * (1 + v[2] + v[3] + v[5] + v[7])
    U = add(mul(alpha, A), add(mul(beta, B), mul(gamma, O)))
    N = mul(1 / dep, sub(S, U))
    assert mul(1 / dep, sub(T, U)) == mul(-lam, N)
    belt = A, B, add(A, N), O
    assert (
        vol(*lead) * vol(*mate) < 0 and vol(*core) * vol(*mate) > 0 and vol(*lead) * vol(*belt) > 0
    )
    beltargs = v[:4] + (lam,) + v[5:]
    assert min(v) > 0 and min(beltargs) > 0
    parts = [("wing", lead, v), ("wing", mate, v), ("belt", belt, beltargs)]
    if not direct:
        parts.append(("core", core, args))
    return dict(
        branch=first[1],
        disk_parameter=m,
        opposite_ratio=lam,
        foot=(alpha, beta, gamma),
        depth=dep,
        common_direction=N,
    ), parts


def bisect(shape, mode):
    pts = shape.labelled
    cards = []
    for face in ((0, 1, 2, 3), (8, 9, 10, 11)):
        cell = face + (4, 5, 6, 7)
        v = vol(*(hom(pts[i]) for i in (face[0], face[1], face[2], 4)))
        assert v
        cards.append(cell if v > 0 else cell[4:] + cell[:4])
    lines = ["12 2"] + [
        " ".join(map(integer_text, q))
        for rows in ([flatten(hom(p)) for p in pts], cards)
        for q in rows
    ]
    info = dict(
        version=mode,
        branch="halves",
        layers=[],
        mask=0,
        direct_count=0,
        permutation=tuple(range(12)),
        point_order=list(shape.order),
        center=mean(*pts),
        pairs=[],
        blocks=[dict(kind="cap", corners=r) for r in cards],
    )
    return ("\n".join(lines) + "\n").encode("ascii"), info


def build(shape, mode="auto", mask=None, *, three=True, star=False):
    """Return exact mesh bytes and the trace of the selected construction.

    The public API fixes auto mode and the three-sweep joint projection.
    The internal modes expose the intermediate plans used in the proof.
    With star=True, one 151-cell block replaces 159 cells where both variants apply.
    """
    assert not star or (mode == "auto" and mask is None and three)
    if not all(
        shell.det(*(shape.points[i] for i in f[:3]), p) <= 0
        for f in shape.faces
        for p in shape.points
    ):
        raise ValueError("A convex shell is required.")
    pts = shape.labelled
    o = mean(*pts)
    from .mantle import choose, opened

    if mode in ("auto", "halves") and mask is None:
        if not shape.warped and opened(pts, "top") and opened(pts, "bottom"):
            return bisect(shape, mode)
        if mode == "halves":
            raise ValueError("A planar waist and positive heights on both ends are required.")
    chosen = choose(pts, o, mode, mask)
    starred = None
    if star:
        from .star import apex, block, orient, select

        starred, chosen = select(pts, o, chosen)
    inner, layers, mask, perm = chosen
    pts = tuple(pts[i] for i in perm)
    submode = "joint" if mode == "joint" else "adaptive"
    meshes = tables(submode)
    ids = {}
    cells = []
    blocks = []
    pairs = []
    for layer in layers:
        o = layer.get("apex", o)
        inside = layer["inner"]
        layer["start"] = len(cells)
        crown = layer["side"] == "crown"
        for f in SPECIAL[:5] if crown else SPECIAL:
            outer = [hom(pts[i]) for i in f]
            inner_face = [hom((layer["shift"] if crown else inside)[i]) for i in f]
            det = vol(*outer[:3], inner_face[0])
            assert det * vol(*outer[:3], layer["L"] if crown else hom(o)) > 0
            row = tuple(ids.setdefault(flatten(v), len(ids)) for v in outer + inner_face)
            cells.append(row if det > 0 else row[4:] + row[:4])
        if crown:
            full = [hom(layer["shift"][i]) for i in (3, 2, 1, 0, 7, 6, 5, 4)]
            det = vol(*full[:3], full[4])
            assert det
            row = tuple(ids.setdefault(flatten(v), len(ids)) for v in full)
            cells.append(row if det > 0 else row[4:] + row[:4])
        layer["stop"] = len(cells)
        pts = tuple(inside)
    assert pts == inner
    rows = plan(pts, "directed" if mode == "auto" else submode, mask)
    if starred == 4:
        rows = orient(pts, o, rows)
    tasks = list(weigh(rows))
    united = {}
    if layers and layers[-1]["side"] in ("fan", "crown"):
        from .union import make

        united = make(pts, o, tasks, layers[-1]["opening"], coordinates)
        if layers[0]["side"] == "bridge":
            united[0][0]["bridge_step"] = layers[0]["redraw"]
    if layers and layers[-1].get("window"):
        from .union import make
        from .window import choose as common_apex

        if layers[-1].get("port"):
            from . import port

            o, step, params = port.apex(pts, o) if starred is None else apex(pts)
            united = make(pts, o, tasks, step, coordinates)
            united[0][0].update(params)
            if three:
                from . import trident

                united.update(trident.make(pts, o, tasks))
            else:
                united.update(port.make(pts, o, tasks))
        else:
            o, step = common_apex(pts, o)
            united = make(pts, o, tasks, step, coordinates)
        united[0][0]["window"] = step
    if starred is not None:
        f, g = tasks[2 * starred : 2 * starred + 2]
        united[starred] = block(pts, o, f, g, back=starred == 1)
    for pair in range(5):
        f, g = tasks[2 * pair : 2 * pair + 2]
        if pair in united:
            data, group = united[pair]
            pairs.append(
                dict(
                    pair=pair,
                    branch=f[1],
                    faces=[f[0], g[0]],
                    diagonals=[f[2], g[2]],
                    red_A=f[3],
                    **data,
                )
            )
            start = len(cells)
            for cell in group:
                assert len(set(cell)) == 8
                sign = vol(*(cell[i] for i in (0, 1, 3, 4)))
                assert sign
                row = tuple(ids.setdefault(q, len(ids)) for q in cell)
                cells.append(row if sign > 0 else row[4:] + row[:4])
            blocks.append(
                dict(
                    pair=pair,
                    kind="star"
                    if data.get("star")
                    else "trident"
                    if data.get("trident")
                    else "port"
                    if data.get("port")
                    else "united",
                    start=start,
                    stop=len(cells),
                    arguments=f[5],
                )
            )
            continue
        if mode == "auto" and f[1] != "direct" and f[5][4] > 1:
            from .focus import make

            r = f[3]
            a, b, _, d = g[0]
            axes = (hom(pts[a], r), hom(pts[b], r * g[2][0]), hom(pts[d], r * g[2][2]), hom(o))
            T = hom(pts[f[0][3]], r * f[2][2])
            data, groups = make(axes, T, f[5], coordinates)
            pairs.append(
                dict(
                    pair=pair,
                    branch=f[1],
                    faces=[f[0], g[0]],
                    diagonals=[f[2], g[2]],
                    red_A=r,
                    **data,
                )
            )
            for code, group in enumerate(groups):
                start = len(cells)
                for cell in group:
                    assert len(set(cell)) == 8
                    sign = vol(*(cell[i] for i in (0, 1, 3, 4)))
                    assert sign
                    row = tuple(ids.setdefault(q, len(ids)) for q in cell)
                    cells.append(row if sign > 0 else row[4:] + row[:4])
                blocks.append(
                    dict(
                        pair=pair,
                        kind=["cap", "right", "left", "front"][code],
                        start=start,
                        stop=len(cells),
                        axes=axes,
                        transverse=T,
                        arguments=f[5],
                    )
                )
            continue
        data, parts = blocks_at(pts, o, f, g)
        pairs.append(
            dict(pair=pair, faces=[f[0], g[0]], diagonals=[f[2], g[2]], red_A=f[3], **data)
        )
        for kind, axes, params in parts:
            vertices, hexes = draw(meshes[kind], axes, params)
            indices = [ids.setdefault(p, len(ids)) for p in vertices]
            assert len(indices) == len(set(indices))
            start = len(cells)
            forward = vol(*axes) > 0
            for h in hexes:
                q = tuple(indices[i] for i in h)
                cells.append(q if forward else q[4:] + q[:4])
            blocks.append(
                dict(
                    pair=pair,
                    kind=kind,
                    start=start,
                    stop=len(cells),
                    axes=axes,
                    arguments=params,
                    flip=not forward,
                    local_to_global=indices,
                )
            )
    direct = sum(p["branch"] == "direct" for p in pairs)
    tight = sum("epsilon" in p for p in pairs)
    tri = any(p.get("trident") for p in pairs)
    saved = 0 if starred is None else 12  # A star block has 151 = 167 - 4 - 12 cells.
    assert (
        len(cells)
        == sum(6 if l["side"] == "crown" else 10 for l in layers)
        + 835
        - 109 * direct
        - 8 * tight
        - 4 * len(united)
        - 8 * tri
        - saved
    )
    if mode == "auto":
        both = all(opened(shape.labelled, k) for k in ("top", "bottom"))
        limit = 490
        if both:
            from .mantle import agree

            limit = (496 if three else 504, 403, 302)[(agree(shape.labelled) & 18).bit_count()]
        if starred is not None:
            limit -= 8
        assert len(cells) <= limit
    lines = [f"{len(ids)} {len(cells)}"] + [
        " ".join(map(integer_text, q)) for rows in (ids, cells) for q in rows
    ]
    info = dict(
        version=mode,
        branch="projection",
        layers=layers,
        mask=mask,
        direct_count=direct,
        two_seams=tight,
        star=starred,
        permutation=perm,
        point_order=[shape.order[i] for i in perm],
        center=o,
        pairs=pairs,
        blocks=blocks,
    )
    return ("\n".join(lines) + "\n").encode("ascii"), info


def save(mesh, path):
    with path.open("xb") as stream:
        with gzip.GzipFile("", mode="wb", fileobj=stream, mtime=0, compresslevel=6) as buf:
            buf.write(mesh)
