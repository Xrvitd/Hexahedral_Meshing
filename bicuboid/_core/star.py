"""The star block: a tilted cell and three sweeps from one pole, 1 + 3 * 50 = 151 cells.

Three of the faces that the tilted cell adds meet at one new vertex. Here their sweeps
start from the same pole, and each leaves out the first step on two sides. The block
replaces 159 cells of one pair. This lowers 496 to 488, and 490 to 482 when one end is
coplanar with its four neighbors. See docs/construction.md and lean/bound488/README.md.
"""

from fractions import Fraction as Q
from math import ceil

from .assemble import SPECIAL, coordinates, ratios, vol
from .crown import crown
from .focus import combine, fits, sweep
from .linear import add, flatten, hom, mul, sub, xyz
from .mantle import IDENTITY, MIRROR, SWAP, opened, reorder


def select(points, center, chosen):
    """Name the pair for the star, with the labelling it needs. Other plans stay as they are."""
    _, layers, mask, _ = chosen
    sides = [layer["side"] for layer in layers]
    if sides == ["anticipate", "bottom"] and mask == 13:
        return 1, chosen
    if sides == ["crown"] and mask == 7:
        order = IDENTITY if opened(points, "top") else SWAP
        p = reorder(points, order)
        first, second = (ratios([p[i] for i in f])[0] for f in SPECIAL[6:8])
        if first > second:
            order = reorder(order, MIRROR)
        inner, layer = crown(reorder(points, order), center)
        return 4, (inner, [layer], mask, order)
    return None, chosen


def apex(points):
    """An apex for the trident on pairs 4, 5 that also opens the star on pair 2.

    The first two tests are the sign conditions of trident.py. The third puts the apex
    on the X side of the plane through W, A and T, which makes margin() positive.
    Points near X, or near one point of the edge XW, satisfy all of them.
    """
    h = tuple(map(hom, points))
    C, B, A, W, Z, Y, X, _, K, J = h[1:11]
    middle = combine(h, [Q(1)] * 12)

    def plane(a, b, c, y):
        s = vol(a, b, c, y)
        assert s
        return lambda v: vol(a, b, c, v) / s

    walls = [plane(h[a], h[b], h[c], middle) for a, b, c, _ in SPECIAL]
    d, t = (ratios([points[i] for i in f])[2] for f in (SPECIAL[3], SPECIAL[2]))
    tests = [plane(W, A, add(mul(d, X), mul(t, Z)), X)]
    target, cut = middle, None
    if vol(Y, Z, B, J):
        assert vol(X, Y, A, J)
        p, s = plane(B, J, Z, Y), plane(B, J, Y, Z)
        assert max(p(C), p(K), p(W), s(X)) < 0
        step = Q(1)
        while p(target := add(add(C, K), mul(step, middle))) >= 0:
            step /= 2
        if p(X) > 0:
            cut = p(X) / (p(X) - p(W))
        tests += [lambda v: -p(v)]
        closed = [lambda v: -s(v)]
    else:
        closed = []

    def good(O):
        return min(f(O) for f in walls + tests) > 0 and all(f(O) >= 0 for f in closed)

    n = 1
    while True:
        # Move from X, or from just behind the cut on XW, toward the target.
        w = Q(0) if cut is None else Q(ceil(cut * 2**n), 2**n)
        O = combine((X, W, target), (1 - w, w, Q(1, 2**n)))
        if good(O):
            break
        n += 1
    # A nearby point with short coordinates usually passes the same tests.
    # It keeps the numbers in the mesh small.
    size = max(abs(x) for p in points for x in p)
    unit = Q(2) ** (size.numerator.bit_length() - size.denominator.bit_length())
    for bits in range(4, 260, 8):
        short = tuple(round(x / unit * 2**bits) * unit / 2**bits for x in xyz(O))
        if good(hom(short)):
            return short, Q(1, 2**n), dict(apex_step=n, apex_cut=cut, apex_bits=bits)
    return xyz(O), Q(1, 2**n), dict(apex_step=n, apex_cut=cut)


def frame(points, center, f, g):
    """Lifts with A + C = m B + D on the first face and A + Y = B + Z on the second."""
    (u, v, w), (t, y, z) = (ratios([points[i] for i in q]) for q in (f, g))
    A, B, C, D, Y, Z = (hom(points[i], s) for i, s in zip((*f, g[2], g[3]), (Q(1), t, v, w, y, z)))
    m = u / t
    assert add(A, C) == add(mul(m, B), D) and add(A, Y) == add(B, Z)
    alpha, _, lam, _ = coordinates((A, B, Z, hom(center)), D)
    assert lam < 0
    return (A, B, D, Y, Z), (v, w, t, y, z), m, alpha - 1 - m, -lam


def orient(points, center, rows):
    """Order the last pair of a solid with a coplanar end. The star fits one of the two orders."""
    f, g, u, v, direct = rows[4]
    ways = [(f, g, u, v, direct), (g, f, v, u, direct)]
    for row in sorted(ways, key=lambda row: SPECIAL.index(row[0])):
        if frame(points, center, *row[:2])[3] > 0:
            return [*rows[:4], row]
    raise AssertionError("Neither order admits a star.")


def poles(cell, m, lam, margin, O):
    """The tilted cell, its three disks (A, B, S, T) and a pole that sees all of them."""
    A, B, D, Y, Z = cell
    a = Q(1, 2)
    while 2 * lam * a > margin:
        a /= 2
    e = a / 2
    c = (e * (a + m) + a * (m + e)) / 2
    v = Q(1)
    while True:
        P = combine((A, B, Z, O), (1 - a, v, 1, 1))
        L = combine((A, B, Z), (c / v - a, v + 1 - e, 1))
        E, F, G, H = (add(i, mul(j, P)) for i, j in zip((A, B, Y, Z), (m, 1, 1, m)))
        disks = [(A, mul(m, B), E, D), (Y, G, B, mul(1 / m, Z)), (H, E, G, Z)]
        ratio, low, rise = [], [], [1 - L[3] / O[3]]
        for i, j, S, T in disks:
            x = coordinates((i, j, S, O), L)
            n = coordinates((i, j, S, O), sub(T, S))
            assert n[2] < 0
            r = -x[2] / n[2]
            y = add(x, mul(r, n))
            low += [x[1], x[2], y[0], y[1]]
            rise += [1 - x[3], 1 - y[3]]
            ratio.append(r)
        if min(low) > 0:
            break
        v *= 2
    # A multiple of the apex settles the remaining tests without changing the others.
    L = add(L, mul(1 << max(0, ceil(max(rise))).bit_length(), O))
    return (A, B, Y, Z, E, F, G, H), disks, ratio, L, dict(slide=a, height=v)


def plans(disks, ratio, L, O, back):
    """Sweep parameters. All first steps come from one linear form, so shared cells agree."""

    def plan(disk, r, k, step):
        A, B, S, T = disk
        if back:
            # The sweep starts at a red vertex. Read the disk in the other direction.
            A, B, S, T = B, A, sub(add(B, S), A), sub(add(B, T), A)
        rho = r * (1 + Q(1, 2**k))
        R = add(L, mul(rho, sub(T, S)))
        near = tuple(step * v[3] for v in (A, B, S, O))
        return A, B, S, T, O, L, R, rho, near, (1, 1, Q(4) ** k, 1), (2, 3) if back else (1, 2), 0

    levels = []
    for disk, r in zip(disks, ratio):
        k = 1
        while not fits(plan(disk, r, k, Q(1, 8**k)), coordinates):
            k += 1
        levels.append(k)
    step = Q(1, 8 ** max(levels))
    out = [plan(disk, r, k, step) for disk, r, k in zip(disks, ratio, levels)]
    assert all(fits(p, coordinates) for p in out)
    return out, step


def block(points, center, first, second, back):
    """151 cells for a tilted pair with the cell on the second face.

    With back=True both faces are read against the direction of their common edge and
    change places. The weight equations of the pair allow either reading.
    """
    weight = {}
    for q, kind, _, r, (c, b, d), _ in (first, second):
        assert kind == "tilted"
        weight.update(zip(q, (r, b, c, d)))
    f, g = first[0], second[0]
    if back:
        f, g = ((q[1], q[0], q[3], q[2]) for q in (g, f))
    O = hom(center)
    cell, (v, w, t, y, z), m, margin, lam = frame(points, center, f, g)
    assert margin > 0
    corners, disks, ratio, L, data = poles(cell, m, lam, margin, O)
    ways, step = plans(disks, ratio, L, O, back)
    a, b, c, d = (weight[i] / s for i, s in zip(f, (1, t, v, w)))
    y, z = weight[g[2]] / y, weight[g[3]] / z
    assert a == m * c and b == m * z
    colors = [(a, b / m, c, d), (y, z, a, b), (c, d, a, z)]
    groups = [[tuple(map(flatten, corners))]]
    for way, (i, j, k, l) in zip(ways, colors):
        groups.append(list(sweep(way, (j, i, l, k) if back else (i, j, k, l))))
    assert list(map(len, groups)) == [1, 50, 50, 50]
    data.update(star=True, disk_parameter=m, margin=margin, spacing=step, pole=L)
    return data, sum(groups, [])
