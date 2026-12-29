"""Three graphs with consecutive geodesic totals, using two independent switches.

This calculation uses only cell coordinates. Distance profiles of each piece are
checked *slot by slot*. Equal profiles cancel cross-piece contributions, including
all paths running along the common spine. Internal histograms are summed before
comparison. The line-graph check is independent of any polynomial formula.
"""
from collections import Counter, defaultdict
from itertools import pairwise
from math import comb
from pathlib import Path
import json

from verify_cells import add, alldirs, arrival, border, corners


def assemble(switches, data):
    # Spine at x = 0 or -1 in the drawing, with a gap between the copies.
    cells = {(-((j + 1) // 2), j) for j in range(6720 * (len(switches) - 1) + 6681)}
    for r, name in enumerate(switches):
        cells.update((i - 3360 * r, j + 6720 * r) for i, j in data[name])
    return cells


def components(cells):
    unseen = set(cells)
    while unseen:
        part = [unseen.pop()]
        for cell in part:
            for direction in alldirs:
                nxt = add(cell, direction)
                if nxt in unseen:
                    part.append(nxt)
                    unseen.remove(nxt)
        yield set(part)


def segments(cells):
    lengths = Counter()
    for a, b in alldirs[:3]:
        for x, y in cells:
            if (x - a, y - b) in cells or (x + a, y + b) not in cells:
                continue
            length = 2
            while (x + length * a, y + length * b) in cells:
                length += 1
            lengths[length] += 1
    assert sum((length - 1) * count for length, count in lengths.items()) == len(cells) - 1
    return lengths


def build(cells):
    g = defaultdict(set)
    for cell in cells:
        corners_of_cell = border(cell)
        for u, v in pairwise(corners_of_cell + corners_of_cell[:1]):
            g[u].add(v)
            g[v].add(u)
    assert len(g) == 4 * len(cells) + 2
    assert sum(map(len, g.values())) == 10 * len(cells) + 2
    for point, neighbors in g.items():
        assert 2 <= len(neighbors) <= 3
        assert neighbors == {add(point, c) for c in corners if add(point, c) in g}
    return g


def inspect(cells):
    assert sum(add(c, e) in cells for c in cells for e in alldirs) == 2 * (len(cells) - 1)
    assert len(list(components(cells))) == 1
    n = len(build(cells))
    spine = {c for c in cells if 2 * c[0] + c[1] in (0, -1)}
    base = build(spine)
    covered = set(base)
    profiles = {}
    vertices, edges = Counter(), Counter()
    counted = 0
    for patch in components(cells - spine):
        graph = build(patch)
        seam = tuple(sorted(graph.keys() & base.keys()))
        assert len(seam) == 2 and seam[0] in graph[seam[1]]
        assert seam not in profiles and covered.intersection(graph) == set(seam)
        covered.update(graph)
        points = list(seam) + sorted(graph.keys() - set(seam))
        ids = {p: i for i, p in enumerate(points)}
        g = [[ids[v] for v in graph[p]] for p in points]
        d = []
        for i in range(len(g)):
            r, counts = arrival(g, i)
            if i == 0:
                left = counts
            elif i == 1:
                right = counts
            d.append(r)
            vertices.update(zip(r[:i], counts[:i]))
        bonds = [(u, v) for u in range(len(g)) for v in g[u] if u < v]
        vertex_profile = sorted(zip(d[0], left, d[1], right))
        edge_profile = sorted((min(d[0][u], d[0][v]), min(d[1][u], d[1][v])) for u, v in bonds)
        profiles[seam] = vertex_profile, edge_profile
        # For distinct edges, distance in the line graph is one plus the
        # minimum of the four endpoint distances. The seam is counted here.
        for j, (u, v) in enumerate(bonds):
            x, y = d[u], d[v]
            edges.update(1 + min(x[z], x[w], y[z], y[w]) for z, w in bonds[:j])
        counted += comb(len(bonds), 2)
    assert len(covered) == n == 125798 and len(profiles) == 576
    assert edges.total() == counted == 7119120
    return (n, spine, profiles, segments(cells), edges), vertices


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = json.loads(Path(__file__).with_name("odd-pair.json").read_text())
    reference, previous = inspect(assemble("RR", data))
    for step, switches in enumerate(("RL", "LL"), start=1):
        current, histogram = inspect(assemble(switches, data))
        assert current == reference
        difference = histogram.copy()
        difference.subtract(previous)
        assert sorted([d, q, c] for (d, q), c in difference.items() if c) == sorted(data["expected"])
        assert {d for (d, q), c in difference.items() if c} == {52}
        moments = [sum(c * q**e for (d, q), c in difference.items()) for e in range(4)]
        assert moments == [0, 1, 4995, 6740155]
        print(switches, "vertices", current[0], "total geodesic increment", step,
              "segment lengths", sorted(current[3].items()), "patch edge pairs", current[4].total())
        previous = histogram


if __name__ == "__main__":
    main()
