"""Independent fixed-shell check by powers of the adjacency matrix.

At distance nine the first nonzero walk count must occur in the ninth power.
Retain only sparse rows and compare against every earlier layer. No transfer
rules, construction subroutines, breadth-first queue, or external dependencies.
"""
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path
import json


def read_graph(cells):
    cells = [tuple(x) for x in cells]
    assert len(cells) == len(set(cells)) == 21089
    pool = set(cells)
    directions = ((1, 0), (1, -1), (0, -1), (-1, 0), (-1, 1), (0, 1))
    pending = [cells[0]]
    seen = set(pending)
    dual_edges = 0
    for i, j in pending:
        for a, b in directions:
            p = i + a, j + b
            if p in pool:
                dual_edges += 1
                if p not in seen:
                    seen.add(p)
                    pending.append(p)
    assert pool == seen and dual_edges == 2 * (len(pool) - 1)
    corners = ((1, 1), (0, 2), (-1, 1), (-1, -1), (0, -2), (1, -1))
    graph = defaultdict(set)
    for i, j in cells:
        ring = [(2 * i + j + x, 3 * j + y) for x, y in corners]
        for a, b in zip(ring, ring[1:] + ring[:1]):
            graph[a].add(b)
            graph[b].add(a)
    assert len(graph) == 4 * len(pool) + 2 == 84358
    assert sum(map(len, graph.values())) == 10 * len(pool) + 2
    for (x, y), neighbors in graph.items():
        assert 2 <= len(neighbors) <= 3
        assert neighbors == {(x + a, y + b) for a, b in corners if (x + a, y + b) in graph}
    ids = {p: i for i, p in enumerate(graph)}
    return [tuple(ids[v] for v in adj) for adj in graph.values()]


def multiplicities(g):
    result = [Counter() for _ in range(10)]
    for s in range(len(g)):
        row = {s: 1}
        known = {s}
        for d in range(1, 10):
            nxt = {}
            for u, ways in row.items():
                for v in g[u]:
                    nxt[v] = nxt.get(v, 0) + ways
            for v in nxt.keys() - known:
                if v > s:
                    result[d][nxt[v]] += 1
            known.update(nxt)
            row = nxt
    return result


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    fixture = json.loads(Path(__file__).with_name("distance-nine.json").read_text())
    a, b = (multiplicities(read_graph(fixture[k])) for k in ("G", "H"))
    assert a[5] != b[5]  # local recovery only, not an isolated separation
    assert a[9].keys() == b[9].keys() == {1, 2, 3, 4, 5, 7, 8}
    diff = a[9].copy()
    diff.subtract(b[9])
    assert diff == Counter({1: 5, 2: -28, 3: 63, 4: -70, 5: 35, 7: -7, 8: 2})
    powers = [sum(q**e * n for q, n in diff.items()) for e in range(7)]
    assert powers == [0] * 6 + [5040] and gcd(*diff.values()) == 1
    print("Distance 9", sorted(a[9].items()), sorted(b[9].items()))
    print("Moment differences at distance 9", powers)
    print("Distance 5 is different", a[5].total() - b[5].total())


if __name__ == "__main__":
    main()
