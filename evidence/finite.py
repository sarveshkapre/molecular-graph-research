"""Reconstruct the 35-cell twins and, optionally, do the full 4,678-vertex BFS."""
import json
import sys
from math import comb
from pathlib import Path
from lattice import distH, counts, powers, graph, induced, delta


def read(name):
    return json.loads(Path(__file__).with_name(name).read_text())


def histogram(cells, n):
    shape = list(map(tuple, cells))
    adjacency, _ = graph(shape)
    assert len(adjacency) == n and len(set(shape)) == len(shape)
    assert induced(shape)
    assert sum(map(len, adjacency)) // 2 - n + 1 == len(shape)
    h = distH(shape)
    assert h.total() == comb(n, 2)
    if n == 140:
        assert h == counts(*powers(adjacency))
    return h


def changes(diff, e):
    totals = {}
    for d, q, c in diff:
        totals[d] = totals.get(d, 0) + c * q**e
    return {d: v for d, v in totals.items() if v}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    cells = read("pair35.json")
    assert all(len(c) == 35 for c in cells)
    diff = delta(*(histogram(c, 140) for c in cells))
    assert not any(changes(diff, e) for e in range(3))
    assert changes(diff, 3) == {9: -6, 10: -12, 11: -78, 12: -126, 13: -366, 14: -312, 15: -450}
    print("140 vertices", len(diff), "changed bins. Third moment differences", changes(diff, 3))
    if "--full" in sys.argv:
        z = read("isolated.json")
        diff = delta(*(histogram(z[side], 4678) for side in ("a", "b")))
        assert sorted(diff) == sorted(map(tuple, z["change"]))
        assert not any(changes(diff, e) for e in range(3))
        assert changes(diff, 3) == {32: 432}
        print("4678 vertices", comb(4678, 2), "pairs per graph. Third moment differences", changes(diff, 3))
