"""Recompute every candidate bucket with integer walk powers.

Usage: python3 -B census_check.py DIRECTORY
The directory must contain the output from census/census.cpp.
"""
import csv
import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

from lattice import canon, counts, graph, moments, powers


def check(folder):
    if not __debug__:
        raise RuntimeError("Run without -O")
    reference = Path(__file__).parent / "census"
    with (folder / "enumerated.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    assert 1 <= len(rows) <= 14
    with (reference / "enumerated.csv").open() as stream:
        assert rows == list(csv.DictReader(stream))[:len(rows)]
    buckets, pairs, first_two, same = Counter(), Counter(), Counter(), Counter()
    with (folder / "candidates.jsonl").open() as stream:
        for index, line in enumerate(stream, start=1):
            shapes = [tuple(map(tuple, shape)) for code, shape in json.loads(line)]
            m = len(shapes[0])
            assert len(shapes) >= 2 and len(shapes) == len(set(shapes))
            assert 1 <= m <= len(rows)
            buckets[m] += 1
            tests = []
            for cells in shapes:
                assert len(cells) == m and canon(cells) == cells
                g, _ = graph(cells)
                assert sum(map(len, g)) // 2 - len(g) + 1 == m
                histogram = counts(*powers(g))
                tests.append((moments(histogram, 2), histogram))
            # A hash collision must never count as equality. For this run
            # every single candidate is expected to survive the exact test.
            for (a, x), (b, y) in combinations(tests, 2):
                assert a[:2] == b[:2]
                pairs[m] += 1
                first_two[m] += a[2] != b[2]
                same[m] += x == y
                assert (a[2] == b[2]) == (x == y)
            if index % 1000 == 0:
                print("Recomputed", index, "buckets", flush=True)
    print("cells,hole_free,ties,first_change_2,same_histogram")
    with (reference / "moments.csv").open() as stream:
        expected = list(csv.reader(stream))[1:]
    for m, row in enumerate(rows, start=1):
        assert buckets[m] == int(row["buckets"])
        assert pairs[m] == int(row["possible_pairs"]) == same[m] + first_two[m]
        result = [m, int(row["disks"]), pairs[m], first_two[m], same[m]]
        assert result == list(map(int, expected[m - 1]))
        print(*result, sep=",")
    print("Totals through", len(rows), "cells", pairs.total(), first_two.total(), same.total())


if __name__ == "__main__":
    check(Path(sys.argv[1]))
