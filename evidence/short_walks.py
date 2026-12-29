"""Check the exceptional rows a second way, using actual glued cycles.

No coordinates or orientation recurrences are used to count paths. Each
terminal pair is counted by the first positive entry in the walk powers.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json

from small_shells import all_cases


def terminal_counts(turns):
    # The endpoints of the entry seam always occupy positions zero and one.
    cycles = [[0, 1, 2, 3, 4, 5]]
    u, v = 0, 1
    for i in range(len(turns) + 1):
        a = 6 + 4*i
        cycle = [v, u, a, a+1, a+2, a+3]
        cycles.append(cycle)
        if i < len(turns):
            j = 3 + turns[i]
            u, v = cycle[j:j+2]
    adj = [set() for _ in range(6 + 4*(len(turns) + 1))]
    for cycle in cycles:
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            adj[a].add(b)
            adj[b].add(a)
    assert max(map(len, adj)) == 3
    rows = {}
    for source in cycles[0][2:]:
        unseen = set(cycles[-1][2:])
        power = [int(i == source) for i in range(len(adj))]
        for d in range(1, 8):
            power = [sum(power[i] for i in ns) for ns in adj]
            for v in list(unseen):
                if power[v]:
                    unseen.remove(v)
                    rows.setdefault(d, Counter())[power[v]] += 1
    return rows


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]) if a)


def index(rows):
    # Full-rank integer column lattice. A zero result signals lost rank.
    n = len(rows)
    return gcd(*(det([[row[j] for j in cols] for row in rows])
                 for cols in combinations(range(len(rows[0])), n)))


def check():
    tables = all_cases()
    for m in range(1, 7):
        for choices in product((-1, 0, 1), repeat=m-1):
            code = "".join("LSR"[t+1] for t in choices)
            observed = terminal_counts(choices)
            assert observed == tables[m][code], (m, code, observed)
            if m >= 3:
                assert all(d >= 4 and max(row) <= {4: 1, 5: 1, 6: 2, 7: 3}[d]
                           for d, row in observed.items())

    report = json.loads(Path(__file__).with_name("small-shells.json").read_text())
    assert report["n"] == 364
    for d, scales, expected in [
        (3, (1,), [1]), (4, (1,), [1]), (5, (1, 1), [1, 1]),
        (6, (1, 1, 2), [1, 1, 4]), (7, (1, 1, 1, 2, 1), [1, 1, 2, 12, 24]),
    ]:
        columns = report["pivots"][str(d)] + [report["tip"][str(d)]]
        assert all(1 <= int(q) <= len(scales) for c in columns for q in c)
        rows = []
        for i, scale in enumerate(scales, 1):
            row = [c.get(str(i), 0) for c in columns]
            assert all(x % scale == 0 for x in row)
            rows.append([x // scale for x in row])
        assert index(rows) == 1
        powers, gaps, last = [], [], 1
        for k in range(len(scales)):
            powers.append([sum(int(q)**k * freq for q, freq in col.items())
                           for col in columns])
            current = index(powers)
            assert current and current % last == 0
            gaps.append(current // last)
            last = current
        assert gaps == expected
        print("Distance", d, "initial gaps from lattice indices", gaps)
    print("All 364 terminal tables agree with direct walk counts.")


if __name__ == "__main__":
    check()
