"""Compute every local minimum gap from the possible counts.

This checks the integer arithmetic. The claim that every integer vector is
realizable at a fixed distance d >= 8 uses the separate chain argument.
"""
from itertools import combinations
from math import factorial, gcd, prod

from spectrum import brute


def vandermonde(points):
    return prod(y - x for x, y in combinations(points, 2))


def by_minors(points):
    previous = 1
    values = []
    for size in range(1, len(points) + 1):
        current = 0
        for subset in combinations(points, size):
            current = gcd(current, vandermonde(subset))
        assert current % previous == 0
        values.append(current // previous)
        previous = current
    return values


def valuation(x, prime):
    assert x
    power = 0
    while x % prime == 0:
        x //= prime
        power += 1
    return power


def by_ordering(points):
    # No prime larger than the diameter divides a nonzero difference.
    values = [1] * len(points)
    for p in range(2, max(points) - min(points) + 1):
        if any(p % a == 0 for a in range(2, p)):
            continue
        costs = dict.fromkeys(points, 0)
        for k in range(len(points)):
            q = min(costs, key=costs.get)
            values[k] *= p ** costs.pop(q)
            for y in costs:
                costs[y] += valuation(y - q, p)
    return values


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    possible, _ = brute(17)
    for d in range(8, 18):
        points = sorted(possible[d])
        gaps = by_ordering(points)
        if len(points) <= 14:
            assert by_minors(points) == gaps
        assert all(gap % factorial(k) == 0 for k, gap in enumerate(gaps))
        print("distance", d, "attainable counts", len(points),
              "ratios to k! at k >= 1", [x // factorial(k) for k, x in enumerate(gaps) if k])
        if d in (9, 10):
            assert gaps[6] == (5040 if d == 9 else 720)
    # Re-read the two short descriptions and compare with explicit heading words.
    from chain_nine import LEFT, RIGHT
    assert LEFT == "0001" + "10"*22 + "001" + "22210001"*13 + "11221" + "10011221"*4 + "0110122"
    assert RIGHT == "22121210101" + "0001"*16 + "112" + "11101112"*8 + "210" + "012210"*8 + "100010"


if __name__ == "__main__":
    check()
