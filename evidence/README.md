# Reproduce the finite results

Use Python 3.10 or newer, with assertions enabled. There are no Python package or data downloads. From the repository root, choose a run.

```sh
python3 -IB evidence/run.py
python3 -IB evidence/run.py --full
python3 -IB evidence/run.py --census 10
python3 -IB evidence/run.py --census 14
```

The default checks the nine-vertex minimum, the 35-cell pair, the 802-vertex chains, all seven short distances, generalized factorials and a small distance spectrum. The full run adds every other calculation except the cell census. The census needs a C++17 compiler named `c++` or specified by `CXX`. The 14-cell run is the slowest and uses several GB of memory. Ten cells give a short check that includes the first unequal histograms. All outputs go to a temporary directory by default. Add `--output path/to/new-directory` to keep the inputs and reports. The directory must not exist yet.

## What is checked

| Entry point | Verification |
| --- | --- |
| [small.py](small.py) | Re-enumerate 838 connected subcubic graphs through order nine by adding a vertex and using color refinement with individualization. Recheck the unique pair directly by integer walk counts. |
| [small_shells.py](small_shells.py) and [short_walks.py](short_walks.py) | Compare the 364 short terminal patterns with integer walk counts on separately assembled chains. Compute the exact lattice indices and moment gaps for the spanning vectors at distances three through seven. |
| [finite.py](finite.py) | The [35-cell pair](pair35.json) on 140 vertices per graph has equal moments through order two and a third-power difference of −6 at distance nine. Several distances change. In the full run, count all 10,939,503 pairs per graph in [the 4,678-vertex example](isolated.json). |
| [verify_cells.py](verify_cells.py) | Reconstruct both isolated changes from coordinates, including the [62,822-vertex example](odd-pair.json). Check the cell tree, every bond, the spine, the 288 attachment profiles in the large example and the patch histograms. Its 28 changed bins are all at distance 52. |
| [interval.py](interval.py) | Assemble three 125,798-vertex graphs on a common spine. Verify equal distance profiles for vertices and edges, equal maximal segment lengths and identical distance distributions. The geodesic totals rise by one twice. |
| [fork.py](fork.py) | For each of two stem lengths check 1,023 upper suffixes through length nine. For suffixes through length three also compute the full four signed comparisons for four lower words. |
| [smoothing.py](smoothing.py) | Exact integer checks of a rational smoothing filter in 93 cases through order 20. Of these, 57 use rounding. The code rounds a polynomial multiplier and checks the surviving moments. |
| [determinant.py](determinant.py) and [compressed.py](compressed.py) | Find integer combinations of short-word determinants and verify the binary expansion for k from 1 to 256. Full histogram expansion in the second program is limited to k through 20. Floating-point mass ratios are display values only. |
| [fibonacci.py](fibonacci.py) | Check 18,290,069 pairs of vertices on induced chains through eleven cells, with first heading fixed. Retain reflections and reversal. Verify the maximum for every distance through 257 on a 128-cell zigzag. |
| [spectrum.py](spectrum.py) | Compare the factorization criterion to 217,292 recurrence states through height 31. Build a chain for every q from 1 to 2,700 at its first possible distance and each of the next five distances. Check by graph traversal. |
| [shell_basis.py](shell_basis.py) | Test 26,983 triangular columns at distances ≥8, using each q through 2,700 with up to nine extra steps. Check the 16 terminal pairs on 26,336 distinct chains directly. Generate a large pair at distance nine. |
| [verify_nine.py](verify_nine.py) and [walk9.py](walk9.py) | Read the generated cell lists. Recompute shells through distance 14 by breadth-first traversal, then independently verify through distance nine by sparse walk powers. Both graphs have 84,358 vertices. Other distances differ. |
| [chain_nine.py](chain_nine.py) | Recompute the smaller example on two chains of 200 cells. Cross-check their distance-nine counts by short supporting intervals. Full traversal covers 321,201 unordered pairs per chain. |
| [gaps.py](gaps.py) | Compute local minima from the attainable sets by prime orderings through distance 17. Cross-check by gcds of Vandermonde minors for sets of at most 14 elements. Verify the compressed descriptions of the 200-cell chains. |

## The lattice census

The [C++ generator](census/census.cpp) adds every neighboring cell and canonicalizes under translations and the twelve lattice symmetries. It retains hole-free shapes using the cycle rank. Its 64-bit signature is only a bucket index. Equal first two summaries imply equal signatures, and any spurious collision is detected by the [independent walk-power check](census_check.py). The latter also checks that each candidate is a distinct canonical shape within its bucket.

The [shape totals](census/enumerated.csv) and [exact moment summary](census/moments.csv) give reference values for every size. Through 14 cells there are 17,686 unordered pairs tied on moments zero and one. Of these, 415 differ first at order two and 17,271 have identical full histograms. These are counts of shapes up to lattice symmetries. They include shapes outside the induced tree class. This is separate from the nine-vertex Lean census.

## How to interpret the checks

For a cell (i,j) use center (2i+j, 3j) and offsets (±1,±1), (0,±2). Build edges around each cell, identifying coincident endpoints and counting a shared edge once. In a fixed direction string, 0, 1, 2 mean east, southeast and southwest, respectively. In some transfer scripts L denotes the straight step, A an away turn and T a turn toward the nearer endpoint.

The large examples do not require traversing every pair across a long spine. A branch meets the rest at a single edge. Matching multisets of its two endpoint distances and counts make all contributions across that edge agree. Internal counts may then be added. For two distinct edges the line-graph distance is one plus the minimum of the four endpoint distances. The edge check uses the corresponding endpoint minima and counts 7,119,120 within-patch edge pairs per graph, including seam edges. Shared contributions cancel.

A successful run checks the finite inputs above. The [proof guide](../HEXAGONS.md) identifies which infinite statements are formalized. All inputs describe mathematical graphs.
