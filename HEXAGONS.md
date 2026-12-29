# Shortest paths in fused hexagons

Two vertices at distance d may have several shortest paths. For each positive integer q, H(d,q) counts the unordered pairs with exactly q such paths. The e-th moment at d is the sum of q^e H(d,q) over q. In particular, the zeroth moment counts pairs.

There are two different inverse problems. The distinction matters even on chains of hexagons.

| What must be fixed? | What can be prescribed? | Qualification |
| --- | --- | --- |
| Every histogram except the one at D | Differences of moments 0 through k at D | For every sufficiently large D depending only on k, with equality of pair counts and the integer conditions below |
| Only the graph order | Any signed difference at one d ≥ 8, on the counts attainable there | Changes at other distances are allowed |

The geometric graphs here are finite unions of hexagons in the honeycomb. The graph of cells sharing a side is a tree. The union of cell edges is induced on its vertices, so an unlisted bond between two selected lattice vertices is forbidden.

## A worked example

At distance nine the counts are 1, 2, 3, 4, 5, 7 and 8. In these two unbranched 200-cell chains there are 1,741 pairs at this distance on each side.

| Number of shortest paths | 1 | 2 | 3 | 4 | 5 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First chain | 412 | 334 | 444 | 185 | 226 | 96 | 44 |
| Second chain | 407 | 362 | 381 | 255 | 191 | 103 | 42 |
| Difference | 5 | −28 | 63 | −70 | 35 | −7 | 2 |

Multiply the last row by the powers of the column headings and sum. The totals for orders zero through six are 0, 0, 0, 0, 0, 0 and 5,040. The six lower equations have rank six on these seven columns. Their rational kernel is one-dimensional, and the displayed integer vector is primitive. Thus no smaller positive sixth-power difference is possible at distance nine. At distance ten the full interval from 1 to 8 is attainable. A sixth forward difference on 1 through 7 gives 720, and the fixed-distance construction realizes it.

[Rebuild the two chains](evidence/chain_nine.py) from a string of 199 links for each. The two full histograms already differ at distance three. These witnesses do not establish isolation or minimum graph size.

## Which counts can occur?

With respect to a source, a shared edge has endpoint distances h, h+1 and positive counts a, b. Adjacent vertices have opposite colors. Beginning at (0,1,1), the three disjoint exits from a new hexagon give the following moves.

| Exit | Next state |
| --- | --- |
| Straight | (h+2, a, a+b) |
| Away from the nearer endpoint | (h+2, b, a+b) |
| Toward the nearer endpoint | (h+1, a, a) |

A path between two vertices uses only the chain connecting their cells. Any excursion into a side branch must revisit one endpoint of its seam or replace a single edge with a longer path. Thus the moves give all readings, even in branched graphs. A near or far endpoint yields (h,a) or (h+1,b).

**Maximum.** Write F₀=0 and F₁=1. Induction bounds a by F at index floor(h/2)+1, and b at index floor(h/2)+2. Alternating turns attain the resulting maximum F at index floor((d+3)/2) for every d≥1.

**Exact set.** For t≥2, minimize the number L(t) of sorted subtractions taking (a,t) to (1,1), over coprime a below t. Put λ(1)=1. For q≥2 minimize the following cost over all factorizations of q into integers t≥2, allowing the single factor q.

    λ(q) = min (sum over factors t of (2 L(t)+3) − 2)

Then q occurs at positive distance d precisely when λ(q)≤d. Between resets the coprime pair follows reversible sorted additions. To use a factor at a reset it must become the nearer count, requiring at least one more addition after its appearance as the larger entry. Reading the final larger entry saves two. Conversely, a shortest addition word followed by an away move and a reset multiplies equal entries by the desired factor. Omit that last move pair for the last factor and read the far endpoint. Initial neutral blocks add three to the distance. An initial turn and a terminal extension provide the other two residues. In particular λ(6)=10 via 2·3, whereas the single factor 6 would cost 11.

## Formal coverage

The files use the namespace `Geodesics.Hex`. The abstract class `Mosaic` includes specified small caps and free-edge joins. The class `Paths.Built` starts only with single hexagons and joins two already constructed pieces along a free edge.

* [HexMetric.lean](proofs/HexMetric.lean) gives the exact distance and count across a shared edge. An ordered profile records both distances and both counts from each vertex to the two endpoints. Identical profiles preserve contributions from outside.
* [HexTransfer.lean](proofs/HexTransfer.lean) and [HexExact.lean](proofs/HexExact.lean) transfer integer data to one distance and give the odd-multiplier construction.
* [HexMinimum.lean](proofs/HexMinimum.lean) proves `minimumGap`. For each k≥1 and every sufficiently large D it constructs two equal-order nonisomorphic patches with equal lower moments at every distance, equal full histograms off D and difference k! at D. Every edge belongs to a six-cycle and to a perfect matching.
* [HexBasis.lean](proofs/HexBasis.lean) proves `classification`. Define U on polynomials by U(x^i)=uᵢ for 0≤i≤k and extend linearly. The integer criterion is u₀=0 and j! divides U(x(x−1)…(x−j+1)) for 1≤j≤k. One cutoff works for all admissible vectors. Correct the orders successively with isolated factorial units.
* [HexSpectrum.lean](proofs/HexSpectrum.lean) proves `Paths.spectrum` and `Paths.maximum`. [HexPrice.lean](proofs/HexPrice.lean) proves the product cost as a finite derivation in `Paths.Budget`. [HexBins.lean](proofs/HexBins.lean) certifies the recurrence, including the missing six at nine and its appearance at ten. [HexRecover.lean](proofs/HexRecover.lean) gives the support restriction and a sufficient number of moments for recovery.
* [ShellFull.lean](proofs/ShellFull.lean) proves `Paths.surjective`. At a single d≥8 the support restriction is sufficient for any integer difference on two equal-order graphs in `Paths.Built`. [ShellSharp.lean](proofs/ShellSharp.lean) proves `Paths.sharp`. The first k moments recover that row exactly when k is at least the number of attainable counts. Other distances may change.
* [ShellNine.lean](proofs/ShellNine.lean) proves `Paths.exactSix`. With orders zero through five tied at the chosen distance, every sixth-power gap is a multiple of 5,040 at d=9 and a multiple of 720 at d=10. Each bound is attained in the abstract class.

The embedding into the honeycomb, the logarithmic upper bound on the distance of an isolated change, simultaneous prescriptions at separated distances, preservation of the edge polynomial and the general determinant formula use written arguments. The [finite checks](evidence/README.md) test concrete witnesses, including the two 200-cell chains. The formal existence results do not identify those particular chains.

After compiling the package, set `LEAN_PATH` to the build directory. This small downstream proof uses the released declaration to rule out a gap of 6! at distance nine and establish its existence at ten.

```lean
import ShellNine
open Geodesics.Hex.Paths

theorem nine_vs_ten : (¬ Gap 9 6 720) ∧ Gap 10 6 720 := by
  refine ⟨fun h => ?_, exactSix.2.1⟩
  have a : (5040:Int) ∣ 720 := exactSix.1.2 720 h
  exact (by decide : ¬ (5040:Int) ∣ 720) a
```

## The fixed-distance construction

For a bent chain, compare the four choices that keep or delete its two terminal cells. In the signed combination 11 + 00 − 10 − 01, only the sixteen pairs joining the exclusive vertices at opposite ends survive. Mount two copies at the bend on spacers longer than the largest observed distance, well apart on a common spine. At the two sites one graph uses 11 and 00, the other 10 and 01. The numbers of cells balance. Within the observed range no changed pair can reach the spine from a variable end.

After the first bend the four endpoint states have heights h,h+1,h+1,h+2 and pairs X,X,Y,X+Y with X≤Y componentwise. All later moves act by a common linear map. The sixteen pairs fall into five successive distances. [shell_basis.py](evidence/shell_basis.py) selects a word for each desired count q at distance d≥8. In the row at d its largest count is q and occurs exactly once. The columns are therefore triangular with diagonal one. Eliminating in descending order realizes any integer vector. Distances separated by at least five can be treated together. The code checks the construction over finite ranges, including a larger 84,358-vertex realization of the displayed difference.

If S is the set of attainable counts, interpolation gives recovery using the first |S| moments starting at zero. A nonzero integer vector killing the first |S|−1 powers exists by Vandermonde rank, and the construction realizes that vector. For 1≤k<|S|, let Vⱼ be the gcd of the absolute Vandermonde determinants on j-element subsets of S. The first k+1 powers generate an integer column lattice of index Vₖ₊₁. Projecting away the last coordinate gives the lattice of index Vₖ. So the least positive change in that coordinate at fixed lower powers is Vₖ₊₁/Vₖ. This is the [Bhargava factorial](https://doi.org/10.1080/00029890.2000.12005273) of S. See the [maximal-minor identity](https://arxiv.org/pdf/1602.00166#page=3) and [two integer computations](evidence/gaps.py).

## Why eight is the cutoff

For two graphs with the same number of cells, these are all possible differences at one distance. The common graph order can grow. Coordinates are in increasing order of multiplicity. Gaps start with order zero and assume that all previous orders are fixed. A dash means no coordinate can vary.

| Distance | Multiplicities | Lattice of differences | Moments needed | Least positive gaps |
| --- | --- | --- | ---: | --- |
| 1 or 2 | 1 | 0 | 0 | — |
| 3 or 4 | 1, 2 | ℤ × 0 | 1 | 1 |
| 5 | 1, 2, 3 | ℤ² × 0 | 2 | 1, 1 |
| 6 | 1, 2, 3 | ℤ² × 2ℤ | 3 | 1, 1, 4 |
| 7 | 1, 2, 3, 4, 5 | ℤ³ × 2ℤ × ℤ | 5 | 1, 1, 2, 12, 24 |
| ≥ 8 | All attainable counts | All integer vectors | Size of the support set | Generalized factorials |

Write n for the number of cells, L for the number of straight three-cell runs and T for the number of bent three-cell runs. Each run is unoriented. Pairs in one cell and terminal pairs across a single seam give H(1,1)=5n+1, H(2,1)=8n−2, H(3,2)=3n, H(4,2)=4(n−1) and H(5,3)=2(n−1). Two-seam paths give H(5,2)=2L+3T, H(6,3)=4L+2T, H(7,4)=2L and H(7,5)=T. In particular the fourth coordinate at seven is always even.

To check that longer paths do not affect these entries, count the 16 terminal pairs for each of the 364 turn patterns across one to six links. Crossing m links costs at least m+1 edges. [The construction](evidence/small_shells.py) tests the remaining generators by placing the two-terminal comparisons on long spacers. Bending the last link of a straight chain supplies one more generator. [A separate check](evidence/short_walks.py) assembles abstract cycles, counts terminal walks directly, then divides out the two parity constraints and checks that the remaining lattice has index one. These short-distance arguments are outside the Lean scope of this version.

## Related questions

[Knor et al.](https://doi.org/10.1007/s00009-026-03159-3) study total geodesic counts. Repeated copies of an isolated order-one unit on one spine allow consecutive totals at fixed vertex-distance distribution. Opposite cap comparisons with and without a final lower cell also preserve the multiset of maximal straight segment lengths. Together with the number of hexagons these are the extra inputs in [Li, Chen and Wu, Theorem 1](https://doi.org/10.46793/match.92-3.761L) for the edge-distance distribution. [interval.py](evidence/interval.py) checks three such graphs directly, including the edge distances. The general degree bounds of [Benjamini and Tzalik](https://arxiv.org/abs/2311.10014) and [Yu and Zhu](https://arxiv.org/abs/2609.02334) concern one pair at a time.
