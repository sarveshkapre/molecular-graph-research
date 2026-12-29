# Shortest paths in molecular graphs

[![Verify proofs and finite examples](https://github.com/sarveshkapre/molecular-graph-research/actions/workflows/verify.yml/badge.svg)](https://github.com/sarveshkapre/molecular-graph-research/actions/workflows/verify.yml)

Two graphs can have exactly the same number of pairs at each distance and exactly the same total number of shortest paths at each distance. What information about individual pairs survives these summaries?

Consider two nine-vertex graphs. Cancel all equal terms, and look at the number of shortest paths between the four remaining pairs at distance three.

| Graph | Counts per pair | Sum | Sum of squares | Sum of cubes |
| --- | --- | ---: | ---: | ---: |
| A | 2, 2, 2, 4 | 10 | 28 | 88 |
| B | 1, 3, 3, 3 | 10 | 28 | 82 |

Every other distance agrees. The third powers reveal the difference. [Run the example](demo.py) or [read the definitions and proof sketches](THEOREMS.md).

## New in 0.2.0

At distance nine, a pair in a tree of fused hexagons can have 1, 2, 3, 4, 5, 7 or 8 shortest paths. Six first occurs at distance ten. That missing number changes the smallest possible sixth-power gap from 720 at distance ten to **5,040** at distance nine, when only the selected distance is constrained.

[Two chains of 200 hexagons](evidence/chain_nine.py) show the nine-step gap on 802 vertices each. Their histograms also differ at other distances. A separate construction holds the entire histogram fixed everywhere else and achieves the minimum k! at sufficiently large distances.

* [Hexagons, recovery and examples](HEXAGONS.md) distinguishes the two problems and maps the new results to their evidence.
* [Reproduce the calculations](evidence/README.md) from integer coordinates, with no external datasets.
* [Exact recovery](proofs/ShellSharp.lean) and [the two sixth-power gaps](proofs/ShellNine.lean) are checked for abstract graphs formed by joining hexagons at free edges. The placement on the honeycomb is a separate geometric argument.
* [Improved size bound](proofs/TrimSharp.lean) for an unrestricted first gap in bipartite graphs of maximum degree three.

At distances below eight there are additional constraints. For example, the number of pairs with four shortest paths of length seven equals twice the number of straight three-cell runs. See [all seven exceptional distances](HEXAGONS.md#why-eight-is-the-cutoff).

## Results and entry points

* [The smallest example](proofs/Small.lean) is unique up to isomorphism and exchange of the graphs under the stated degree and moment assumptions. The census includes nonbipartite graphs.
* [Realization](proofs/Realize.lean) constructs an arbitrary finite, mass-preserving signed change of shortest-path counts at one distance in connected bipartite graphs of maximum degree three. [Classification](proofs/Lattice.lean) gives the exact integrality conditions for moment differences.
* [The size theorem](proofs/Rate.lean) gives matching exponential growth rates for the minimum number of vertices at the smallest possible first discrepancy. [The polynomial construction](proofs/ChGraph.lean) shows how much the size can fall when the discrepancy is allowed to grow. [Arithmetic restrictions](proofs/Trade.lean) explain part of that tradeoff.
* [Fused hexagons](proofs/Four.lean) and [distortion bounds](proofs/Stretch.lean) concern a different question. How local can a pair be if it must have more than one shortest path, and still connect the entire graph through such pairs?

These are theorems about unweighted graph models. A degree bound alone does not establish a chemically realizable structure, a measured property or improved predictions.

## Verify

Run from the repository root. The small examples use only the Python standard library.

```sh
python3 -B demo.py
python3 -IB evidence/run.py
```

Use Python 3.10+ and the exact Lean release in [lean-toolchain](lean-toolchain), with `lean` and `leanchecker` on PATH. Lean 4.33.1 includes both executables. No Lake project, Mathlib, data download or additional package is required. With the toolchain installed the checks work offline.

```sh
work="$(mktemp -d)"
BUILD_DIR="$work" sh proofs/check.sh > "$work/proofs.log" 2>&1 &&
  python3 -B verify_log.py "$work/proofs.log"
```

The default command builds all 243 modules in dependency order with warnings treated as errors, prints selected statements and axiom lists in [Review.lean](proofs/Review.lean) and the extension modules, then replays the declarations with `leanchecker`. A successful run exits with status zero. The generated census certificates are checked as Lean source. [The workflow](.github/workflows/verify.yml) also verifies that every source was compiled and replayed and that each requested axiom report appears in the correct module. Separate Linux jobs run the numerical examples and full lattice census. Standard Lean foundations include propositional extensionality, classical choice and the quotient axiom.

## Context and reuse

The distance and shortest-path-count histogram appears in [Hermansson, Johansson and Watanabe (2015), p. 3](https://arxiv.org/pdf/1510.06492#page=3). Here we ask which changes to that histogram are possible under graph constraints and how many vertices they cost. [The guide](THEOREMS.md) gives assumptions, limitations and related work.

This is a research code release prepared with extensive AI assistance. Independent mathematical review and priority assessment remain open. Please cite the commit you use. See [CITATION.cff](CITATION.cff).

The [MIT license](LICENSE) covers the original code, examples and documentation in this repository. Third-party datasets and the research manuscript are outside this release.
