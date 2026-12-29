# Shortest paths in molecular graphs

[![Verify Lean proofs](https://github.com/sarveshkapre/molecular-graph-research/actions/workflows/verify.yml/badge.svg)](https://github.com/sarveshkapre/molecular-graph-research/actions/workflows/verify.yml)

Two graphs can have exactly the same number of pairs at each distance and exactly the same total number of shortest paths at each distance. What information about individual pairs survives these summaries?

Consider two nine-vertex graphs. Cancel all equal terms, and look at the number of shortest paths between the four remaining pairs at distance three.

| Graph | Counts per pair | Sum | Sum of squares | Sum of cubes |
| --- | --- | ---: | ---: | ---: |
| A | 2, 2, 2, 4 | 10 | 28 | 88 |
| B | 1, 3, 3, 3 | 10 | 28 | 82 |

Every other distance agrees. The third powers reveal the difference. [Run the example](demo.py) or [read the definitions and proof sketches](THEOREMS.md).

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
```

Use Python 3.10+ and the exact Lean release in [lean-toolchain](lean-toolchain), with `lean` and `leanchecker` on PATH. Lean 4.33.1 includes both executables. No Lake project, Mathlib, data download or additional package is required. With the toolchain installed the checks work offline.

```sh
BUILD_DIR="$(mktemp -d)" sh proofs/check.sh
```

The default command builds all 170 modules in dependency order with warnings treated as errors, prints selected statements and axiom lists from [Review.lean](proofs/Review.lean), then replays the declarations with `leanchecker`. A successful run exits with status zero. The generated census certificates are checked as Lean source. [The workflow](.github/workflows/verify.yml) also verifies that every source was compiled and replayed. Standard Lean foundations include propositional extensionality, classical choice and the quotient axiom.

## Context and reuse

The distance and shortest-path-count histogram appears in [Hermansson, Johansson and Watanabe (2015), p. 3](https://arxiv.org/pdf/1510.06492#page=3). Here we ask which changes to that histogram are possible under graph constraints and how many vertices they cost. [The guide](THEOREMS.md) gives assumptions, limitations and related work.

This is a research code release prepared with extensive AI assistance. Independent mathematical review and priority assessment remain open. Please cite the commit you use. See [CITATION.cff](CITATION.cff).

The [MIT license](LICENSE) covers the original code, examples and documentation in this repository. Third-party datasets and the research manuscript are outside this release.
