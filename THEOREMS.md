# How much information survives a shortest-path summary?

A proof guide for the Lean sources. All theorems below refer to ordinary finite, simple, connected, undirected graphs with unit edges. Lean also allows the empty graph where no vertex is quantified. The constructed graphs are nonempty. They need not be physically realizable molecules. The graphs and theorems are exact. Associations with named compounds, spectral numerics, chemical data quality and regression fit remain separate questions.

**The central claim.** We can control the *entire change* in a shortest-path histogram at a single distance, even in graphs with degree at most three and a two-coloring. The resulting extremal problem has two very different answers. If the first difference at moment order k has the least possible positive magnitude, the minimum graph order grows like the square root of 2^k. If any nonzero magnitude is allowed, polynomially many vertices suffice. This is a claim about the graph constructions and bounds. The histogram, the moment transforms, root-multiplicity estimates and several other ingredients have substantial prior literature.

## 1 · Definitions and a small example

Let d(u,v) be the number of edges on a shortest path and let q(u,v) count such paths. For unordered pairs of distinct vertices write

    H(d,q) = number of pairs at distance d with exactly q shortest paths
    M_e(d) = Σ_q H(d,q) q^e                     e = 0,1,…
    F_d(z) = Σ_q [H_G(d,q) − H_H(d,q)] z^q .

A distance shell is the set of pairs at one fixed d. The total of row d in H is M₀(d). M₁(d) counts shortest paths, once per unoriented path. Losing information from H does not imply failure of every other graph representation. Even the complete H is not a complete isomorphism invariant. For example, in a tree q is always one, so H contains just the distance distribution.

The nine-site case makes the loss concrete. At distance 3, cancel all identical entries in the two rows. In graph A the remaining multiplicities are 2, 2, 2, 4. In B they are 1, 3, 3, 3.

|Power e|A|B|A minus B|
|---:|---:|---:|---:|
|0|4|4|0|
|1|10|10|0|
|2|28|28|0|
|3|88|82|6|

No other shell changes. The difference polynomial is z(z−1)³. The two graphs are inequivalent, and even a small local environment can separate them. This is the **unique unordered isomorphism pair** at the first possible order of nine vertices among connected graphs of maximum degree three if M₀,M₁,M₂ agree everywhere yet H differs. In particular, at most nine vertices with this degree bound require just the extra M₃(3) after M₀…M₂ to recover equality of H. Neither the nine-site witness nor this census is restricted to bipartite graphs. The numerical labels 37847 and 37877 are drawn from [QM9](https://doi.org/10.1038/sdata.2014.22). The verification uses just the two unlabelled graph structures.

**Kernel boundary.** `Cages.distribution`, `Census.minimum_and_unique`, `Census.attained` and `Census.one_extra`. The graph builder proposes a catalogue. Lean checks coverage and the exception. Starting from a single vertex, a connected induced partial graph can grow by adding one adjacent vertex at a time. Each extension must correspond to a checked option. For each rejected equality one separating key suffices. A colliding key must be resolved by full comparison. The theorem does not use the external census count as an axiom, nor certify that every listed representative is mutually nonisomorphic. Start with `Cages.lean`, `Induce.lean`, `Catalog.lean`, `Forest.lean` and `Small.lean`.

## 2 · What the graph certificates prove

`Networks.lean` specifies a list of all vertices, duplicate-free symmetric loopless neighbor lists, distances and route counts. Along an edge distance can grow by at most one. A row starts at one unit at its source. At each other vertex the certified number is the sum over neighbors one step nearer to the source. The theorem `Net.certified` proves that no shorter walk exists, that the first-arrival count is positive, and that it equals the number of walks of that first possible length. A shortest walk cannot repeat a vertex. The lower-level `Bare.valid` construction also produces a valid certificate from connected bare data.

`Net.cell_is_count` and the ordered/unordered conversion check the pair-count convention. `Lex.optimal_routes` and `Lex.binary_routes` check the dynamic program that minimizes an additive penalty among shortest paths. `Saturate.all` proves that capping every intermediate sum gives exactly the capped final count. For the question q≥2, the three states 0, 1 and 2-or-more suffice. No benchmark result is needed for that algorithmic claim.

## 3 · A realization theorem

Fix a positive maximum multiplicity M. Take equal-length lists L and R of positive integers at most M, allowing repeats. There exist connected bipartite subcubic G and H of equal order at most

    1 + (length L + length R)(6M + 12)

such that their histogram difference is zero at **every** distance except D = M+5. At D its component for q is exactly count(q,L) − count(q,R). Consequently every finitely supported signed integer vector on positive q of total mass zero can be realized at a single shell. Common backgrounds, the precise order and the distance are construction-dependent. We are not prescribing two arbitrary nonnegative tables separately or fixing an arbitrarily small D.

**Proof idea.** At a bridge the route counts multiply and the distances add. Use the rooted response Σ q^e x^d, including the root itself. Attaching two pieces by one bridge adds twice x times the product of their responses to the ordered total. A two-rail ladder has two attachable sites that are indistinguishable from its gate. A marker sees those sites at equal length but with one versus q shortest routes. Swap two tails differing in one terminal position. All terms cancel except the marker's interaction with that position. Padding to a common M makes the signed change on unordered pairs exactly x^(M+5)(q^e−1). The response at the gate stays fixed for all e and x. This last requirement is essential. It makes independent signed additions possible without shifting any cross-term.

Join these gadgets through spare degree-two ports, reverse a pair to negate its contribution, and use the equal list lengths to cancel the units at 1. Extract coefficients in x and then in q. The proof tracks adjacency, parity, order, degree and the unchanged outward response through the joins. See `Bridge.lean`, `Scores.lean`, `Ports.lean`, `Transfer.lean` (`Ladder.unit` and `unit_rows`) and `Realize.lean` (`Synthesis.realization`). A drawn planar layout is outside the formal statement.

### Three consequences

1. **Which finite vectors occur?** For a requested change u₀,…,uₖ let U be the linear functional U(xʲ) = uⱼ. Exactly the following conditions are required under equal M₀. We need u₀ = 0 and j! dividing U(x(x−1)…(x−j+1)) for every j≤k, with the empty product 1. Necessity follows by integer-valued binomials. The signed stencils at consecutive positive integers give a triangular basis for the converse. Lean realizes it at distance k+6 with changed q confined to 1,…,k+1. See `Lattice.classification`. For example a first change in M₂ of one unit is impossible.
2. **First disagreement.** Suppose the lower moments agree and Mₖ differs. The difference is a nonzero multiple of k! and at least k+1 distinct q cells change. The support bound follows by evaluating a polynomial isolating any one changed position. At arbitrary t≥1 the coefficients of z^t(z−1)^k on t,…,t+k attain both minima together. Each shell except one is unchanged. See `FiniteDiff.divisor`, `support_minimum`, `sharp_hierarchy` and `Packed.compressed_sharp`.
3. **One-sided recovery.** Suppose we know that any losses, meaning G has fewer pairs than H, belong to a finite set S of positive multiplicities. Gains are unrestricted. The least largest power sufficient, using all powers starting at zero, is the degree given by `Recovery.order`. Sweep downwards. At the largest marked value greater than one use that value and its predecessor as a pair, then skip both. Skip unmarked values singly. If 1 is left marked charge one degree. Equivalently the charge is |S| plus the number of odd runs of consecutive marked positions that do not begin at 1. For S={1,2,3,6,8,9}, the charge is 7. The Lean result uses the recursive rule. The run count is its elementary interpretation. Each adjacent pair supplies a polynomial nonnegative on the integers. At the boundary use x−1. A zero integral against the change confines its support to the roots, after which interpolation finishes. An alternating signed example on chosen integers shows necessity and the realization theorem turns that example into graphs. See `Recovery.threshold` and `threshold_witness`.

## 4 · The cost of a first difference

Let k≥1. Suppose the first unequal moment at distance d is k!a with integer a≠0. Let n denote the common number of vertices. The following upper bounds use connected bipartite subcubic graphs of equal order, equal lower moments at every distance and no histogram changes away from one shell. The lower bounds apply to general equal-order graph pairs, with hypotheses only on the one shell.

### A small gap is expensive

Express F_d(z) = (z−1)^k Q(z) with integer coefficients. This follows by repeatedly dividing at z=1 using the earlier vanishing moments. The first surviving falling-factorial moment gives Q(1) = a. For odd a, Q(−1) is odd too. Thus

    2^k ≤ |F_d(−1)| ≤ n(n−1).

The upper inequality counts the unordered vertex pairs in both graphs. This is an exact lower bound without assumptions on the support of either histogram. The parity restriction matters.

**The upper construction.** A binary route counter with equal path lengths realizes many possible multiplicities economically. A symmetric graph with two copies of a rooted device separates an internal change from the response visible at its remaining port. Substituting two branches gives contributions proportional to products of their sizes. Parallel routing and a balanced tree let several transfers share the same amplification. Splitting the integer coefficients into binary planes gives an order bound proportional to the square root of their total mass plus a cost polynomial in the address lengths and number of cells. Applying this to the binomial stencil gives the following explicit theorem.

For k≥79, t≥1 and t+k<2^(k+2), there are two graphs of order at most 10·2^⌈k/2⌉ attaining a=1 with exactly the k+1 changed multiplicities t,…,t+k. In particular for t=1 the minimum order at unit normalized discrepancy grows as Θ(2^(k/2)). The number 79 is a sufficient cutoff for this estimate. The uncompressed construction works at every positive k. See `Parity.necessary`, `Lens.amplify`, `Packed.efficient`, `Packed.square_root_law` and the arithmetic in `Rate.lean`.

### Prime powers and the converse for polynomial-size graphs

For any prime p and r≥0 with p^(r+1) not dividing a, the stronger family of necessary conditions is

    p^floor(k / ((p−1)p^r)) ≤ n(n−1).

Here is the mechanism. Aggregate the coefficients of Q by residue modulo p^(r+1). If this periodic integer list were constant its sum a would be divisible by p^(r+1). Choose the smallest p-power period p^(s+1), s≤r. Multiplication by z−1 is a cyclic first difference up to orientation. A nonzero offset contrast by p^s cannot disappear under repeated differencing. If a periodic difference is constant its sum forces that constant to be zero, which lets us argue backwards. The binomial congruence at a prime and the vanishing of the full-period difference give a factor p for each block of (p−1)p^s operations on that offset contrast. Its absolute size is bounded by the combined number of pairs. This proves the displayed weaker exponent with r. The exact statements are `Cyclic.detect`, `Cyclic.lift` and `Cyclic.rigidity`.

An application is `Cyclic.exponential`. For fixed positive integer b, n≤k^b and k≥24b(64+4b)² imply

    2^k ≤ |a|^(28b).

One way to aggregate the constraints is to take m maximal with 24b m²≤k. The preceding estimate at r=0 forces every prime in (2m,4m²] to divide a. Every positive integer up to 4m² then divides ((2m)!)³|a|. Repeated differences of i↦A/i show that a common multiple A of 1,…,2x has A≥2^x. A direct factorial bound leaves at least 2^(m²) in |a|. The final constants come from the maximality of m. See `Span.lean`, `Cover.lean` and `Trade.lean`. The large cutoff limits numerical use of this last corollary. The individual prime inequalities can be used at small sizes.

### The improved polynomial construction

For positive k let w be the binary length of k and v a natural number satisfying w ≤ v². [TrimSharp.lean](proofs/TrimSharp.lean) proves `Geodesics.Trim.polynomial` with

    n ≤ 2^57 w^6 v k²,       D ≤ 2^13 w² v.

With v = ceil(√w) the order is O(k² log(2k)^(13/2)) and the distance O(log(2k)^(5/2)). The constants in this uniform estimate are large. The earlier result below can give a better explicit bound at particular k.

**Where the saving comes from.** Start with a nonzero integer polynomial P with small coefficients and a high-order zero m at 1. Set r = floor(m/k), l = rk and t = m − l. The quotient P/(1−z)^t has exact order l, but might have very large coefficients. Adding a polynomial multiple of P leaves the first surviving derivative unchanged if t>0. Smooth the quotient, then round the multiplier of P one coefficient at a time by minimizing the next squared norm. If t=0 use P unchanged. Translating the surviving coefficient positions and raising the indices to the r-th power gives first separation at exactly k. Compression of the resulting signed histogram pays for the square root of the total absolute mass as well as the cost of each distinct index.

[TrimSmooth.lean](proofs/TrimSmooth.lean), [TrimRound.lean](proofs/TrimRound.lean) and [TrimWitness.lean](proofs/TrimWitness.lean) implement the integral version. The separate [rational test](evidence/smoothing.py) takes a binomial smoothing filter and compares the two adjacent rounding choices in exact arithmetic.

### Earlier polynomial construction

Let w = floor(log₂ k)+1 and take any positive integer v with v²≥w. The earlier bound comes from `Peak.polynomial` in `ChGraph.lean`. It holds for every k≥1.

    n ≤ 98113 w² v k⁵,       D ≤ 662 w v k.

Choosing v = ceil(√w) gives order O(k⁵ (log k)^(5/2)) and changed distance O(k (log k)^(3/2)) as k grows. No claim of an optimal exponent is made. This strengthens the earlier checked `Slim.polynomial` upper bounds of 130369 w³ k⁷ and 878 w² k³. The question of the minimum graph order for an **unspecified** first gap remains open here.

**Step 1. Get equality longer than needed.** Set h=k² and N=8·bitlength(h)·h²≤16wk⁴. Encode the first h power sums of each subset of {1,…,N} in a bounded integer. More subsets exist than codes, so two different subsets agree on all powers below h. The issue is overshoot. Their actual first difference j might be much higher than h.

**Step 2. Bound the overshoot with an integer polynomial.** Take m=6vk². Then m²≥2N. If the two subsets still agreed through power 4m, cancel the largest common terms until the largest remaining integer a occurs on only one side. Use y=N−a+x and set

    P₀ = y,          U₀ = 1
    Pᵢ₊₁ = yPᵢ + (y²−N²)Uᵢ,          Uᵢ₊₁ = Pᵢ + yUᵢ.

This homogenizes the two Chebyshev recurrences. The degree of U_m is at most m and P_m²+(N²−y²)U_m²=N^(2m+2). At x=a the test U_m^4 equals (m+1)^4 N^(4m), which exceeds 2B for B=N² N^(4m). At x<a, with t=a−x, we have N²−y²≥Nt, giving t²U_m^4≤B. These smaller contributions sum to at most 2B on a set of distinct integers. For t≥2 telescope 1/(t(t−1)) and allow B for t=1. Nonnegativity on the first side and strict domination of the opposite side contradict equal sums through power 4m. Therefore h≤j≤4m. In Lean, `ChSpace` proves the degree calculus, `ChRotate` the identity, `ChBounds` and `ChTail` the inequalities, and `ChDetect` the contradiction. No floating point, square roots or trigonometric functions enter those proofs. The scalar square-root estimate itself has well-established antecedents.

**Step 3. Move the first difference to exactly k.** Let c=ceil(j/k). Then c≥k, c≤24vk and j=c(k−1)+s with 1≤s≤c. The last point follows from j≥k² and the choice of ceiling. If the sums of x^(ck) differ, map each integer x to x^c. Otherwise s<c and use x^c+x^s. All powers below k cancel. At power k the leading term cancels by assumption, the next term is k times the nonzero j-th difference, and every remaining power is below j. This avoids assuming that the original pigeonhole collision had exactly the desired order. See `Tarry.lower_exact` and `Peak.exact_order`.

**Step 4. Pay for binary length.** The resulting integers can be large, yet each fits in at most 218 w v k bits. A diamond doubles an accumulating count and a parallel unit line permits injection of a bit. Feeding the two lists through this construction costs linear space in bit length per entry. `Abacus.represent`, `Slim.zip` and `Peak.resources` combine this with the list-size bound N. No external Tarry theorem is needed as an axiom. The proof is existential and its exhaustive subset step is expensive.

For the independent hexagonal constructions, distance spectrum, proofs and limitations, see [Hexagons and recovery](HEXAGONS.md).

## 5 · A four-bond threshold on fused hexagons

Join two sites in A_r if d≤r and q≥2 in the original graph. Only the original graph defines the paths. A_r is an auxiliary graph and its edges have no interpretation as chemical bonds.

Assume at least one edge. Require the following.

- A *chart* assigns three integer coordinates and an alternating sign to each vertex. A step along each edge adds the current sign times a coordinate unit vector, and switches the sign. Distinct neighbors of one site occupy distinct coordinates. Distant sites may overlap, and no isometric embedding is required.
- Every original edge has both endpoints among the vertices of some injective edge-preserving copy of two hexagons sharing an edge. Extra edges are allowed. This is the precise `LocalRoutes.Covered` condition. Requiring the edge itself to be in the copy is sufficient.

**Claim.** A_r is connected exactly for r≥4. Further, if d₄ denotes the distance in A₄, then d/4 ≤ d₄ ≤ 5d. In a single double hexagon the central edge has endpoints five steps apart in A₄. An A₄ link of original length four also realizes the lower factor. The upper sharpness example is explicit in Lean. The lower equality follows immediately from the checked D and W tables.

**Proof.** Two-step paths between sites at distance two are unique. At distance three at most two shortest paths are possible. This follows from the signed coordinate differences eᵢ−eⱼ and eᵢ−eⱼ+eₖ and the local injectivity condition. If two length-three paths exist, the positive directions exchange and the three axes are distinct. The parity of the sum of any two coordinates therefore survives each A₃ step. Some such parity differs across any original edge. This excludes connectivity at radii through three.

Take a double hexagon with outside cycle 0,…,9 and internal bond 3–8. Its opposite corners have two shortest routes of length three. In the configurations used by the proof, extending both paths one more step out of that hexagon gives two shortest routes of length four. A shorter connection would be of length two by parity. This would force a third three-step predecessor for the opposite corner. The following cycle in A₄ survives all permitted extra edges in the ambient graph.

    0 — 3 — 6 — 2 — 9 — 5 — 8 — 1 — 7 — 4 — 0

Every original edge can thus be replaced with at most five A₄ edges. Conversely each A₄ edge costs at most four original edges. Positive results only require the weaker condition `Thin` of alternation, uniqueness at distance two and at most two paths at distance three, with the same coverage condition. For the central edge of the isolated double hexagon the two opposite five-step routes exhaust the shortest options.

**Identifiability.** Consider the signed response bᵢ−bⱼ on A_r and aᵢ−aⱼ on the remaining pairs. With complete data both fields are identifiable up to one additive constant each exactly when r≥4. Original bonds suffice to identify a. The cycle argument identifies b. When r<4 a nonconstant parity field is invisible on A_r. The positive Lean result applies over a commutative ring. The biconditional is formulated over integers. For r≥4, even observing just the original edges and A₄ suffices. Missing observations in experimental tables require an explicit rank calculation. Identifiability says nothing about how well the assumed two-field law fits nature.

See `Honey.thin`, `LocalRoutes.ten`, `LocalRoutes.four`, `Honey.threshold`, `Honey.identifiability`, `LocalRoutes.stretch`, `converse` and `sharp_stretch`. Connectivity is expressed using constancy of all integer functions equal along each link. For finite graphs this is equivalent to connectivity, since a component indicator detects disconnection.

## 6 · Models that respect symmetry, and a way to falsify them

**Perfect matchings.** Write K(G) for the vertex-deletion recurrence counting perfect matchings. For distinct sites in an even-order graph, the sum over simple paths P between the sites of K(G−V(P))² equals K(G) K(G−{i,j}). This is a classical matching identity. The formal recurrence is pivot-independent. Keeping only shortest paths gives a list of q terms including zeros, plus a nonnegative longer-path remainder. In the naphthalene numbering above the pairs (1,4) and (2,7) have endpoint degrees (2,2), d=3, q=1 and the same endpoint-deletion count 1. Yet the two shortest-route lists are [1] and [0]. `Kekule.pivot`, `path_identity`, `split_mass` and `Naph.distinction` prove this distinction. They supply no empirical performance guarantee.

**Spectral weights.** For binary symmetric adjacency A of a nonsingular bipartite graph, take the eigenspace of the smallest positive eigenvalue. Put pᵢ equal to the diagonal of its orthogonal projector divided by its rank. A complete orthonormal basis gives the mean squared component at site i. Opposite eigenvalues have the same diagonal weights. A descriptor can sum pᵢpⱼ within each distance, multiplicity and endpoint class. Total pair mass is (1−Σpᵢ²)/2. The theorems concern exact symmetric projections fixing the entire eigenspace, paired spectra, change of labels and the specified frame hypotheses. They prove conditional first-order response identities assuming the linearized equation, without assuming a numerical eigensolver is correct or proving differentiability. See `Sites`, `Projector`, `Orbitals`, `Response` and `Swap`.

**Swapping two sites.** If S is the diagonal sign matrix for a bipartition, SAS=−A. Then −S(A+D)S=A−D for any diagonal D. The central gap is unchanged under negation of all diagonal shifts, which includes swapping equal and opposite site perturbations. A simple symmetric model therefore misses the observed directional effect. The formal switching results describe transformed eigenpairs and their difference. Sorting the full real spectrum gives the central-gap interpretation. This restricted model identity is not a symmetry of actual boron and nitrogen.

**Exact lower bound for additive site predictions.** Let zᵢⱼ be a signed half-difference between swapped assignments. An additive model predicts sᵢ−sⱼ on oriented edges. Give every observed edge a weight f in [−1,1] with zero net flow at each vertex. Then

    Σ |zᵢⱼ−sᵢ+sⱼ| ≥ Σ fᵢⱼ(zᵢⱼ−sᵢ+sⱼ) = Σ fᵢⱼ zᵢⱼ.

An explicit choice of site scores attaining the right side proves optimality even over real scores. A closed path telescopes, so the Lean certificates encode the dual flow as oriented closed walks and unused observations. Each molecular parent gets independent scores shared on its site orbits. The hypothesis drops the dependence on the partner beyond subtracting that partner's own score. It does not constrain a nonlinear predictor using both sites. `Sites.optimum` checks the generic bound and attained cost. `Sites.robust` allows half a rounding unit per supplied prediction. `Hodge.pythagoras` and `Hodge.complete` concern the separate least-squares decomposition. On incomplete graphs the triangle statistic alone does not characterize all cycles.

**Rounding.** With both sets of predictions rounded to the nearest integer tick and exact target ticks, the difference of sums of absolute errors changes by at most one tick per observation. The generic `Sites.compare_losses` transfers a strict advantage beyond that margin to all compatible unrounded predictions. A source-table join, a real-valued model fit and a bootstrap each require their own validation.

## 7 · Scope for further work

- Close the polynomial graph-order gap. The support lower bound k+1 only forces a square-root scale for n from pair counting. A route multiplicity also constrains the feasible distance and the graph size. The sharp requirement for a freely chosen first discrepancy is unresolved by these proofs.
- [The hexagon results](HEXAGONS.md) characterize finite moment vectors at sufficiently large isolated distances and give all integer histogram differences at a single observed distance of at least eight if other distances may vary. Which full histograms can change at just one distance in an induced benzenoid? This is a stronger requirement.
- Establish stability or optimal observation design for the two fields under missing, noisy comparisons. Presence of a spanning subgraph controls uniqueness. Conditioning and prediction are harder questions.

## 8 · Related work

[Hermansson, Johansson and Watanabe (2015), p. 3](https://arxiv.org/pdf/1510.06492#page=3) use the joint shortest-path statistic in a graph kernel. For the integer identities, compare [Wooley, §13, Theorem 13.1](https://www.math.purdue.edu/~twooley/publ/2017nec.pdf#page=53), [Borwein, Erdélyi and Kós, Theorem 2.1](https://people.tamu.edu/~terdelyi/papers-online/zeros12_rev.pdf#page=2) and [Buhler, Golan, Pratt and Wagon, §4](https://arxiv.org/pdf/1912.03491#page=7). Bounds on the number of equal-power-sum terms alone leave open the cost of realizing the integers as shortest-path counts with control over all other vertex pairs. These references give context. No assertion of historical priority is made.
