# Paper-to-Lean inventory

Source: Nicholas Popescu, *Euclidean Embeddings of Acyclic Hypergraph Line
Metrics*, [arXiv:2610.25658v1](https://arxiv.org/abs/2610.25658v1) (16 pages).

Declaration names below omit the existing `Thesis.` namespace. **Checked** means
the proof or definition is accepted by Lean. All declarations in the numbered
results table are implemented. The numbered-results and classical-dependency
tables describe the final state; later step records preserve the history of
earlier conditional milestones.

## Foundations and conventions

| Item | Decision and implementation consequence |
|---|---|
| Threshold | Use `s : ℕ`. Definitions may accept zero, but paper theorems requiring a positive threshold must assume `0 < s`. |
| Finite hypergraph | `FiniteHypergraph V` stores a `Finset (Finset V)` of distinct hyperedges. The ambient type need not be finite. Enumerate over the finite support `H.edges.biUnion id`; `supportHypergraph`, `supportLineGraphIso`, and `supportHypergraph_alphaAcyclic` remove unused vertices without changing line graphs or alpha-acyclicity. |
| Empty hyperedges | Permitted and distinct from an empty edge family. `smallEdge_isIsolated` proves hyperedges of size less than `s` are isolated native vertices. |
| Empty edge family | Included in `IsAlphaAcyclic` explicitly. Ordinary `IsJoinTree` remains nonempty. `isAlphaAcyclic_iff_exists_joinTree` recovers the old formulation for nonempty families; the empty-graph characterization is proved by empty-family witnesses. |
| Unused ground vertices | Permitted. Pairwise reachability makes the running-intersection condition vacuous for empty membership sets. Graph realization includes unused blocks indexed by graph nonedges. |
| Singleton components | Included. Native distance is zero on the singleton. `euclideanDistortion_subsingleton` proves distortion one for empty and singleton sources. |
| Native metric | Implemented by `NativeMetric` as a graph-indexed wrapper on a connected component's vertex subtype. Mathlib's natural-valued `SimpleGraph.dist` is zero on unreachable pairs, so it cannot directly serve as a metric on an arbitrary disconnected graph. |
| Rank | Implemented as `FiniteHypergraph.rank`: the finite supremum of hyperedge cardinalities, with empty-family rank zero. |
| Maximum degree | Use a compatible finite-supremum API, with empty value zero. Tree inputs are nonempty by `IsTree`. |
| Euclidean target | Implemented as `HilbertTarget := lp (fun _ : ℕ => ℝ) 2`, the real Hilbert space `ℓ²(ℕ)`. |
| Distortion infimum | `euclideanDistortion` is the infimum of `HasEuclideanDistortion` values. Finite-space feasibility and boundedness are proved. Transfer lemmas use explicit positive-scale bounds and never assume attainment. |
| Worst-case supremum | `worstCaseDistortion` takes the supremum of the finite distortion-value range of connected realizable graphs on `Fin n`. Canonical native-component equality and coverage of arbitrary ambient universes are proved. Nonempty for positive sizes and thresholds; `D_s(0)=0` and `D_s(1)=1` for positive s. |
| Asymptotic constants | `worstCaseDistortion_uniform_bounds` chooses positive lower/upper constants and an explicit threshold `N ≥ 3` before all `s > 0` and `n ≥ N`, without classical-input hypotheses. The upper estimate has universal constant 256 and threshold 256. Mathlib Theta packaging follows from these numerical bounds. |

These conventions are implemented by the checked declarations referenced below.

## Numbered definitions

| Paper | Existing declaration | Status |
|---|---|---|
| Definition 2.1: s-line graph | `sLineGraph` in `HypergraphFoundations` | **Checked.** Distinct hyperedges are adjacent iff overlap cardinality is at least `s`. |
| Definition 2.4: join tree | `edgesContaining`, `IsJoinTree`, `IsAlphaAcyclic` in `JoinTrees` | **Checked.** Path-form equivalence proved as `isJoinTree_iff_paths`. |

The unnumbered Euclidean distortion definition is implemented in
`EuclideanDistortion.lean`; `worstCaseDistortion` is implemented in
`WorstCaseDistortion.lean`, with checked finite-model/component correspondence.
Stretch and the trace-diameter parameter are implemented
in `TreeStretch.lean`, using zero-valued empty finite maxima. The trace is
implemented as `trace`, with the checked membership lemma `mem_trace`.

## Numbered results

| Paper result | Lean declaration | Essential hypotheses | Status and dependencies |
|---|---|---|---|
| Theorem 1.1 | `acyclicLineGraph_characterization` (alias of Theorem 5.1) | Finite graph; `0 < s`; empty graphs included | **Checked without classical-input hypotheses.** Uses the proved C1 characterization and threshold transformations. |
| Theorem 1.2 | `acyclicLineDistortion_isTheta`, `acyclicLineDistortion_main` | Fixed `0 < s`; `n → ∞` | **Unconditional.** Checked alias of Theorem 7.2; the full introductory assertion bundles its Theta statement with Corollary 7.3 witnesses. C1–C4 are supplied internally. |
| Proposition 2.2: graph assertion | `graphRealizationIso` in `GraphRealization` | `[Fintype U] [DecidableEq U]`, finite simple graph `G`, `0 < s` | **Checked.** Uses private-vertex injectivity and `realization_inter_eq`, `realization_inter_card`, `realization_overlap_iff`. |
| Proposition 2.2: metric consequence | `graphRealization_nativeIso` | Same assumptions plus `G.Connected` | **Checked.** Isometric equivalence with an explicit native component; the connectedness proof is carried by the wrapper. |
| Corollary 2.3 | `exists_nativeMetric_isometry`, `nativeMetric_is_graphMetric` | `0 < s`; finite connected graph metrics | **Checked.** Both directions supplied as isometric equivalences of connected graph metrics. |
| Lemma 2.5(i) | `trace_isJoinSubtree` | `IsJoinTree H J`; nonempty trace of an s-set | **Checked.** `trace_path_convex` proves path-convexity for every finite set, and nonempty traces induce trees. |
| Lemma 2.5(ii) | `trace_is_clique` in `HypergraphFoundations` | `S.card = s`; no acyclicity assumption needed | **Checked.** Holds with weaker hypotheses than the paper's statement. |
| Lemma 2.5(iii) | `trace_unique_component` | `S.card = s`; nonempty trace | **Checked.** Unique component proved from the clique property; no acyclicity hypothesis needed. |
| Lemma 3.1 | `nativeComponent_isJoinSubtree`, `nativeComponent_path_convex` | Join tree; `0 < s`; native component `C` | **Checked.** Expand native walks through connected traces into common-edge walks; deduce the induced subtree and path containment. Component restriction and join-distance preservation are also checked. |
| Lemma 3.2 | `joinComponent_le_nativeComponent` | Same setup; join-tree edge with endpoints in `C` | **Checked.** Common-edge reachability and unique tree paths force a join edge inside a component to be native. |
| Proposition 3.3 | `joinComponent_isSpanningTree` | Nontrivial native component; join tree | **Checked.** Tree and graph inclusion on the common vertex set C; also holds for singleton components. |
| Theorem 3.4 | `joinStretch_eq_traceDiameter`, `native_join_dist_bounds`, `nativeMetric_join_bounds` | `0 < s`; nontrivial component; valid join tree | **Checked.** Exact identity and natural/real metric bounds. Empty maxima are zero; the identity extends to singleton components. Nonemptiness and `D ≥ 1` are proved for nontrivial components. |
| Proposition 4.1(i)–(ii) | `exists_forcedJoinPath`, `forcedJoin_isJoinTree`, `forcedJoin_unique`, `forcedLineGraphIso` | `0 < s`; `n ≥ 3` | **Checked.** Exact common-core/connector construction, distinct edges, complete native graph on n vertices, and unique join path. |
| Proposition 4.1(iii) | `forced_traceDiameterMax`, `forcedJoin_end_dist` | Same construction and join tree | **Checked.** Full core trace and exact trace-diameter maximum `n - 1` in every native component. |
| Proposition 4.1(iv) | `forced_native_distortion` | Same construction; native metric | **Checked.** Scaled-coordinate Hilbert isometry and distortion one; bundled in `exists_forcedJoinPath`. |
| Theorem 5.1 | `sLineGraph_characterization_proved` | Finite graph; `0 < s`; empty graphs included | **Checked without classical-input hypotheses.** `ordinaryLineCharacterization` proves C1 for the independent maximum-neighborhood definition; both threshold transformations are checked. |
| Theorem 6.1 | `nativeComponent_exists_treeSpanner`, `nativeComponent_exists_treeMetric` | Alpha-acyclic `H`; `0 < s`; native component `C` | C2 is supplied internally; no classical-input hypotheses. Tree subgraph and natural/real all-pairs bounds include singleton components. The full build and strict axiom audit pass. |
| Proposition 6.2 | `duallyChordal_distortion_upper`, `duallyChordal_distortion_uniform_upper`, `duallyChordal_distortion_isBigO` | Connected finite dually chordal graph; `n ≥ 256` for the numerical bound | **Unconditional.** Checked bound `256*sqrt(log(log n))`, universal constant/threshold, and family big-O statement. |
| Theorem 6.3 | `nativeComponent_distortion_upper`, `nativeComponent_distortion_uniform_upper`, `nativeComponent_distortion_isBigO` | Alpha-acyclic `H`; `0 < s`; native component of size `n ≥ 256` for the numerical bound | **Unconditional.** Checked numerical and asymptotic upper bounds; constant 256 and threshold 256 precede all hypergraphs and positive thresholds. |
| Theorem 7.1: graph assertion | `treeRealizationIso` in `TreeRealization` | Finite graph `Q`; `0 < s` | **Checked.** The isomorphism itself does not require `Q.IsTree`. |
| Theorem 7.1: alpha-acyclicity | `treeRealization_alphaAcyclic` in `TreeRealization` | `Q.IsTree`; `0 < s` | **Checked.** Tree transport and running intersection proved; no audit exception remains. |
| Theorem 7.1: cardinality/rank | `realizationEdge_card`, `treeRealization_rank_le`, bundled `exists_treeRealization` | Finite tree; `0 < s` | **Checked.** Reuses Mathlib's incident-edge/neighbor equivalence to count the disjoint blocks. |
| Theorem 7.2 | `worstCaseDistortion_uniform_bounds`, `worstCaseDistortion_isTheta` | Fixed `0 < s`; sufficiently large `n` | **Unconditional.** Checked finite-model supremum, numerical two-sided bound uniform over s, and genuine Mathlib Theta statement. Both estimates use the proved inputs internally. |
| Corollary 7.3 | `exists_boundedRank_distortion_lower`, `exists_boundedRank_nativeFamily_lower` | All `s > 0` and `n ≥ N ≥ 3`; one universal positive constant and threshold | **Unconditional.** Checked exact-n numerical witnesses and a Mathlib asymptotic lower-bound family of rank at most `3*s+1`, indexed by sizes k+N. |

## Classical dependencies

All five classical inputs now have checked proofs or locally rebuilt verified
imports and are supplied internally. Alternative-input reduction helpers retain
explicit hypotheses; the primary paper entry points are unconditional.

| ID | Input and source in the PDF | Used by | Current status |
|---|---|---|---|
| C1 | Ordinary-line characterization of dually chordal graphs, [5], Theorem 9(ii) | Theorem 5.1 | **Proved** as `ordinaryLineCharacterization`. Uses neighborhood-compatible trees and maximal-clique incidence, with private vertices distinguishing hyperedges. Covers disconnected and empty graphs and arbitrary ground/graph universes. |
| C2 | Multiplicative 4-spanning trees for dually chordal graphs, [4] | Theorem 6.1 and Proposition 6.2 | **Proved** as `IsDuallyChordal.exists_fourSpanningTree` and supplied through `duallyChordalSpannerInput`. A common predecessor for each distance-layer cluster yields a tree subgraph; edge bounds extend to all pairs. The full build and strict axiom audit pass. |
| C3 | Universal Hilbert embedding upper bound for n-point trees, [11] | Proposition 6.2 | **Proved** as `treeHilbertBound` and `treeHilbertEmbeddingInput` in `TreeHilbertUpperBound`. The explicit bound is `64*sqrt(log(log n))` for every `n ≥ 256`, in all vertex universes. It is supplied internally to the upper bounds and main asymptotic results. The Hilbert-space specialization suffices. |
| C4 | Binary-tree distortion lower bound `Omega(sqrt(log h))`, [3,9] | Theorem 7.2 and Corollary 7.3 | **Proved and supplied internally** as `binaryTreeHilbertLowerBoundInput`, with constant `1/8` and depth threshold `4`. `binaryTree_distortion_depth_lower` bounds the least distortion directly using dyadic path energy and finite fork averaging. The primary depth/size, padding, exact-n, bounded-rank and main results have no C4 parameter; general alternative-input reductions remain separately available. |
| C5 | Bourgain upper bound and general graph lower bound, [2,8] | Section 2's unrestricted comparison | **Proved and supplied internally.** `generalGraphHilbertUpperInput` has constant 32 and threshold 2. The locally rebuilt explicit MGG spectral construction, simple-graph Poincare bridge and isometric padding supply `dyadicGraphHilbertLowerInput` with constant 1/4096 and exponent threshold 8. Primary graph/native Theta results have no C5 parameter. The external source revision, license, hashes and local changes are recorded under `External/AKS`. Not needed by the main acyclic theorem. |

## Contextual claims to track separately

- Section 2.2: native component metrics are checked in `NativeMetric.lean`.
  `vertexExample_distances` and `vertexExample_triangle_failure` prove the
  concrete vertex-distance minima 3,1,1 in one connected native 2-line graph.
- After Corollary 2.3: `unrestrictedNativeDistortion_isTheta` is checked
  without C5 parameters. Both classical bounds are supplied internally.
  The upper has constant 32 and threshold 2. The exact-size value-set correspondence and
  leaf-padding isometries are unconditional; the dyadic-to-exact-n transfer
  is proved, rather than included in the classical lower hypothesis.
- Remark 3.5 is checked as `trace_native_dist_eq_one`, together with the
  exact stretch identity. The post-Proposition 4.1 observation is bundled as
  `exists_forcedJoinPath_largeStretch`.
- Section 7.2: `binaryTree_padded_isometry` checks the binary tree remains an
  isometric subspace after pendant-path attachment; exact vertex counts and
  the maximal-depth size estimates are also checked.
- Section 8's open questions are not proof targets. Its proved summary should
  reuse the existing headline theorems.

## Reusable join-tree geometry (step 3)

- `tree_induce_reachable_iff`: induced reachability in a tree is equivalent
  to containment of the unique simple path.
- `isJoinTree_iff_paths`: the running-intersection path characterization.
- `trace_path_convex`, `trace_isJoinSubtree`, `trace_unique_component`:
  complete the trace geometry of Lemma 2.5 together with `trace_is_clique`.
- `IsJoinTree.transport`: relabel ground vertices and hyperedges while
  preserving membership and graph adjacency.
- `FiniteHypergraph.restrictEdges`, `FiniteHypergraph.restrictionEmbedding`,
  `IsJoinTree.restrictEdges`: retain a hyperedge subfamily; a connected retained
  join graph is sufficient for the join-tree condition. Arbitrary deletion is
  not asserted to preserve alpha-acyclicity.

## Metric infrastructure (step 4)

- `GraphMetric`, its metric and finiteness instances, `vertexEquiv`, and `card`:
  graph-indexed wrappers with real-valued graph distance and unchanged cardinality.
- `ComponentMetric`, `NativeMetric`: metrics on the induced graph of a connected
  component. No metric is assigned to the whole disconnected graph.
- `graphIso_dist_eq`, `graphIsoIsometry`: graph isomorphisms preserve graph
  distances and give isometric equivalences of connected graph metrics.
- `connected_mem_component`, `connectedComponentIso`: a connected graph is
  isomorphic to its sole induced component.
- `graphRealization_nativeIso`, `exists_nativeMetric_isometry`,
  `nativeMetric_is_graphMetric`: Proposition 2.2's metric consequence and both
  directions of Corollary 2.3.
- `treeRealization_nativeIso`: Theorem 7.1's metric consequence.
- `tree_induce_dist_eq`, `tree_induce_isometry`: connected induced subtrees
  preserve ambient tree distances, proved using uniqueness of tree paths.

## Native component geometry (step 5)

- `tree_adj_of_reachable_le`: a subgraph connecting endpoints of a tree edge
  must retain that edge, proved by uniqueness of simple paths.
- `native_adj_reachable_inf`, `native_reachable_inf`: expand native edges
  and walks into the graph of common join/native edges.
- `nativeComponent_join_connected`, `nativeComponent_isJoinSubtree`,
  `nativeComponent_path_convex`: Lemma 3.1 and its path-containment consequence.
- `join_adj_of_native_reachable`, `joinComponent_le_nativeComponent`:
  Lemma 3.2; the stronger form needs native reachability rather than an
  explicitly named component.
- `joinComponent_isSpanningTree`: Proposition 3.3, including singleton components.
- `nativeComponent_join_dist_eq`: component restriction preserves ambient
  join-tree distances.
- `componentEdges`, `componentEdges_subset`, `mem_componentEdges`,
  `componentHypergraph`, `componentEdgeEquiv`: retain and identify a component's
  hyperedge family.
- `componentLineGraphIso`: the restricted hypergraph's s-line graph is
  isomorphic to the original induced native component.
- `componentHypergraph_isJoinTree`, `componentHypergraph_alphaAcyclic`:
  component hypergraph restriction preserves alpha-acyclicity.

These proofs work for any natural threshold, including zero, and do not need
the paper's nontrivial-component assumption for the spanning-tree result.

## Exact stretch and trace diameter (step 6)

- `stretchPairs`, `edgeStretch`: finite edge maxima on a canonically enumerated
  finite vertex type. The API requires `Finite`, rather than a caller-chosen
  `Fintype`, to avoid dependence on enumeration dictionaries.
- `dist_le_edgeStretch`, `walk_dist_le_mul_length`, `spanning_dist_bounds`:
  edge-to-walk-to-all-pairs distance bounds for connected spanning subgraphs.
- `hypergraphSupport`, `traceDiameter`, `admissibleTraces`, `traceDiameterMax`:
  the paper's finite maxima; empty suprema are zero.
- `trace_nonempty_subset_support`, `mem_admissibleTraces_iff`: enumerating
  subsets of finite support captures exactly all qualifying traces, including
  when the ambient vertex type is infinite.
- `native_adj_trace_witness`: every native edge yields a qualifying s-trace
  containing its endpoints and lying in the same native component.
- `joinStretch_eq_traceDiameter`: Theorem 3.4's exact identity.
- `native_join_dist_bounds`, `nativeMetric_join_bounds`: its graph-distance
  and real-valued metric inequalities.
- `native_stretchPairs_nonempty`, `admissibleTraces_nonempty`,
  `admissible_trace_pairs_nonempty`: nonempty maximum-index families.
- `one_le_traceDiameterMax`: the paper's positivity assertion for nontrivial
  components. The identity and metric inequalities themselves also include
  singleton components with the stated empty-maximum convention.

## Threshold transformations (step 7)

- `edgeImage`, `edgeImageEquiv`, `edgeImageLineIso`, `edgeImage_isJoinTree`:
  injective edge-family images, adjacency transfer, and join-tree transfer
  through path-convex memberships.
- `subsetEdge`, `subsetEdge_injective`, `subsetEdge_overlap`, `subsetLift`,
  `subsetLift_lineIso`, `subsetLift_alphaAcyclic`: the subset/private-vertex
  construction and its ordinary-line graph identification. Small and isolated
  hyperedges remain distinct.
- `blockEdge`, `blockEdge_injective`, `blockEdge_inter`, `blockEdge_inter_card`,
  `blockLift`, `blockLift_lineIso`, `blockLift_alphaAcyclic`: block expansion,
  exact cardinality multiplication, ordinary-to-s-line identification, and
  preservation of alpha-acyclicity for positive thresholds.
- `ClosedAdjacent`, `IsMaximumNeighborOn`, `IsMaximumNeighborhoodOrdering`,
  `IsDuallyChordal`: independent graph definitions, following
  [Brandstädt–Dragan–Chepoi–Voloshin (1998), Section 2](https://www.cs.kent.edu/~dragan/DualChGr.pdf).
- `IsLineRealizable`: finite-ground alpha-acyclic representation at a threshold,
  with explicit ground finiteness and decidable-equality witnesses.
- `lineRealizable_threshold_iff`: unconditional threshold independence for
  positive thresholds.
- `OrdinaryLineCharacterization`, `sLineGraph_characterization`: original
  proposition and conditional reduction API. C1 is now proved by
  `ordinaryLineCharacterization`; the unconditional threshold theorem is
  `sLineGraph_characterization_proved`.
- `lineRealizable_of_isEmpty`: empty graphs are represented by empty
  alpha-acyclic edge families, for arbitrary ground/graph universes and thresholds.
- `IsLineRealizable.exists_joinTree`: a nonempty represented graph retains an
  actual join-tree witness, recovering the previous nonempty representation API.

## Euclidean distortion and forced join path (step 8)

- `DistortionBounds`, `HasEuclideanDistortion`, `euclideanDistortion`: positive-scale
  embeddings into `HilbertTarget` and their infimum, with feasible values at least one.
- `finite_injective_metric_bounds`, `feasibleDistortions_nonempty`,
  `feasibleDistortions_bddBelow`: finite-space feasibility and lower boundedness.
- `euclideanDistortion_one_le`, `euclideanDistortion_subsingleton`: lower bound
  and the explicit empty/singleton convention.
- `distortionBounds_rescaling_iff`, `euclideanDistortion_scaled_source`:
  target and source rescaling invariance.
- `euclideanDistortion_mono_isometry`, `euclideanDistortion_isometryEquiv`:
  isometric-subspace monotonicity and isometry invariance.
- `hasEuclideanDistortion_of_comparison`, `euclideanDistortion_of_comparison`:
  multiplicative metric comparison, with no assumption of an attained infimum.
- `hilbertBasis_dist`, `equilateralEmbedding_isometry`,
  `euclideanDistortion_equilateral`: finite unit equilateral metrics embed
  isometrically by coordinate vectors scaled by `1 / sqrt(2)`.
- `forcedEdge`, `forcedHypergraph`, `forcedEdge_injective`, `forcedEquiv`:
  the paper's exact n-edge construction, using s common vertices and n-1 connectors.
- `forced_connector_members`, `forced_join_adj_of_succ`, `forcedJoin_unique`:
  each connector forces its consecutive path edge in every join tree.
- `forcedCore_trace`, `forcedJoin_end_dist`, `forced_traceDiameterMax`,
  `forced_native_distortion`, `exists_forcedJoinPath`: all four parts of
  Proposition 4.1. These results have no C1–C5 hypotheses.

## Upper-bound reductions (step 9)

- `supportEdge`, `supportEdge_map`, `supportEdge_injective`,
  `supportEdge_inter_card`: restrict every edge to the finite union of all edges
  while preserving indices and overlap cardinalities.
- `supportHypergraph`, `supportLineGraphIso`, `supportHypergraph_alphaAcyclic`:
  remove unused ground vertices, even from an infinite ambient type.
- `sLineGraph_isLineRealizable`, `nativeComponent_isLineRealizable`: finite-ground
  representation witnesses, with no C1 assumption needed for these constructions.
- `OrdinaryLineCharacterizationInput`: the former nonempty C1 interface, now
  supplied by `ordinaryLineCharacterizationInput`. Its
  `all_graphs` theorem uses the proved empty case to extend it to all finite
  graphs; `sLineGraph_characterization_of_input` gives the full threshold result.
- `HasFourSpanningTree`, `DuallyChordalSpannerInput`: the original C2 interface,
  now supplied by `duallyChordalSpannerInput`. The tree has the same vertex set
  and is a subgraph of the original graph.
- `treeDistortionRate`, `TreeHilbertBound`, `TreeHilbertEmbeddingInput`: the
  genuine `sqrt(log(log n))` rate and quantitative C3 interface. Constants and
  a threshold `N ≥ 3` are chosen before all finite trees. Step 13.4.5 supplies
  the input through `treeHilbertEmbeddingInput`, using constant 64 and threshold 256.
- `nativeComponent_isDuallyChordal`: component restriction and the proved C1,
  without a classical-input hypothesis.
- `nativeComponent_exists_treeSpanner`, `nativeComponent_exists_treeMetric`:
  Theorem 6.1, without classical-input hypotheses or component-size restrictions.
- `graphMetric_distortion_le_of_spanner`: general multiplicative distortion
  comparison for a spanning tree, proved using infima without attainment.
- `duallyChordal_distortion_upper`, `nativeComponent_distortion_upper`:
  Proposition 6.2 and Theorem 6.3 as numerical bounds with constant 256 and
  threshold 256. General bounds with constant `4*c` remain available through
  the corresponding `_of_treeBound` helpers.
- The corresponding `*_uniform_upper` results quantify constants and thresholds
  before all graph/hypergraph choices, including the positive threshold `s`.
- `euclideanDistortion_isBigO_of_eventual_upper` and the two `*_isBigO` results
  package the bounds in Mathlib's asymptotic notation for families of eventual
  size n. Native families may even vary the threshold with n.

The Section 6 distortion bounds are unconditional after step 13.4.5. C1–C3
are supplied by checked constructions. The tree-embedding input is proved
by `treeHilbertEmbeddingInput`, with no new axiom or proof placeholder.

## Binary trees and exact-size lower witnesses (step 10)

- `parentTree`, `parentTree_connected`, `parentTree_isTree`: a finite graph
  whose nonroot vertices have decreasing parent indices is a tree. Connectedness
  follows by induction on the index; counting at most n-1 edges gives acyclicity.
- `heapTailParentIndex`, `heapTailTree`, `heapTailTree_degree_le`,
  `heapTailTree_maxDegree_le`: binary parents below m, followed by a consecutive
  pendant path. Every degree is at most three.
- `treeEmbedding_isometry`: a connected induced graph embedding into a tree
  preserves graph-metric distances.
- `binaryTreeSize`, `binaryTree`, `binaryTree_adj`, `binaryTree_isTree`,
  `binaryTree_card`, `binaryTree_maxDegree_le`: the complete binary heap,
  its two-child formula, tree property, exact size `2^(h+1)-1`, and degree bound.
- `binaryTreeLast_degree_le_one`, `heapTailTree_cross_adj`,
  `heapTailTree_tail_adj`: the attachment point is a leaf, the single crossing
  edge joins its last heap label to the first new vertex, and the tail is a path.
- `paddedDepth`, `paddedDepth_size_le`, `paddedDepth_next_size_gt`,
  `paddedDepth_ge_of_size_le`: the largest complete depth fitting into n.
- `paddedDepth_size_comparison`, `paddedDepth_pow_bound`: `N_h ≤ n ≤ 2*N_h`
  for n positive, and `n < 2^(h+2)`.
- `paddedTree`, `paddedTree_isTree`, `paddedTree_card`,
  `paddedTree_maxDegree_le`, `paddedTree_no_padding`: a tree on exactly `Fin n`
  with maximum degree at most three, including the zero-padding case.
- `heapPrefixEmbedding`, `binaryTree_paddedEmbedding`,
  `binaryTree_padded_isometry`, `binaryTree_distortion_le_padded`: the original
  complete binary tree is an isometric subspace, so its least distortion is
  bounded above by that of the padded tree.
- `treeDistortionRate_le_depth_rate`: for h,n at least two and `n < 2^(h+2)`,
  `sqrt(log(log n)) ≤ 2*sqrt(log h)`.
- `BinaryTreeHilbertLowerBoundInput`: C4 with an explicit positive constant b
  and depth threshold h₀ at least two. The checked witness
  `binaryTreeHilbertLowerBoundInput` supplies b=1/8 and h₀=4.
- `paddedTree_distortion_lower`, `paddedTree_distortion_uniform_lower`: the
  unconditional lower constant 1/16 applies for every `n ≥ 31`. General
  alternative-input reductions remain as `_of_depthBound` and `_of_input` helpers.
- `exists_paddedTree_realization`: unconditional exact-n alpha-acyclic
  realization of the padded tree metric with rank at most `3*s+1`.
- `exists_boundedRank_distortion_lower`: Corollary 7.3's witnesses, with one
  positive constant and size threshold preceding both n and s. No C1–C4
  hypothesis remains on the primary theorem.

## Worst-case supremum and main theorem (step 11)

- `relabelEdge`, `relabelHypergraph`, `relabelLineGraphIso`,
  `relabelHypergraph_alphaAcyclic`: ground relabeling along equivalences,
  including across universe levels.
- `IsLineRealizable.of_iso`, `.finGround`, `.lowerGround`: graph relabeling
  and canonical finite ground witnesses on `Fin m`.
- `exists_finLineMetricModel`, `exists_native_finLineMetricModel`,
  `exists_finNativeComponent`: connected n-point realizable metrics correspond
  to graphs on `Fin n` and to actual native components through isometries.
- `FinLineMetricModel`, `finLineModelDistortion`, `realizableDistortionValues`,
  `worstCaseDistortion`: the supremum ranges over finitely many connected
  realizable graph models, not over an unrestricted collection of ambient types.
- `nativeDistortion_mem_values`: every native component of size n, in any
  ambient universe, contributes one of these canonical values.
- `nativeDistortionValues`, `realizableDistortionValues_eq_native`,
  `worstCaseDistortion_eq_componentSup`: equality with componentwise witnesses
  on canonical finite ground sets. Together with the preceding universal
  membership theorem, this captures all paper witnesses.
- `realizableDistortionValues_finite`, `_bddAbove`, `_nonempty`: unconditional
  finiteness/boundedness and nonemptiness at positive thresholds and sizes.
- `nativeMetric_distortion_le_worstCase`, `worstCaseDistortion_nonneg`,
  `_one_le`, `_zero`, `_singleton`: comparison and explicit small-size conventions.
- `worstCaseDistortion_uniform_upper`, `_uniform_lower`: unconditional.
- `worstCaseDistortion_uniform_bounds`: positive constants c,C and threshold
  N precede all positive thresholds s and sizes n at least N.
- `worstCaseDistortion_isTheta`: Theorem 7.2 with Mathlib `Asymptotics.IsTheta`.
- `acyclicLineDistortion_isTheta`, `acyclicLineDistortion_main`: Theorem 1.2
  aliases the asymptotic theorem and bundles the bounded-rank clause.
- `isBigO_of_eventual_positive_lower`, `exists_boundedRank_nativeFamily_lower`:
  numerical lower bounds packaged in asymptotic notation, with an actual
  family of components having size k+N and rank at most `3*s+1`.

The supremum foundation and model correspondence use no C1–C4 hypotheses.
The main theorem and bounded-rank lower bound are unconditional after step
13.6, with `binaryTreeHilbertLowerBoundInput` supplied internally. The upper
bound has been unconditional since step 13.4.5.

## Paper and contextual-claim audit (step 12)

See [PAPER_AUDIT.md](PAPER_AUDIT.md) for the per-result audit, conventions,
classical proof obligations, and reproduction commands.

- `smallEdge_isIsolated` checks the isolation assertion after Definition 2.1.
- `acyclicLineGraph_characterization` aliases Theorem 5.1 for Theorem 1.1.
- The initial audit exposed an empty-graph mismatch. Step 13.1 resolved it:
  `empty_lineRealizable`, `ordinaryLineCharacterization_empty`, and
  `empty_sLineGraph_characterization` replace the former negative declarations.
- `trace_native_dist_eq_one`, `exists_forcedJoinPath_largeStretch` formalize
  Remark 3.5 and the discussion after Proposition 4.1.
- `vertexDistanceValues`, `vertexDistance`, `vertexDistance_eq_of_min` give
  Section 2.2's incident-edge minimum. Undefined pairs receive zero in the total
  definition; the counterexample evaluates only represented vertices in one
  connected native graph, so this default is not used.
- `vertexExampleHypergraph`, `vertexExample_nativeIso`,
  `vertexExample_native_connected`, `vertexExample_distances`,
  `vertexExample_triangle_failure` check a concrete native 2-line path and the
  vertex-distance values 3,1,1, violating the triangle inequality.
- `paperLip`, `paperInverseLip`, `paperEmbeddingDistortion` are the exact finite
  distinct-pair maxima and their product. `euclideanDistortion_eq_paperInfimum`
  proves agreement with our positive-scale definition on nontrivial finite
  sources; degenerate sources retain the documented convention one.
- `hasEuclideanDistortion_iff_normalized` proves the rescaling assertion of
  Section 2.3 without an infimum-attainment assumption.
- `leafPaddedGraph`, `leafPadding_dist_eq`, `leafPadding_isometry` preserve an
  arbitrary connected graph metric while adding exactly the needed new leaves.
- `generalGraphDistortionValues`, `generalGraphWorstCase` use a finite range
  of connected graph models on `Fin n`.
- `unrestrictedValues_eq_graphValues`, `unrestrictedNativeWorstCase_eq` give
  exact equality with unrestricted native component value sets at every
  positive threshold. `unrestrictedNative_mem_generalValues` also captures
  arbitrary ambient universes.
- `GeneralGraphHilbertUpperInput`, `DyadicGraphHilbertLowerInput` are the
  explicit C5 hypotheses. The lower hypothesis supplies only size `2^k`
  witnesses with depth-rate k. `generalGraphWorstCase_uniform_lower` proves
  the exact-n extension using `Nat.log`, a logarithmic estimate, and padding.
- `generalGraphWorstCase_isTheta`, `unrestrictedNativeDistortion_isTheta`
  package the contextual logarithmic comparison in Mathlib Theta notation,
  conditional precisely on the two C5 inputs.
- `scripts/PrintHeadlineAxioms.lean` prints the headline axiom dependencies;
  `scripts/CheckProject.lean` continues to audit every project declaration.

The step 12 clean-build audit and reductions did not prove C1–C5. C1 was
subsequently proved in step 13.2, C2 in step 13.3, and C3 in step 13.4.
C4 was proved in step 13.5. Only the contextual C5 content remains open.
Step 13 remains necessary for an unconditional full-paper formalization.

## Empty-family convention and compatibility (step 13.1)

- `IsAlphaAcyclic` now means an empty edge family or a join-tree witness.
  `IsJoinTree` itself retains the ordinary nonempty tree condition.
- `isAlphaAcyclic_empty`, `no_joinTree_of_edges_empty` distinguish these two
  statements; an empty edge family is acyclic but has no ordinary join tree.
- `IsAlphaAcyclic.exists_joinTree`, `isAlphaAcyclic_iff_exists_joinTree` recover
  exactly the previous definition on every nonempty family.
- `edgeImage_edges_empty` and the revised threshold, support and relabeling
  preservation proofs handle empty inputs explicitly. Component restriction
  extracts a join tree using the component's nonemptiness.
- `lineRealizable_of_isEmpty` uses a lifted empty finite ground type, covering
  arbitrary universe levels and all thresholds, including zero as a helper.
- `isDuallyChordal_of_isEmpty`, `ordinaryLineCharacterization_of_isEmpty`, and
  `ordinaryLineCharacterization_of_nonempty_case` discharge the degenerate case.
- `IsLineRealizable.exists_joinTree` preserves the old representation witnesses
  for nonempty graph vertex types.
- `OrdinaryLineCharacterizationInput.all_graphs` and
  `sLineGraph_characterization_of_input` extend the original nonempty C1
  hypothesis to the full finite-graph statement. They do not prove the nonempty
  graph-class equivalence, subsequently proved in step 13.2.
- The old `lineRealizable_nonempty`, `empty_not_lineRealizable`, and
  `ordinaryLineCharacterization_empty_fails` were removed because they are
  false under the new convention. No false compatibility aliases are retained.


## Ordinary-line characterization (step 13.2)

- `RankedRoot`, `treeRootData`, `treeRootData_graph` in `RootedSubtrees`:
  natural ranks specify a rooted finite tree, and every finite tree admits
  such data. Connected subtrees have a unique minimum-rank gate, parent
  closure above that gate, and the deeper-gate intersection property.
- `isDuallyChordal_of_neighborhood_subtrees` in `DuallyChordalNeighborhoods`:
  order vertices by gate rank, breaking ties by vertex rank so that the
  chosen gate remains available. Graph-isomorphism transport preserves MNOs.
- `IsJoinTree.neighborhood_connected`, `IsJoinTree.lineGraph_duallyChordal`,
  `IsLineRealizable.duallyChordal` in `LineGraphNeighborhoods`: running
  intersection makes ordinary-line closed neighborhoods tree subtrees.
- `neighborhoodTree_extend` and `IsDuallyChordal.neighborhoodTree` in
  `NeighborhoodTreeExtension` and `OrderingNeighborhoodTrees`: remove the
  first vertex, construct the smaller tree inductively, and redirect parent
  edges when reinserting that vertex. Includes self maximum neighbors and
  disconnected graphs; the compatible tree need not be a graph subgraph.
- `maximalClique_path_convex`, `cliqueEdge_injective`, `cliqueEdge_overlap`,
  `HasNeighborhoodTree.lineRealizable` in `NeighborhoodTreeRepresentation`:
  maximal-clique labels give the shared ground vertices; private vertices
  distinguish hyperedges. Path convexity proves the join-tree condition.
- `ordinaryLineCharacterization`, `sLineGraph_characterization_proved` in
  `OrdinaryLineCharacterization`: C1 and Theorem 5.1, including the empty
  graph and arbitrary ground/graph universes. `IsLineRealizable.changeGroundUniverse`
  supplies the universe transfer. Theorem 1.1 aliases the proved threshold
  result. C1 is removed from the native upper and main asymptotic signatures.

Validation: the full library build and strict axiom audit pass for all 28
modules and 809 project declarations. All 32 headline axiom checks pass,
including the unconditional C1 and threshold characterizations. No proof
placeholders or project axiom declarations were found. At the end of step
13.2, C2–C5 remained separate proof obligations; step 13.3 supplies C2.


## Multiplicative four-spanning trees (step 13.3)

Classical source: [Brandstädt–Chepoi–Dragan (1999), Theorem 3](https://www.cs.kent.edu/~dragan/DiApTrAl.pdf).
The checked existence proof uses compatible-tree gates to establish the
shared-predecessor property.

- `graphBall_succ`, `neighborhoodTree_ball_connected` in `NeighborhoodBalls`:
  graph balls are connected subtrees of the compatible tree, by neighborhood
  expansion. `connected_exists_predecessor` supplies previous-layer neighbors.
- `RankedRoot.outside_gate_mem`, `RankedRoot.common_point_in_subtree`:
  rooted-tree gates give a shared point for subtrees meeting both a connected
  outside set and a root-containing ball; parent descent moves that point
  into the ball while retaining membership in every subtree.
- `layerBridgeGraph`, `layerHighSupport`, `layer_component_common_predecessor`
  in `LayerClusters`: retain edges whose endpoints are at least level k and
  at least one endpoint is above k. Each component's level-k boundary has
  one common adjacent predecessor at level k-1. The proof treats components
  with no higher vertices separately, including singleton boundaries.
- `layerParent`, `spannerParent`, `spannerParent_eq_of_reachable` in
  `FourSpanningTrees`: choose this predecessor consistently across each
  component. Root distance decreases by exactly one on parent edges.
- `neighborhoodTree_exists_fourSpanningTree`,
  `IsDuallyChordal.exists_fourSpanningTree`: the parent graph is a tree
  subgraph. Equal-level pairs in one cluster have tree distance at most two;
  original edges have tree distance at most four. Replacing shortest-walk
  edges proves the all-pairs multiplicative estimate.
- `duallyChordalSpannerInput` supplies the former C2 interface. The native
  tree-spanner and tree-metric theorems take no C2 hypothesis. The distortion
  upper bounds retain only C3, and the main theorem retains C3–C4.

The full project build and strict axiom audit pass for all 31 modules and
865 declarations. The source scan found no proof placeholders, `native_decide`,
or project axiom declarations. All 35 headline axiom checks pass, using only the permitted foundational axioms.
C3–C5 remain open; the next task is step 13.4.


## Tree-embedding foundations (step 13.4.1)

C3 remains unproved. This substep supplies checked ingredients for the
Hilbert-specific construction; it does not remove `TreeHilbertEmbeddingInput`
from the upper bounds or main theorem.

- `finiteHilbertVector`, `finiteHilbertIsometry` in `FiniteHilbertCoordinates`:
  finite Euclidean coordinate spaces, including empty index types and arbitrary
  universes, embed isometrically into `HilbertTarget` by distinct singleton
  coordinates. Addition, subtraction, scalar multiplication, and inner
  products are preserved.
- `finiteHilbertVector_dist_sq` gives exact squared coordinate distances.
  `euclideanDistortion_le_of_coordinate_energies` converts positive lower
  energy L and upper energy U into distortion at most `sqrt(U)/sqrt(L)`.
- `truncatedLengthSum` in `TreeEmbeddingPotentials` subtracts a cumulative
  prefix penalty and sums positive parts. Its mass bounds give at least half
  the total segment length when the truncation parameter times segment count
  is at most one half. `treeTruncationParameter m` is `1/(4*(m+1))`.
- `treePotentialCoordinates_energy`,
  `treePotentialCoordinates_norm_lower_of_length_le` connect the explicit
  square-root coordinates to their recursive energy. For at most m
  nonnegative segment lengths, the coordinate norm is at least half their sum.
- `truncatedLengthSum_terminal_increment` bounds a potential's change when
  the terminal segment grows; `sqrt_product_increment_energy` controls the
  resulting coordinate change without division by a possibly zero potential.
- `fraction_le_log_increment`, `tailHarmonicSum_le_log` prove the weighted
  harmonic-sum bound by telescoping logarithmic increments.

The full build and strict axiom audit pass for all 33 modules and 933
project declarations. The source scan found no proof placeholders,
`native_decide`, or project axiom declarations. All 40 updated headline axiom
checks pass, using only the permitted foundational axioms.
The next task is 13.4.2: construct a consistent monotone path coloring with a
logarithmic bound on the number of root-path segments. Global color alignment,
noncontraction across forks, the edge Lipschitz estimate, and the final
`TreeHilbertEmbeddingInput` witness remain subsequent steps.


## Monotone heavy-path decomposition (step 13.4.2)

- `IsAncestor`, `descendants`, `descendants_siblings_card` in
  `RootedDescendants`: parent steps stop at the root, ancestors of one vertex
  are comparable, and distinct child subtrees are disjoint. Their combined
  sizes plus the parent fit inside the parent's descendant set.
- `heavyChild`, `light_child_half`, `lightDepth_weight_bound` in
  `HeavyPathBudget`: choose a largest child subtree; every other child has
  less than half its parent's size. The invariant
  `2^lightDepth(a) * card(descendants(a)) ≤ card A` gives
  `lightDepth(a) ≤ Nat.log 2 (Fintype.card A)`.
- `pathColor`, `sameColor_comparable`, `pathColor_interval`,
  `pathColor_class_connected` in `MonotonePathColors`: incoming parent
  edges receive global labels at the starts of their heavy paths. A used
  color class is a connected ancestor chain, and colors cannot disappear
  and reappear farther along a root path.
- `segmentHeads`, `segmentHeads_nodup`, `segmentHeads_ancestor_prefix`:
  each root path has an ordered list of distinct segment heads, extending
  the list at an ancestor by a prefix. A root label is retained even if it
  contributes zero edges. This convention includes singleton trees.
- `root_path_color_card_le`, `finite_tree_monotone_decomposition`:
  every finite tree, at any chosen root, has such a decomposition, with
  at most `Nat.log 2 (Fintype.card A) + 1` colors on every simple root path.
  No branching or minimum-size hypothesis is imposed, so paths are included.

The full build and strict axiom audit pass for all 36 modules and 1039
project declarations. The source scan found no proof placeholders,
`native_decide`, or project axiom declarations. All 44 headline axiom checks
pass, using only the permitted foundational axioms. C3 remains open. The next task is 13.4.3: construct the globally indexed embedding
and prove the all-pairs lower distance bound using the potentials from 13.4.1.

## Global tree embedding and lower bound (step 13.4.3)

- `rootEdges`, `rootDifference`, `dist_eq_rootDifference_card` in
  `RootPathCoordinates`: nonroot ancestor vertices represent incoming edges;
  their symmetric difference counts the unique path between two vertices.
- `colorLength`, `dist_eq_colorLength_sum`, `common_head_colorEdges_eq`:
  the graph distance equals the sum of absolute color-length differences.
  Shared colors before the common ancestor's color have identical edge sets.
- `ordered_tail_energy_lower`, `sqrt_product_difference_sq_lower`,
  `fork_distance_sq_le_energy` in `TreePotentialLowerBounds`: ordered suffix
  mass gives quadratic energy, and a shared partial segment plus two private
  branches controls the full distance, with squared constant 256.
- `tailHeads`, `prefixLength`, `colorPotential` in `TreeColorPotentials`:
  rank-ordered finite sums define the truncated suffix potentials on global
  color labels. Each summand is the positive part of its segment length minus
  epsilon times the cumulative length from the chosen color through that
  segment. This is the finite-set formulation of the scalar suffix potential.
- `colorPotential_half_lower`, `privateLength_sq_le_energy`,
  `common_color_potential_upper`: the logarithmic segment budget controls the
  discarded mass, while shared-color tails belong to private branches.
- `treeCoordinates`, `treeHilbertEmbedding` in `TreeHilbertEmbedding`:
  coordinate c at v is the square root of its color length times its potential.
  Coordinates use the single finite ambient color set; unused colors vanish.
  The parameter is `1/(4*(m+1))`, for `m = Nat.log 2 (Fintype.card A) + 1`.
  The Hilbert map is rescaled by 16.
- `graph_dist_sq_le_coordinateEnergy`, `treeHilbertEmbedding_noncontractive`,
  `finite_tree_noncontractive_hilbert_embedding`: uniform all-pairs lower
  distance bounds, including shared partial segments, arbitrary roots, paths,
  and singleton trees.

This supplies the lower half of the intended C3 embedding. The Lipschitz
estimate and the universal `sqrt(log(log n))` conversion remain steps 13.4.4
and 13.4.5. C3 remains an explicit hypothesis in the upper and main results.

Step 13.4.3 validation: the full library build and strict axiom audit pass for
all 40 modules and 1154 project declarations. All 51 headline axiom checks pass
with only the permitted foundational axioms. The project-source scan found no
proof placeholders, `native_decide`, or project axiom declarations.

## Logarithmic Lipschitz estimate (step 13.4.4)

- `ordered_harmonic_sum_le_log`, `ordered_fraction_sum_le_log` in
  `OrderedHarmonicBounds`: weighted harmonic sums on finite color sets are
  bounded by logarithmic increments. The rank key is injective on each
  root-path color set; zero-length colors are allowed.
- `colorLength_parent`, `tailLength_parent`, `prefixLength_parent`,
  `colorPotential_parent_difference` in `TreeEdgeIncrements`: adding a parent
  edge changes only its terminal color length and the terminal summand of
  each suffix potential. These identities cover heavy and light edges.
- `colorPotential_parent_increment`, `colorPotential_parent_eq_of_inactive`:
  for epsilon between zero and one, each potential increases by at most one;
  a nonpositive terminal truncated term causes no change.
- `last_coordinate_parent_energy`, `off_last_parent_energy`, `activeHeads`
  in `TreeEdgeEnergy`: the terminal coordinate contributes at most one to
  squared edge energy. Each other active coordinate contributes at most
  twice its color length divided by its suffix length; all other coordinates
  remain fixed.
- `active_harmonic_bound`, `coordinateEnergy_parent_le`: the active suffix
  lengths are at most the terminal length divided by epsilon. Taking the
  terminal length as the positive harmonic base gives `log(1/epsilon)` and
  total unscaled edge energy at most `1 + 2*log(1/epsilon)`.
- `treeEmbeddingLipschitzBound`, `treeHilbertEmbedding_parent_dist`,
  `treeHilbertEmbedding_dist_le` in `TreeEmbeddingLipschitz`: after the
  existing rescaling by 16, the all-pairs Lipschitz factor is
  `16*sqrt(1 + 2*log(4*(m+1)))`. The edge bound extends along shortest tree
  walks to every pair.
- `finite_tree_hilbert_embedding_segment_bounds`,
  `finite_tree_distortion_le_segment_bound`: combine both bounds for the
  same map and obtain the finite-tree distortion estimate with
  `m = Nat.log 2 (Fintype.card A) + 1`. Arbitrary roots and singleton trees
  are included. No new classical-input hypothesis is assumed.

The C3 input still requires universal positive constants and a size threshold
for the exact `sqrt(log(log n))` rate. That conversion and removal of the C3
hypotheses from callers are step 13.4.5.

Step 13.4.4 validation: the full library build and strict axiom audit pass for
all 44 modules and 1207 project declarations. All 58 headline axiom checks
pass with only the permitted foundational axioms. The project-source scan
found no proof placeholders, `native_decide`, or project axiom declarations.

## Universal tree bound and supplied C3 (step 13.4.5)

- `treeDistortionRate`, `TreeHilbertBound`, `TreeHilbertEmbeddingInput` now
  live in `TreeHilbertUpperBound`; their names and transitive availability
  through `NativeUpperBounds` are preserved.
- `real_log_two_bounds`, `treeEmbeddingLipschitzBound_log_le`: for `n ≥ 256`,
  `Nat.log 2 n ≤ 2*log n`, `log n ≥ 4`, and `log(log n) ≥ 1`. These estimates
  convert the checked segment-budget bound into `64*sqrt(log(log n))`.
- `treeHilbertBound`, `treeHilbertEmbeddingInput`,
  `finite_tree_distortion_upper`: C3 with constant 64 and threshold 256,
  proved for arbitrary vertex universes. The root is chosen internally from
  the nonempty tree. No additional embedding hypothesis is assumed.
- `duallyChordal_distortion_upper`, `nativeComponent_distortion_upper`:
  the four-spanning-tree comparison gives constant 256 and threshold 256.
  Their uniform and big-O variants have no C3 parameter. Alternative tree
  bounds may still use the general `_of_treeBound` reduction helpers.
- `worstCaseDistortion_uniform_upper` is unconditional.
  `worstCaseDistortion_uniform_bounds`, `worstCaseDistortion_isTheta`,
  `acyclicLineDistortion_isTheta`, and `acyclicLineDistortion_main` take only
  `BinaryTreeHilbertLowerBoundInput`, the remaining C4 obligation.

Step 13.4 is complete. Next is step 13.5, the binary-tree depth lower bound;
the contextual C5 comparison remains a separate obligation.

Step 13.4.5 validation: the full build and strict axiom audit pass for all
45 modules and 1214 project declarations. All 65 headline axiom checks and
six signature checks pass. The signatures confirm the arbitrary universe
parameter and absence of C3 from the upper/main results; only C4 remains on
the main theorem. Only the permitted foundational axioms occur. The source
scan found no proof placeholders, `native_decide`, or project axiom declarations.

## Binary-tree Hilbert lower bound (step 13.5)

- `secondDifference_parallelogram`, `fork_secondDifference_lower`,
  `dyadic_path_energy_le` in `DyadicPathEnergy`: the parallelogram identity
  telescopes over dyadic interval lengths, bounding the sum of normalized
  second differences by the sum of squared edge increments.
- `heapPathIndex`, `heapPathVertex`, `heapPathVertex_rootEdges`,
  `binary_fork_dist_lower` in `BinaryLeafPaths`: leaf prefixes use the exact
  existing binary-heap labels. Opposite choices at bit m give graph distance
  at least `2*(q-m)` between depth-q endpoints.
- `flipLeaf_involutive`, `heapLeaf_flip_prefix`,
  `fork_average_energy_lower` in `BinaryForkEnergy`: a single-bit flip
  permutes the finite leaf set and fixes the earlier prefixes. Noncontraction
  contributes at least `card(leaves)*a^2/4` per fork interval.
- `binary_tree_scale_constraint`, `binary_lower_scale_count` in
  `BinaryTreeHilbertLowerBound`: for k admissible dyadic scales, lower scale
  a and edge bound L satisfy `k*a^2 ≤ 8*L^2`. For `h ≥ 4`, the choice
  `k = Nat.log 2 h - 1` satisfies `log h ≤ 3*k`.
- `binaryTree_distortion_depth_lower`, `binaryTreeHilbertLowerBoundInput`:
  distortion is at least `sqrt(log h)/8` for every `h ≥ 4`. The proof treats
  every feasible embedding and then passes to the infimum; it assumes no
  minimizing map. The C4 witness is `b = 1/8`, `h₀ = 4`.

This follows the [Linial–Saks proof](https://link.springer.com/content/pdf/10.1007/s00454-002-2827-z.pdf).
C1–C4 now have checked proofs. Step 13.6 will supply C4 internally to the
existing public lower/main theorems. The contextual C5 proofs remain open.

Step 13.5 validation: the full build and strict axiom audit pass for all
49 modules and 1345 project declarations. All 72 headline axiom checks and
nine signature checks pass. These include the closed C4 witness and its
instantiation of the main theorem. Only permitted foundational axioms occur.
The source scan found no proof placeholders, `native_decide`, or project
axiom declarations.

## Unconditional acyclic theorem APIs (step 13.6)

- `BinaryTreeHilbertLowerBoundInput` now lives beside its checked witness in
  `BinaryTreeHilbertLowerBound`. The lower-bound reduction module imports the
  proof without an import cycle; qualified interface names are preserved.
- `paddedTree_distortion_lower` gives the unconditional numerical bound
  `sqrt(log(log n))/16` for every `n ≥ 31`. Its uniform version and
  `exists_boundedRank_distortion_lower` use the checked C4 proof internally.
- Alternative quantitative lower inputs remain usable through
  `paddedTree_distortion_lower_of_depthBound`,
  `paddedTree_distortion_uniform_lower_of_input`, and
  `exists_boundedRank_distortion_lower_of_input`.
- `worstCaseDistortion_uniform_lower`, `worstCaseDistortion_uniform_bounds`,
  `worstCaseDistortion_isTheta`, `acyclicLineDistortion_isTheta`,
  `exists_boundedRank_nativeFamily_lower`, and `acyclicLineDistortion_main`
  no longer take C4. No C1–C4 hypothesis remains on the primary acyclic
  theorem signatures. Exact cardinalities, rank bounds and quantifier order
  are preserved.

Theorems 1.2 and 7.2 and Corollary 7.3 now have unconditional primary entry
points. Step 13.7 is the separate contextual C5 comparison; step 13.8 is the
final paper-wide clean-build audit.

Step 13.6 validation: the full build and strict axiom audit pass for all
49 modules and 1349 project declarations. All 77 headline axiom checks and
twelve signature checks pass. The primary main/lower signatures have no
C1–C4 hypotheses. Only the permitted foundational axioms occur; the source
scan found no proof placeholders, `native_decide`, or project axiom declarations.
## Step 13.7.1: finite subset embedding foundations

`FiniteSubsetEmbeddings.lean` defines distance to a finite subset, with value
zero for the empty subset, and weighted coordinates in the existing fixed
Hilbert target. It proves the exact squared-distance identity, the Lipschitz
bound, and the lower energy contributed by a separated sampling event.

`FiniteBernoulliSubsets.lean` represents samples by Boolean functions and
weights them by independent inclusion/exclusion factors. It proves
nonnegativity for parameters in `[0,1]`, total mass one, avoidance mass
`(1-p)^|A|`, and disjoint hit/avoid mass
`(1-p)^|A| * (1-(1-p)^|B|)`. These are finite sum identities, including empty
samples and empty ambient types.

`BernoulliSubsetEmbeddings.lean` combines these results into a nonexpansive
Hilbert map at each sampling parameter. Its hit/avoid theorem multiplies the
exact event mass by the squared geometric gap to obtain a lower energy bound.
`MultiscaleSubsetEmbeddings.lean` combines finitely many scales: energies add,
the Lipschitz constant is at most the square root of the number of scales,
and Cauchy-Schwarz converts accumulated gaps into a lower metric estimate.

These foundations use the finite subset-distance method of Bourgain's
embedding proof; see Section 5 of [Naor's lectures, notes by Eskenazis](https://webusers.imj-prg.fr/~alexandros.eskenazis/embeddings_extensions.pdf).
All subsets are retained as coordinates, so this construction does not need
a sampled dimension bound. The uniform ball-growth separation and the
logarithmic distortion estimate are not yet proved. Both original C5 inputs
remain explicit; the main acyclic theorem remains unconditional.

Step 13.7.1 validation: the full build and strict declaration audit passed
for all 53 modules and 1405 project declarations. All 89 headline axiom
checks and sixteen signature checks passed. Only the permitted foundational
axioms occur; the source scan found no proof placeholders, `native_decide`,
or project axiom declarations. Step 13.7.2 is next.

## Step 13.7.2: multiscale geometric separation

`FiniteMetricQuantiles.lean` constructs `quantileRadius x k` from the finite
distance spectrum, using the count `min k |X|`. Its closed ball contains at
least that many points, while its open ball contains fewer than `k`. The
radius is monotone, equals zero at count one, and contains every point once
the requested count reaches the size of the space. Tied distances are allowed.

`BernoulliSeparationProbability.lean` proves a uniform event-mass estimate
using finite powers and Bernoulli's inequality. At sampling probability
`1/(2*m)`, avoiding at most `m` points and hitting at least `m/2` points
has mass at least `1/10` for disjoint regions. No asymptotic probability
estimate or sampling-existence assumption is used.

`BourgainSeparation.lean` caps the larger of the two point-count radii at
half the pair distance. A positive successive gap supplies disjoint near
and far balls with the required cardinalities; the far endpoint may change
between scales. Sampling scale `i` always uses probability
`1/(2*2^(i+1))`, independent of the pair. The gaps telescope from zero to
half the distance when `|X| ≤ 2^K`.

The resulting `bourgainEmbedding K` has Lipschitz constant at most `sqrt K`
and satisfies `dist x y ^ 2 ≤ 40*K*dist (f x) (f y) ^ 2` for all pairs
whenever `|X| ≤ 2^K`. The all-pairs theorem has no geometric separation input.
The logarithmic scale-count estimate and distortion packaging remain in
13.7.3; both original C5 inputs still remain explicit.

Step 13.7.2 validation: the full build and strict declaration audit passed
for all 56 modules and 1457 project declarations. All 96 headline axiom
checks and eighteen signature checks passed, including the all-pairs lower
bound without a separation input. Only the permitted foundational axioms
occur; the source scan found no proof placeholders, `native_decide`, or
project axiom declarations. Step 13.7.3 is next.

## Step 13.7.3: the universal C5 upper bound

`BourgainUpperBound.lean` converts the all-pairs energy estimates to
`DistortionBounds` for the existing Hilbert map. At a positive dyadic depth
`K`, the scale is `1/(8*sqrt K)` and the feasible distortion is `8*K`.
The proof supplies the positive scale and the required distortion-at-least-one
condition before applying the infimum bound.

The scale-count theorem bounds `Nat.log 2 n + 1` by `4*log n` for every
`n ≥ 2`. Consequently `finite_metric_distortion_log_upper` proves distortion
at most `32*log |X|` for any finite metric space with at least two points,
in every source universe. `connected_graph_distortion_log_upper` specializes
this bound to connected graph metrics without loss of cardinality.

`GeneralGraphDistortion.lean` supplies `generalGraphHilbertUpperInput` with
constant 32 and threshold 2. The primary uniform graph upper bound no longer
takes an upper input. Pointwise graph and unrestricted native worst-case upper
bounds have the same constant and threshold, uniformly in positive native
thresholds. The primary graph/native Theta theorems retain only
`DyadicGraphHilbertLowerInput`. Alternative-input reductions remain under
`generalGraphWorstCase_uniform_upper_of_input`,
`generalGraphWorstCase_isTheta_of_inputs`, and
`unrestrictedNativeDistortion_isTheta_of_inputs`.

This closes the C5 upper content. The lower input keeps its original dyadic
graph-existence statement; its proof remains in steps 13.7.4–13.7.6.

Step 13.7.3 validation: the full build and strict declaration audit passed
for all 57 modules and 1473 project declarations. All 106 headline axiom
checks and twenty-five signature checks passed. The primary graph/native
Theta signatures now require only C5 lower; the universal upper theorem
works in every source universe and the pointwise bounds expose constant
32 and threshold 2. Only the permitted foundational axioms occur; the
source scan found no proof placeholders, `native_decide`, or project axiom
declarations. Step 13.7.4 is next.

## Step 13.7.4: Hilbert and graph estimates for lower witnesses

`FiniteHilbertPoincare.lean` defines the ordered-pair and ordered-edge
squared energies. `ScalarGraphPoincare G κ` states the scalar inequality
`pairEnergy ≤ κ*|A|*edgeEnergy`. The coordinate-square series in the fixed
Hilbert target is summed using `HasSum`; finite vertex sums commute with
these convergent series. `scalarGraphPoincare_hilbert` proves the identical
inequality for every Hilbert-valued map, with no change in the constant.
Each undirected edge is counted twice throughout.

`BoundedDegreeGrowth.lean` constructs finite walk balls recursively. Every
endpoint reached in at most `r` steps belongs to the corresponding ball,
whose cardinality is at most `(d+1)^r` when every vertex degree is at most
`d`. Connected graph vertices at distance at most `r` therefore satisfy
the same count bound. This estimate needs no expansion assumption.

`PoincareDistortionLower.lean` shows that when
`2*(d+1)^r ≤ |A|`, at least half the vertices are far from each source
vertex. Their contribution supplies a lower bound on pair energy. Edge
energy is at most `|A|*d*L^2` for maps with edge Lipschitz bound `L`.
Combining these with scalar-to-Hilbert Poincare gives distortion at least
`r/sqrt(2*κ*d)` for a connected graph with the stated degree and scalar
Poincare bounds.

Taking `r = Nat.log (d+1) |A| / 2` gives the explicit bound
`log |A| / (4*log(d+1)*sqrt(2*κ*d))` for `|A| ≥ (d+1)^4`, `d ≥ 1`,
and `κ > 0`. The coefficient is proved positive. The proof applies to every
feasible positive-scale embedding and then takes the distortion infimum.
All constants depend only on `d` and `κ`, not on the graph or embedding.

These are conditional lower-bound tools, not a C5 existence proof.
Step 13.7.5 must construct graph witnesses and prove connectivity, a
uniform degree bound, a scalar Poincare inequality with uniform constant,
and the required size coverage. `DyadicGraphHilbertLowerInput` keeps its
original content and remains unproved; C5 upper and the main acyclic
theorems remain unconditional.

Step 13.7.4 validation: the full build and strict declaration audit passed
for all 60 modules and 1516 project declarations. All 115 headline axiom
checks and twenty-nine signature checks passed. The new lower-bound
theorems expose their degree and scalar Poincare hypotheses, and the
unrestricted Theta signatures still require the original C5 lower input.
Only the permitted foundational axioms occur; the source scan found no
proof placeholders, `native_decide`, or project axiom declarations.
Step 13.7.5 is next.

## Steps 13.7.5–13.7.6: closed expander witnesses and C5

The twelve-module dependency closure of the MGG spectral proof is ported
from [girving/aks](https://github.com/girving/aks), commit
`c7fb62ed80a4a610f87f34db0082cadbd7c00c9f`, under its preserved Apache 2.0
license. See `ThesisFormalization/External/AKS/PROVENANCE.md` for the exact
scope and compatibility edits. No native-evaluation certificates are used.
The imported spectral theorem is compiled locally and has only the three
permitted foundational axioms.

`RegularGraphBridge.lean` constructs a simple graph from a rotation map,
proves degree at most the port count, and proves scalar Poincare constant
512 whenever the spectral contraction is at most 15/16. The proof accounts
for discarded loops and identified parallel edges. It also proves
`scalarGraphPoincare_connected` using component indicators.

`MGGWitnesses.lean` constructs `mggWitness q` on `Fin (q*q)` and proves
connectivity, degree at most 8, and `ScalarGraphPoincare (mggWitness q) 512`
for every `q ≥ 3`. `mggPower_distortion_lower` proves the closed lower
bound `h/1024` for `q = 2^h` and `h ≥ 4`.

`dyadic_graph_lower_witness` in `GeneralGraphDistortion.lean` pads the
square-size witness to exactly `2^k` vertices. It gives `(1/4096)*k` for
every `k ≥ 8`, including odd exponents. `dyadicGraphHilbertLowerInput`
supplies the original C5 lower proposition without changing its content.
The primary uniform lower bound and graph/native Theta theorems supply
the checked witnesses internally; no C5 hypothesis remains in those APIs.
Generic reductions are preserved as `_of_input`, `_of_inputs`, and
`_of_lower_input` helpers.

## Final validation (step 13.8)

All numbered paper results and the contextual unrestricted comparison have
unconditional entry points, with C1–C5 supplied internally. Their mathematical
hypotheses and the recorded size, threshold, empty-family and rank conventions
were reviewed against the PDF. Conditional generic helpers remain separate.

The package-only clean build and strict transitive-axiom audit passed for
all 74 modules and 3024 project declarations. All 126 headline axiom checks,
37 signature prints, and six concrete unconditional API checks passed.
Only `propext`, `Classical.choice`, and `Quot.sound` occur; the source scan
found no proof placeholders, `native_decide`, or project axiom declarations.
The pinned external source blobs and local hashes were verified. All plan
steps through 13.8 are complete. Checks were local; remote CI was not run.
