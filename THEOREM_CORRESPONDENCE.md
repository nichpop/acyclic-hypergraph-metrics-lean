# Theorem correspondence

This table compares the Lean library with Nicholas Popescu,
[*Euclidean Embeddings of Acyclic Hypergraph Line Metrics*](https://arxiv.org/html/2610.25658v1),
arXiv:2610.25658v1. Declaration names below have namespace `Thesis` unless
another namespace is written. A row marked **combined** needs more than one
declaration for the full manuscript assertion; **alternative** denotes a
different but mathematically corresponding formulation. This mapping is to
the publicly available arXiv v1; any later manuscript revision should be
checked against it.

| Manuscript | Lean declarations and source | Correspondence |
|---|---|---|
| Definition 2.1 | `sLineGraph` — [HypergraphFoundations](ThesisFormalization/HypergraphFoundations.lean) | **Exact adjacency rule** for distinct hyperedges, with threshold `s : ℕ`. Paper results assume `0 < s`. |
| Proposition 2.2 | `graphRealizationIso` — [GraphRealization](ThesisFormalization/GraphRealization.lean); `graphRealization_nativeIso` — [NativeMetric](ThesisFormalization/NativeMetric.lean) | **Combined.** The graph isomorphism works for a finite simple graph and positive `s`; the metric isometry additionally assumes connectedness. |
| Corollary 2.3 | `exists_nativeMetric_isometry`, `nativeMetric_is_graphMetric` — [NativeMetric](ThesisFormalization/NativeMetric.lean) | **Combined.** Isometric equivalences express the two directions for connected finite graph metrics. |
| Definition 2.4 | `IsJoinTree`, `IsAlphaAcyclic`, `isJoinTree_iff_paths` — [JoinTrees](ThesisFormalization/JoinTrees.lean) | **Alternative convention.** The empty edge family is explicitly alpha-acyclic; an ordinary join tree is nonempty. Unused ground vertices are allowed. |
| Lemma 2.5(i) | `trace_isJoinSubtree` — [JoinTrees](ThesisFormalization/JoinTrees.lean) | **Exact for nonempty traces.** It gives an induced tree; path convexity is proved separately as `trace_path_convex`. |
| Lemma 2.5(ii) | `trace_is_clique` — [HypergraphFoundations](ThesisFormalization/HypergraphFoundations.lean) | **Stronger statement:** no acyclicity or join tree is needed. |
| Lemma 2.5(iii) | `trace_unique_component` — [JoinTrees](ThesisFormalization/JoinTrees.lean) | **Exact for nonempty traces** of an `s`-set; no acyclicity assumption is needed. |
| Lemma 3.1 | `nativeComponent_isJoinSubtree`, `nativeComponent_path_convex` — [JoinTreeComponents](ThesisFormalization/JoinTreeComponents.lean) | **Combined.** The induced join graph is a tree and its paths remain in the native component. |
| Lemma 3.2 | `joinComponent_le_nativeComponent` — [JoinTreeComponents](ThesisFormalization/JoinTreeComponents.lean) | **Exact graph inclusion** for join edges within a native component. |
| Proposition 3.3 | `joinComponent_isSpanningTree` — [JoinTreeComponents](ThesisFormalization/JoinTreeComponents.lean) | **Exact, including singleton components.** The tree is on the component's original vertices. |
| Theorem 3.4 | `joinStretch_eq_traceDiameter`, `native_join_dist_bounds`, `nativeMetric_join_bounds` — [TreeStretch](ThesisFormalization/TreeStretch.lean) | **Combined.** The finite maximum identity and natural/real distance inequalities are separate. Empty maxima are zero, so the identity also covers singleton components. |
| Proposition 4.1 | `exists_forcedJoinPath`, `forcedJoin_unique`, `forced_traceDiameterMax`, `forced_native_distortion` — [ForcedJoinPath](ThesisFormalization/ForcedJoinPath.lean) | **Combined.** For `n ≥ 3` and `s > 0`, the construction has a unique path join tree, trace diameter `n−1`, and distortion one. |
| Theorems 1.1 and 5.1 | `acyclicLineGraph_characterization` — [ContextualGeometry](ThesisFormalization/ContextualGeometry.lean); `sLineGraph_characterization_proved` — [OrdinaryLineCharacterization](ThesisFormalization/OrdinaryLineCharacterization.lean) | **Exact characterization** for finite graphs and `s > 0`, including empty graphs. The first declaration is an introductory alias. |
| Theorem 6.1 | `nativeComponent_exists_treeSpanner`, `nativeComponent_exists_treeMetric` — [NativeUpperBounds](ThesisFormalization/NativeUpperBounds.lean) | **Combined.** The tree is a spanning subgraph of the native component, with both distance inequalities and factor four; it is not claimed to be a join tree. |
| Proposition 6.2 | `duallyChordal_distortion_upper`, `duallyChordal_distortion_uniform_upper`, `duallyChordal_distortion_isBigO` — [NativeUpperBounds](ThesisFormalization/NativeUpperBounds.lean) | **Alternative quantitative form.** Numerical bound `256√(log(log n))` is stated for `n ≥ 256`; a separate big-O declaration gives the paper's asymptotic assertion. |
| Theorem 6.3 | `nativeComponent_distortion_upper`, `nativeComponent_distortion_uniform_upper`, `nativeComponent_distortion_isBigO` — [NativeUpperBounds](ThesisFormalization/NativeUpperBounds.lean) | **Alternative quantitative form.** The uniform bound has constant 256 above size 256, independent of `s`, hypergraph, and component. |
| Theorem 7.1 | `treeRealizationIso`, `treeRealization_alphaAcyclic`, `realizationEdge_card`, `treeRealization_rank_le`, `exists_treeRealization` — [TreeRealization](ThesisFormalization/TreeRealization.lean) | **Combined.** The bundled existential includes a bijection between tree vertices and distinct hyperedges, exact edge sizes, graph isomorphism, acyclicity, and rank bound. |
| Theorems 1.2 and 7.2 | `acyclicLineDistortion_isTheta`, `acyclicLineDistortion_main`, `worstCaseDistortion_uniform_bounds`, `worstCaseDistortion_isTheta` — [WorstCaseDistortion](ThesisFormalization/WorstCaseDistortion.lean) | **Combined and alternative.** The introductory theorem also includes bounded-rank witnesses. Lean uses a finite canonical-model supremum, proved equal to the component supremum by `worstCaseDistortion_eq_componentSup`; numerical constants and a size threshold precede all positive `s`. |
| Corollary 7.3 | `exists_boundedRank_distortion_lower` — [BinaryTreeLowerBounds](ThesisFormalization/BinaryTreeLowerBounds.lean); `exists_boundedRank_nativeFamily_lower` — [WorstCaseDistortion](ThesisFormalization/WorstCaseDistortion.lean) | **Alternative quantitative form.** For every sufficiently large exact size and every positive `s`, a witness has rank at most `3s+1`, exactly `n` hyperedges and an `n`-point component. The family theorem indexes sizes by `k+N`. |

The unrestricted comparison following Corollary 2.3 is represented by
`unrestrictedNativeDistortion_isTheta` in
[GeneralGraphDistortion](ThesisFormalization/GeneralGraphDistortion.lean).
Its statement uses Mathlib's asymptotic `IsTheta` with the rate `log n`.
Classical supporting inputs are proved within the library: the ordinary-line
characterization in [OrdinaryLineCharacterization](ThesisFormalization/OrdinaryLineCharacterization.lean),
four-stretch spanning trees in [FourSpanningTrees](ThesisFormalization/FourSpanningTrees.lean),
the Hilbert tree bound in [TreeHilbertUpperBound](ThesisFormalization/TreeHilbertUpperBound.lean),
the binary-tree lower bound in [BinaryTreeHilbertLowerBound](ThesisFormalization/BinaryTreeHilbertLowerBound.lean),
and the general finite-metric upper bound in [BourgainUpperBound](ThesisFormalization/BourgainUpperBound.lean).

Lean's finite hypergraphs have distinct edges but may have an infinite ambient
ground type, unused vertices, or empty edges. Native metrics are defined
componentwise. Empty and singleton source spaces have distortion one; the
paper's distinct-pair distortion formula concerns nontrivial spaces. These
conventions and the exact numerical thresholds matter when comparing
statements. ArXiv v1 denotes the trace-diameter parameter by $D_s(C,J)$;
the revised SIDMA manuscript uses $\Delta_s(C,J)$. Its theorem numbering and
principal mathematical results are unchanged. Lean names this parameter
`traceDiameterMax`.
