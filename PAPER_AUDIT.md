# Paper-to-code audit

Source: [arXiv:2610.25658v1](https://arxiv.org/abs/2610.25658v1), 16 pages. The declaration mapping is in
[THEOREM_INVENTORY.md](THEOREM_INVENTORY.md). This audit distinguishes checked
reductions with hypotheses from proofs of the classical hypotheses themselves.

## Numbered results

| Paper result | Audit conclusion |
|---|---|
| Definitions 2.1, 2.4 | Distinct finite hyperedges, positive paper thresholds, and running intersection are represented. The path formulation of running intersection is proved. Alpha-acyclicity includes empty families explicitly; on nonempty families it is equivalent to a join-tree witness. |
| Proposition 2.2, Corollary 2.3 | Graph isomorphisms and connected metric isometries are both checked. Isolated graph vertices remain distinct via private vertices. |
| Lemma 2.5 | Trace subtrees, cliques, and unique components are checked; empty traces are excluded where connectedness is claimed. |
| Lemmas 3.1–3.2, Proposition 3.3 | Native components induce spanning join subtrees. Only component/connected restriction is used; arbitrary hyperedge deletion is not asserted to preserve alpha-acyclicity. Singleton components are also covered. |
| Theorem 3.4 | Both the exact finite-maximum identity and the natural/real all-pairs distance bounds are checked. Nontrivial components give nonempty maximum families and positivity. |
| Proposition 4.1 | The exact common-core/connector construction has n distinct edges for n at least three, a complete native graph, a unique join path, trace diameter n−1, and native distortion one. |
| Theorems 1.1, 5.1 | Checked without classical-input hypotheses. `ordinaryLineCharacterization` proves C1 from the independent maximum-neighborhood definition, through neighborhood-compatible trees and a maximal-clique hypergraph construction. The threshold transformations and the introductory alias complete both results, including disconnected and empty graphs. |
| Theorem 6.1 | C2 is supplied by the new construction, without a classical-input hypothesis. The tree is a subgraph of the original native graph, on its original vertices, with multiplicative four distance bounds. It is not asserted to be a join tree. The full build and strict axiom audit pass. |
| Proposition 6.2, Theorem 6.3 | Unconditional. C3 is supplied by `treeHilbertEmbeddingInput`. The numerical upper constant is 256 and the size threshold is 256, independent of the graph, hypergraph and positive threshold. The rate is the genuine sqrt(log(log n)). |
| Theorem 7.1 | Alpha-acyclicity, graph and metric realization, exact edge sizes, and the rank bound are checked. |
| Theorems 1.2, 7.2 | Unconditional: C1–C4 are supplied internally. The finite-model supremum captures arbitrary native components through canonical labels. Upper/lower constants are positive and independent of s; all sufficiently large integer sizes are covered. Mathlib Theta and the introductory alias/bundle are checked. |
| Corollary 7.3 | Unconditional: C4 is supplied internally. Exact-n witnesses have n hyperedges, an n-point component, and rank at most 3s+1. The asymptotic family has sizes k+N and covers every sufficiently large size. |

## Contextual claims

| Location | Checked implementation or remaining input |
|---|---|
| Section 2.1, small edges | `smallEdge_isIsolated` proves every edge of size less than s is isolated. |
| Section 2.2, vertex distance | `vertexExampleHypergraph` has native 2-line graph a connected three-vertex path. The actual incident-edge minima are 3, 1, 1, so `vertexExample_triangle_failure` contradicts the triangle inequality. The zero default in the total distance definition is not used for these pairs. |
| Section 2.3, distortion definition | `euclideanDistortion_eq_paperInfimum` identifies the positive-scale infimum with the infimum of the exact distinct-pair Lipschitz products on nontrivial finite spaces. `hasEuclideanDistortion_iff_normalized` checks the rescaling assertion. No minimizing embedding is assumed. |
| Section 2.4, unrestricted comparison | `unrestrictedValues_eq_graphValues` proves equality of exact-size value sets; arbitrary ambient native components are captured. `unrestrictedNativeDistortion_isTheta` proves the log n comparison without C5 hypotheses. The upper has constant 32 and threshold 2; the closed lower supplies dyadic constant 1/4096 for exponents at least 8. `GraphPadding` proves the exact-size extension through an isometric subspace. |
| Remark 3.5 | `trace_native_dist_eq_one` checks native distance one between distinct trace vertices; Theorem 3.4 supplies the join-tree diameter comparison. |
| Discussion after Proposition 4.1 | `exists_forcedJoinPath_largeStretch` gives arbitrary trace stretch even with a unique join tree and native distortion one. |
| Section 7.2, padding | `binaryTree_padded_isometry` checks unchanged binary-tree distances, not merely an injective graph map. |
| Section 8 | Open questions are not theorem targets. The proved summary reuses the corresponding checked or conditional headline results. |

## Conventions and substantive limits

- All paper theorems with a positive threshold explicitly require `0 < s`.
  Some definitions and combinatorial helpers also accept zero; this does not
  extend the paper's graph-class characterizations to zero.
- Native metrics use connected graph wrappers. No metric is assigned using
  natural graph distance on an arbitrary disconnected graph, where Mathlib's
  distance is zero on unreachable pairs. The auxiliary vertex-distance helper
  is interpreted only in connected graphs; no interpretation across disconnected
  components is asserted.
- The ambient ground type may be infinite or in a larger universe. Finite
  support restriction and ground/graph relabeling prove that this generality
  does not add distortion values to the canonical finite-model supremum.
- Empty and singleton source spaces have distortion one. The paper's explicit
  distinct-pair maxima require a nontrivial source; the degenerate convention
  is a documented extension. The n=0 worst-case family is empty and its real
  supremum is set to zero. Positive-threshold singleton worst-case distortion
  is one.
- Empty finite maxima for stretch and rank are zero. Statements requiring a
  positive stretch maximum explicitly use nontrivial components.
- Numerical asymptotic estimates hold above explicit universal thresholds;
  big-O/Theta notation does not claim an unregularized estimate at every small n.
- **Empty-graph convention resolved in step 13.1.** `IsAlphaAcyclic H` means
  `H.edges = ∅` or existence of an ordinary join tree. The empty family is
  therefore alpha-acyclic, while `IsJoinTree` itself still requires a nonempty
  tree. The previous join-tree formulation is recovered by a checked equivalence
  for every nonempty edge family. This is the explicit convention for the
  degenerate case of Definition 2.4.
- Empty graphs have finite-ground representations at every threshold, and the
  empty ordinary-line characterization is proved independently of C1.
  `OrdinaryLineCharacterizationInput.all_graphs` extends a proof of the
  nonempty C1 core to every finite graph. No empty-graph mismatch remains.
- The former `lineRealizable_nonempty`, `empty_not_lineRealizable`, and
  `ordinaryLineCharacterization_empty_fails` declarations described the previous
  convention and have been removed. Their negations are no longer valid under
  the new definition. The new representation and empty-case theorems replace them.

## Remaining classical proofs

| Input | Exact status |
|---|---|
| C1 | Proved as `ordinaryLineCharacterization`. The ordering/tree and tree/hypergraph constructions compile without additional axioms. Theorems 1.1 and 5.1 have unconditional entry points, and C1 is removed from the native upper-bound and main asymptotic signatures. The full build and strict axiom audits pass. |
| C2 | Proved through layer-cluster shared predecessors and a decreasing-distance parent tree in `FourSpanningTrees`. The resulting tree uses original graph edges and has multiplicative bound four. The full build and strict axiom audit pass. |
| C3 | Proved as `treeHilbertBound` and `treeHilbertEmbeddingInput` in `TreeHilbertUpperBound`. The finite-tree distortion bound is `64*sqrt(log(log n))` for every `n ≥ 256`, with the same constants in every vertex universe. The native and dually chordal bounds have constant 256 and threshold 256. C3 is removed from all upper/main headline signatures; generic alternative-bound reductions remain available as `_of_treeBound` helpers. |
| C4 | Proved as `binaryTree_distortion_depth_lower` and `binaryTreeHilbertLowerBoundInput`: distortion is at least `sqrt(log h)/8` for every depth `h ≥ 4`. The proof uses dyadic path energy, heap-path branch separation, and finite bit-flip averaging. It bounds every feasible embedding before taking the infimum. Step 13.6 supplies this proof internally to the primary lower/main results. |
| C5 upper | Proved in steps 13.7.1–13.7.3 through finite subset-distance embeddings, exact sampling laws, ball-growth separation and distortion/rate conversion. `finite_metric_distortion_log_upper` proves `32*log n` for every finite metric space with `n ≥ 2`; `generalGraphHilbertUpperInput` supplies the original graph interface internally. Primary graph/native Theta results no longer require the upper input. |
| C5 lower | Proved in 13.7.5–13.7.6. The locally rebuilt MGG spectral proof supplies explicit connected simple witnesses, degree at most 8 and scalar Poincare constant 512. `mggPower_distortion_lower` proves `h/1024` for square dyadic sizes; `dyadicGraphHilbertLowerInput` supplies every dyadic size with constant 1/4096 and exponent threshold 8. Exact-n padding and native transfer are checked. No C5 parameter remains in the primary comparison APIs. |

C1–C5 have checked proofs and are supplied internally to the primary acyclic
and contextual comparison results. C5 lower uses a pinned, locally rebuilt
external spectral proof and a checked simple-graph bridge. Alternative-input
reduction helpers remain separate from the unconditional primary entry points.

## Reproduce validation

```bash
lake clean ThesisFormalization
bash scripts/check.sh
lake env lean scripts/PrintHeadlineAxioms.lean
```

The package-specific clean preserves dependency caches. The shared check builds
every imported project module and audits every project declaration, including
private and generated declarations. Only `propext`, `Classical.choice`, and
`Quot.sound` are permitted. `PrintHeadlineAxioms.lean` provides the separate
human-readable headline dependency list. The project-source placeholder scan
is also checked during the audit workflow; no proof placeholder is accepted.

Step 12 validation snapshot, before the step 13.1 convention extension: the package-only clean rebuild and shared
check passed for all 21 modules and 657 project declarations, with no unapproved
axioms. All 25 headline axiom commands passed and reported only `propext`,
`Classical.choice`, and `Quot.sound`. The supplemental project-source scan for
proof placeholders and axiom declarations returned no matches. These checks
are local; remote CI was not run in this session.

Step 13.1 validation: the full library build and strict declaration audit passed
for all 21 modules and 675 project declarations after the convention migration.
All 30 updated headline axiom commands passed, with no axioms outside the
permitted foundational set. The source scan found no proof placeholders or
project axiom declarations. At that point C1's substantive nonempty proof and
C2–C5 remained unproved; the convention fix alone did not make the main theorem
unconditional.


Step 13.2 validation: `bash scripts/check.sh` passed for all 28 modules and
809 project declarations. All 32 commands in `scripts/PrintHeadlineAxioms.lean`
passed, including `ordinaryLineCharacterization` and
`sLineGraph_characterization_proved`; their only axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The source scan found no proof placeholders,
`native_decide`, or project axiom declarations. C1 is proved and removed from
Theorems 1.1/5.1 and the native upper-bound/main asymptotic signatures. At that
stage C2–C5 remained unproved, and the main distortion theorem still took
C2–C4 explicitly. The next task was step 13.3, the C2 multiplicative
four-spanning-tree theorem.


Step 13.3 validation: `bash scripts/check.sh` passed for all 31 modules and
865 project declarations. The source scan found no proof placeholders,
`native_decide`, or project axiom declarations. C2 is proved in
`FourSpanningTrees` and supplied through `duallyChordalSpannerInput`.
Theorem 6.1 is unconditional; Proposition 6.2 and Theorem 6.3 retain only C3.
The main asymptotic theorem retains C3–C4. All 35 updated headline axiom checks pass, including the C2 construction,
shared-predecessor theorem, and supplied input. Their only axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The next task is step 13.4, the finite-tree Hilbert upper bound.


Step 13.4.1 validation: `bash scripts/check.sh` passed for all 33 modules and
933 project declarations. The new results preserve finite Euclidean coordinates
in the fixed Hilbert target and prove the scalar truncated-potential, quadratic
energy, terminal-increment, square-root and weighted harmonic logarithmic bounds.
The source scan found no proof placeholders, `native_decide`, or project axiom
declarations. All 40 updated headline axiom checks pass; the added coordinate
and potential results use only the permitted foundational axioms.

C3 remains open: this substep does not construct the monotone tree coloring,
prove the complete all-pairs embedding estimates, or supply
`TreeHilbertEmbeddingInput`. The upper bounds retain C3, and the main asymptotic
theorem retains C3–C4. The next task is step 13.4.2, the logarithmic-budget
monotone path decomposition.


Step 13.4.2 validation: `bash scripts/check.sh` passed for all 36 modules and
1039 project declarations. The heavy-child selection and descendant-cardinality
invariant prove the exact root-path budget `Nat.log 2 (Fintype.card A) + 1`.
Global incoming-edge colors have connected, nonbranching ancestor classes and
satisfy the interval property. Segment lists are duplicate-free and extend by
prefixes. The canonical decomposition theorem applies to any finite tree and
chosen root, including singleton trees and paths. The optional zero-length
root label is included in the budget.

The source scan found no proof placeholders, `native_decide`, or project axiom
declarations. All 44 headline axiom checks pass, using only `propext`,
`Classical.choice`, and `Quot.sound`. C3 remains open:
the global coordinate embedding and its lower/upper metric bounds are not yet
proved. The next task is step 13.4.3, the embedding and noncontraction argument.


Step 13.4.3 implements the global truncated embedding in four new modules:
`RootPathCoordinates`, `TreePotentialLowerBounds`, `TreeColorPotentials`, and
`TreeHilbertEmbedding`. Root-edge symmetric differences prove the exact
color-length metric identity. Common colors before the branching color have
identical edge sets. Rank-ordered finite sums express the truncated suffix
potentials with parameter `1/(4*(m+1))`, where
`m = Nat.log 2 (Fintype.card A) + 1` includes the optional zero-length root label.

The private-branch and shared partial-segment estimates prove
`dist_T(a,b)^2 ≤ 256 * coordinateEnergy(a,b)`. Rescaling the Hilbert map by 16
gives `treeHilbertEmbedding_noncontractive` and
`finite_tree_noncontractive_hilbert_embedding`, for every pair of vertices,
every chosen root, and singleton trees as well as paths and branching trees.
The root is only construction data; no distinguished-root hypothesis is
imposed on the original finite tree.

C3 remains open. The all-pairs lower bound does not establish the Lipschitz
estimate or the universal logarithmic-rate bound. The upper theorem signatures
retain C3 and the main asymptotic theorem retains C3–C4. Step 13.4.4 is next.

Step 13.4.3 validation: `bash scripts/check.sh` passed for all 40 project
modules and 1154 project declarations. All 51 commands in
`scripts/PrintHeadlineAxioms.lean` passed, including the exact metric identity,
shared-color identity, scalar fork estimate, potential mass bound, and both
noncontraction entry points. Only `propext`, `Classical.choice`, and `Quot.sound`
occur. The source scan found no proof placeholders, `native_decide`, or project
axiom declarations. These checks were local; remote CI was not run.


Step 13.4.4 proves both all-pairs metric bounds for the same global map.
`TreeEdgeIncrements` checks the exact changes in color lengths, cumulative
prefixes, and truncated potentials along a parent edge. The terminal coordinate
has squared change at most one. Off-terminal coordinates are unchanged unless
their terminal truncated term is positive; the active suffix lengths are
bounded by terminal length divided by epsilon. `OrderedHarmonicBounds` and
`TreeEdgeEnergy` then prove the unscaled edge-energy bound
`1 + 2*log(1/epsilon)`.

`TreeEmbeddingLipschitz` extends the edge estimate along shortest tree walks,
giving the explicit all-pairs Lipschitz factor
`16*sqrt(1 + 2*log(4*(m+1)))`. Combined with the existing noncontraction bound,
`finite_tree_distortion_le_segment_bound` proves the corresponding finite-tree
distortion estimate for `m = Nat.log 2 (Fintype.card A) + 1`. These results do
not assume C3. The universal constant/threshold witness for the precise
`sqrt(log(log n))` input remains step 13.4.5; no C3 hypothesis has been removed
from the headline results.

Step 13.4.4 validation: `bash scripts/check.sh` passed for all 44 project
modules and 1207 project declarations. All 58 commands in
`scripts/PrintHeadlineAxioms.lean` passed, including the weighted harmonic
bound, parent potential increment, active-coordinate bound, edge-energy
estimate, all-pairs Lipschitz theorem, and finite-tree distortion bound.
Only `propext`, `Classical.choice`, and `Quot.sound` occur. The source scan
found no proof placeholders, `native_decide`, or project axiom declarations.
These checks were local; remote CI was not run.


Step 13.4.5 supplies C3 with universal constant 64 and threshold 256.
`TreeHilbertUpperBound` proves that, for `n ≥ 256`, the real logarithms
satisfy `log n ≥ 4` and `log(log n) ≥ 1`, and the cast natural logarithm
satisfies `Nat.log 2 n ≤ 2*log n`. These estimates convert the explicit
segment-budget bound into `64*sqrt(log(log n))`.
`treeHilbertBound` and `treeHilbertEmbeddingInput` prove the same witness
for finite unweighted tree metrics in every vertex universe. Roots are
chosen internally; there is no new embedding hypothesis.

The four-spanning-tree comparison now gives unconditional native and dually
chordal bounds with constant 256 and threshold 256, including the uniform
and big-O formulations. `worstCaseDistortion_uniform_upper` is unconditional.
The numerical two-sided theorem, the Theta theorem, and the introductory
alias/bundle retain only C4. General reductions for alternative quantitative
tree bounds remain as `_of_treeBound` helpers, separate from the unconditional
headline entry points.

Step 13.4 is complete. Step 13.5, the binary-tree depth lower bound C4, is next.
The unrestricted contextual comparison still retains its separate C5 inputs.

Step 13.4.5 validation: `bash scripts/check.sh` passed for all 45 project
modules and 1214 project declarations. All 65 headline axiom checks and six
signature checks in `scripts/PrintHeadlineAxioms.lean` passed. The signatures
show the arbitrary universe parameter on the C3 witness, no C3 parameter on
the upper bounds, and only `BinaryTreeHilbertLowerBoundInput` on the main
asymptotic results. Only `propext`, `Classical.choice`, and `Quot.sound` occur
in the axiom audit. The source scan found no proof placeholders,
`native_decide`, or project axiom declarations. These checks were local;
remote CI was not run.


Step 13.5 proves C4 with constant `1/8` and depth threshold `4`, following
the [Linial–Saks argument](https://link.springer.com/content/pdf/10.1007/s00454-002-2827-z.pdf).
`DyadicPathEnergy` checks the parallelogram identity and the telescoping
second-difference estimate. `BinaryLeafPaths` supplies heap-prefix geometry
and opposite-branch separation in the existing binary tree. `BinaryForkEnergy`
expresses the bit-flip symmetry as a permutation of a finite leaf set.

`BinaryTreeHilbertLowerBound` compares the lower contribution of each dyadic
scale with the squared edge-energy budget, obtaining `k*a^2 ≤ 8*L^2`.
With `k = Nat.log 2 h - 1`, the estimate `log h ≤ 3*k` holds for `h ≥ 4`.
Applying this to every feasible positive-scale embedding and taking the
infimum proves `binaryTree_distortion_depth_lower` and the closed witness
`binaryTreeHilbertLowerBoundInput`. No minimizing embedding is assumed.

C1–C4 now have checked proofs. The public lower/main signatures still take C4
explicitly; the new witness can instantiate them. Supplying it internally and
removing that parameter is step 13.6. The contextual C5 proofs remain open.

Step 13.5 validation: `bash scripts/check.sh` passed for all 49 project
modules and 1345 project declarations. All 72 headline axiom checks and nine
signature checks passed. The closed C4 witness has no embedding hypothesis;
the signature audit also checks `acyclicLineDistortion_main` instantiated
with it. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the
axiom audit. The source scan found no proof placeholders, `native_decide`,
or project axiom declarations. These checks were local; remote CI was not run.


Step 13.6 removes C4 from the primary lower/main theorem signatures.
The C4 interface moved beside its closed proof, allowing the lower-bound
reduction module to import that proof without a cycle. General reductions
remain as `_of_depthBound` and `_of_input` helpers; primary results supply
the checked witness internally.

`paddedTree_distortion_lower` now states `sqrt(log(log n))/16` for every
`n ≥ 31` without an embedding hypothesis. The uniform padded-tree bound,
bounded-rank exact-size witnesses, native lower-bound family, worst-case
numerical two-sided bound, Theta theorem, and introductory alias/bundle all
have no C1–C4 theorem parameters. Constants still precede the graph/hypergraph
choices and positive threshold; exact size and rank `3*s+1` are preserved.

The primary entry points for Theorems 1.2 and 7.2 and Corollary 7.3 are now
unconditional. Only the separate contextual C5 proofs and the final paper-wide
clean-build audit remain in the plan.

Step 13.6 validation: `bash scripts/check.sh` passed for all 49 project
modules and 1349 project declarations. All 77 headline axiom checks and
twelve signature checks passed. The signatures of the main theorem, Theta
theorem, numerical two-sided bound, bounded-rank witnesses, and lower-bound
family have no C1–C4 arguments. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in the axiom audit. The source scan found no proof
placeholders, `native_decide`, or project axiom declarations. These checks
were local; the separate final clean-build audit remains step 13.8.

## Step 13.7.1: finite random-subset embedding foundations

C5 has been divided into six checked units in the plan because its upper
embedding theorem and its lower-witness graph construction require separate
proofs. The first unit adds four modules: finite subset-distance coordinates,
finite independent Bernoulli weights, their Hilbert embedding estimates, and
aggregation over finitely many sampling scales.

The subset-distance convention includes the empty sample with coordinate
zero. The proofs establish nonnegative normalized sampling weights, exact
avoidance and disjoint hit/avoid masses, exact squared Hilbert energy, a
nonexpansive map at each valid sampling parameter, and the square-root-of-
scale-count Lipschitz bound for the combined map. A separated event contributes
its exact mass times its squared gap; Cauchy-Schwarz then converts a sum of
gaps covering half a pair distance into a lower metric-energy estimate.

The geometric hypotheses in these intermediate lemmas remain explicit.
Step 13.7.2 must construct the ball-growth regions and prove uniform sampling
probabilities and a sufficient total gap for every pair. Step 13.7.3 must
convert those estimates into the original universal C5 upper bound. No new
input replaces that proof, and neither original C5 hypothesis has been removed.
The lower-witness graph construction remains open in steps 13.7.4–13.7.6.
The main acyclic theorem remains unconditional.

Step 13.7.1 validation: `bash scripts/check.sh` passed for all 53 project
modules and 1405 project declarations. All 89 headline axiom checks and
sixteen signature checks passed. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in the axiom audit. The source scan found no proof
placeholders, `native_decide`, or project axiom declarations. The original
C5 inputs retain their content and remain unproved. The next unit is 13.7.2;
the separate final clean-build audit remains step 13.8.

## Step 13.7.2: multiscale Bourgain separation

Three new modules construct the geometric data previously left explicit in
the sampling lemmas. `FiniteMetricQuantiles.lean` defines least point-count
radii in the finite distance spectrum and proves their closed/open ball
cardinality bounds, monotonicity, zero first radius, and terminal coverage.
`BernoulliSeparationProbability.lean` proves that sampling with probability
`1/(2*m)` gives hit/avoid mass at least `1/10` when the avoided region has
at most `m` points and the hit region has at least `m/2` points.

`BourgainSeparation.lean` caps the maximum of the two endpoint radii at
half the pair distance. Each positive dyadic radius increment gives a
disjoint near/far ball event with the required counts; the endpoint order
is chosen separately at each scale. The sampling parameters and the
Hilbert map remain independent of the pair. The increments telescope to
half the distance when the last dyadic count covers the space.

The resulting all-pairs estimates are
`dist (f x) (f y) ≤ sqrt K * dist x y` and
`dist x y ^ 2 ≤ 40*K*dist (f x) (f y) ^ 2` whenever `|X| ≤ 2^K`.
No geometric separation or event-probability hypothesis remains in these
theorems. The original C5 upper input still requires the universal
`O(log n)` distortion bound; its scale-count and distortion conversion
are step 13.7.3. C5 lower remains open. The primary acyclic theorem is
unchanged and unconditional.

Step 13.7.2 validation: `bash scripts/check.sh` passed for all 56 project
modules and 1457 project declarations. All 96 headline axiom checks and
eighteen signature checks passed. The new all-pairs lower theorem assumes
only `Fintype.card X ≤ 2^K`, in addition to the finite metric-space instances;
it has no geometric or probability input. Only `propext`, `Classical.choice`,
and `Quot.sound` occur in the axiom audit. The source scan found no proof
placeholders, `native_decide`, or project axiom declarations. Next is
13.7.3; neither original C5 input has yet been supplied, and the separate
final clean-build audit remains step 13.8.

## Step 13.7.3: supplying the C5 upper bound

`BourgainUpperBound.lean` supplies a positive-scale distortion certificate
for the finite subset map: for `K ≥ 1` and `|X| ≤ 2^K`, its distortion is
at most `8*K`, with scale `1/(8*sqrt K)`. It proves
`Nat.log 2 n + 1 ≤ 4*log n` for `n ≥ 2`, so every finite metric space of
size at least two has Euclidean distortion at most `32*log |X|`.
The graph-metric specialization preserves the vertex count and works in
every vertex universe.

`generalGraphHilbertUpperInput` supplies the original C5 upper proposition
with constant 32 and threshold 2. Primary graph and unrestricted native
worst-case upper bounds use the proved bound internally, with the same
constants for every positive native threshold. Primary graph/native Theta
theorems now require only `DyadicGraphHilbertLowerInput`. The previous
alternative-input reductions remain under `_of_input`/`_of_inputs` names.

C5 upper is closed. C5 lower retains its original statement, with no added
expansion or graph-existence assumption replacing it. Its proof remains in
steps 13.7.4–13.7.6. The main acyclic theorems remain unconditional and the
final clean-build audit remains step 13.8.

Step 13.7.3 validation: `bash scripts/check.sh` passed for all 57 project
modules and 1473 project declarations. All 106 headline axiom checks and
twenty-five signature checks passed. The printed primary graph/native
Theta signatures require only `DyadicGraphHilbertLowerInput`, and the
pointwise upper signatures state constant 32 and threshold 2 explicitly.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in the axiom
audit. The source scan found no proof placeholders, `native_decide`, or
project axiom declarations. Next is step 13.7.4; the separate final clean-build
audit remains step 13.8.

## Step 13.7.4: estimates for the C5 lower witnesses

`FiniteHilbertPoincare.lean` proves scalar-to-Hilbert transfer of the finite
graph Poincare inequality, keeping the same constant. Pair and edge energies
both use ordered pairs; each undirected edge is counted twice. The proof
sums square-coordinate series in `HilbertTarget`, so it applies to the full
fixed Hilbert space, without a finite-support restriction on the map.

`BoundedDegreeGrowth.lean` proves that all graph vertices reached in at most
`r` steps lie in a finite walk ball of size at most `(d+1)^r` when degrees
are bounded by `d`. It specializes this to the short-distance count in
connected graph metrics. This counting lemma has no expansion hypothesis.

`PoincareDistortionLower.lean` combines the far-pair energy lower estimate,
the degree-controlled edge energy upper estimate, and Hilbert Poincare.
It proves distortion at least `r/sqrt(2*κ*d)` when `2*(d+1)^r ≤ |A|`.
Choosing half the integer base-`d+1` logarithm gives the lower bound
`log |A| / (4*log(d+1)*sqrt(2*κ*d))` for `|A| ≥ (d+1)^4`, with `d ≥ 1`
and `κ > 0`. The coefficient is proved positive and depends only on the
degree and scalar Poincare constants. Bounds are proved for every feasible
positive-scale embedding before taking the infimum.

The conditional graph estimates retain `ScalarGraphPoincare G κ` and a
degree bound. Step 13.7.5 must construct witnesses and prove these properties
with uniform constants, together with connectivity and size coverage. No
new assumption replaces the original `DyadicGraphHilbertLowerInput`, which
remains unproved. C5 upper and the main acyclic theorems remain unconditional.

Step 13.7.4 validation: `bash scripts/check.sh` passed for all 60 project
modules and 1516 project declarations. All 115 headline axiom checks and
twenty-nine signature checks passed, including the scalar-to-Hilbert
transfer, degree-controlled distance count, and explicit conditional
distortion lower bounds. The original C5 lower input remains required by
the unrestricted Theta results. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in the declaration audit. The source scan found no proof
placeholders, `native_decide`, or project axiom declarations. Next is
13.7.5; the separate final clean-build audit remains step 13.8.

## Steps 13.7.5–13.7.6: explicit C5 lower witnesses

The explicit Margulis-Gabber-Galil construction is reused from the
Apache-2.0-licensed [girving/aks](https://github.com/girving/aks) source at
commit `c7fb62ed80a4a610f87f34db0082cadbd7c00c9f`. Its twelve-module spectral
proof dependency closure is stored under `ThesisFormalization/External/AKS`.
Imports are relocated and eight integer-cast conversions are normalized for
Lean/Mathlib 4.35.0. Mathematical statements and the original license are
preserved. The optional native-evaluation certificate library is not included.
See `External/AKS/PROVENANCE.md` for the source and local changes.

The port is rebuilt locally, and the imported theorem `spectralGap_mgg`
has only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The same
project-wide audit covers every imported module and private helper, not just
the spectral headline theorem.

`RegularGraphBridge.lean` removes loops and identifies parallel edges from
rotation-map graphs, proves the simple degree bound, and derives scalar
Poincare constant 512 from spectral contraction at most 15/16. Its proof
controls the walk-deviation energy by the simple-edge energy, so parallel
edges do not require an unproved comparison. A scalar Poincare inequality
also implies connectivity on any nonempty finite source, proved using
reachable-component indicator functions.

`MGGWitnesses.lean` supplies connected simple graphs on `Fin (q*q)` for
every `q ≥ 3`, with degree at most 8 and scalar Poincare constant 512.
At `q = 2^h`, their distortion is at least `h/1024` for every `h ≥ 4`.
These are closed witnesses, without expansion or Poincare theorem inputs.

`dyadic_graph_lower_witness` takes `h = k/2` and applies the existing
isometric leaf padding to reach exactly `2^k` vertices. Odd exponents are
included. It proves dyadic constant `1/4096` with exponent threshold 8,
supplying the original `DyadicGraphHilbertLowerInput` as
`dyadicGraphHilbertLowerInput`. The exact-n lower-bound reduction, graph
Theta theorem, and unrestricted native Theta theorem now supply both C5
proofs internally. Alternative-input reductions remain separately named.

`scripts/CheckProject.lean` additionally compiles six concrete uses of
the closed C5 witnesses, the acyclic and unrestricted Theta APIs, and the
line-graph characterization. These checks reject regressions that reintroduce
classical-input arguments into primary entry points.

## Final unconditional audit (step 13.8)

The numbered results and contextual claims in the 16-page PDF were reviewed
against the final inventory and signatures. The introductory theorems remain
aliases/bundles of the later results. Positive thresholds, singleton and
empty-family conventions, finite-model coverage, exact sizes, universal
asymptotic constants, and rank `3*s+1` are preserved. Every numbered paper
result has an unconditional entry point under its recorded mathematical
hypotheses. The unrestricted logarithmic comparison is also unconditional.

`lake clean ThesisFormalization` followed by
`LEAN_NUM_THREADS=2 bash scripts/check.sh` passed. All 74 source modules
were rebuilt, including the twelve imported spectral-proof modules. The
strict audit checked 3024 project declarations, including private and
generated helpers, with no exceptions. Only `propext`, `Classical.choice`,
and `Quot.sound` occur. The six concrete unconditional API checks passed.
All 126 headline axiom checks and 37 signature prints passed as well.

The source scan found no proof placeholders, `native_decide`, or project
axiom declarations. All source modules are imported directly by the root.
The twelve original external files match the pinned upstream Git blobs;
local hashes, compatibility changes, modification notices and the Apache
license are recorded under `External/AKS`. No C1–C5 proof input remains in
the primary paper or contextual comparison APIs. Alternative-input helpers
are retained deliberately. All plan steps are complete. Verification was
local; remote CI was not run.

After the per-file license notices were finalized, a further Lake build
refreshed their artifacts and dependents without changing mathematical
declarations. `lake --no-build build` then reported all targets up to date.
All twelve local source hashes still matched `SOURCE_MANIFEST.json`.

## Final recheck (2026-11-21)

The shared `bash scripts/check.sh` command passed again: all 74 modules
build, all 3024 library declarations pass the strict axiom audit, and the
six concrete unconditional API checks compile. The separate headline run
again passed all 126 axiom checks and 37 signature prints.

The review checked the independent dually-chordal definition, join-tree
and empty-family conventions, connected graph metric wrapper, positive-scale
distortion infimum and its Lipschitz-product equivalence, nonempty worst-case
families, uniform asymptotic quantifiers, exact-size and rank witnesses, and
the closed C5 family/padding argument. No blocking proof or statement issue
was found. All 42 declaration references in the numbered-results table are
present, and all 74 modules are imported directly by the library root.

All twelve external files match their recorded local hashes. Reversing only
the documented notices, import relocations and eight cast-normalization edits
recovers the pinned upstream Git blobs exactly. No proof placeholders,
project axiom declarations, or native-evaluation proof shortcuts were found.
The primary results still have no C1–C5 theorem parameters.

No Lean proof changes were required. Stale planning language in the inventory
introduction was removed. Existing nonblocking style and deprecation warnings
remain. This recheck used the current built sources; the preceding package-only
clean build is recorded above. All verification was local.

## Proof-strategy fidelity

The build, axiom audit, and signature checks establish formal validity and
statement coverage. They do not certify a line-by-line transcription of the
paper's proofs. The following comparison distinguishes the main matching
arguments from proof variants and supplementary proofs of cited results.

| Paper argument | Lean argument | Relationship |
|---|---|---|
| Proposition 2.2 | One private vertex per graph vertex and disjoint s-blocks per edge; intersection calculation gives the line-graph isomorphism and native isometry | Same construction. The ambient type also contains unused nonedge-block vertices; support restriction handles this encoding difference. |
| Lemma 3.1 | Expand native edges through connected traces and concatenate the resulting join-tree paths | Same mechanism, strengthened to paths in the common-edge graph `J ⊓ L_s(H)`. |
| Lemma 3.2 | The paper deletes a join edge and crosses the resulting cut; Lean connects its endpoints in the common-edge subgraph and uses uniqueness of a tree path | Proof variant. The result and tree/trace mechanism agree, but the written cut argument is not transcribed literally. |
| Theorem 3.4 | Bound edge stretch by admissible trace diameters, then use trace cliques for the reverse inequality | Same two inequalities and spanning-tree reduction. |
| Proposition 4.1 | The common s-core and n−1 adjacent-pair connectors force the unique join path; the native metric is equilateral | Same explicit hypergraph and forcing argument. |
| Theorem 5.1 | The s-subset/private-vertex lift reduces to ordinary line graphs; disjoint s-block replacement proves the converse | Same two threshold transformations. |
| Theorems 6.1–6.3 | Restrict to a native component, use dually chordal characterization, obtain a 4-spanner, and transfer the tree distortion estimate | Same reduction chain. Least-distortion transfer is formulated with feasible embeddings and infima, without assuming a minimizing embedding. |
| Theorem 7.1 | Reuse edge blocks/private vertices, take the original tree as join tree, and count incident blocks | Same construction and cardinality/rank argument. |
| Theorem 7.2 and Corollary 7.3 | Choose the largest complete binary tree fitting the size, attach a pendant path to a leaf, preserve its isometric binary subspace, realize the tree, and use maximum degree three | Same exact-size and bounded-rank lower-bound mechanism. |

C1–C4 are cited classical inputs in the paper. Their full Lean proofs are
supplementary developments: neighborhood-compatible trees and orderings,
layer-based spanners, a monotone-color Hilbert embedding, and dyadic fork
averaging. This comparison does not certify that those developments reproduce
every argument in the cited sources verbatim.

The contextual C5 paragraph cites the general logarithmic upper and lower
bounds without giving their full proofs. Lean supplies a finite subset-distance
upper proof and a locally verified external MGG expander lower construction.
In particular, the MGG spectral proof is not a proof written in this paper,
and no claim is made that it duplicates the proof of reference [8].

The precise completion claim is therefore: checked formalizations of the
paper's results, following its main constructions and reductions, with the
above proof variants and expanded proofs of cited inputs. Literal proof-by-proof
fidelity is a stronger requirement than the final build and statement audit.

## Explicit statement contracts (2026-11-21)

`scripts/CheckProject.lean`, namespace `Thesis.PaperStatementAudit`, adds eight
paper-facing contracts to the six existing unconditional API checks. The
shared check command includes them automatically. Their purpose is to expose
the mathematical claims for review, rather than merely print implementation
signatures. They still use the library definitions; this is not an independent
kernel check or a `comparator` run.

Validation: `lake env lean scripts/CheckProject.lean` completed successfully.
All eight new contracts and six existing API checks compile, and the import
and axiom audit again accepts all 3024 library declarations with only the
three permitted foundational axioms. No library proof changes were needed.

| Contract | Semantic point checked |
|---|---|
| Theorems 1.2/7.2 | The supremum is written directly over alpha-acyclic hypergraph components of size n, with positive constants and a threshold chosen before s and n. The rate is explicitly `sqrt(log(log n))`. |
| Ground-type coverage | Every component over an arbitrary ambient type contributes a distortion value represented by a finite canonical ground type. The preceding supremum therefore does not omit such components. |
| Lemma 2.5(i),(ii) | A nonempty s-trace is both an induced join subtree and a native clique, with the same trace and threshold. |
| Lemmas 3.1–3.2 / Proposition 3.3 | The induced join graph is a spanning tree on the native component's actual vertex set. Singleton components are covered too. |
| Theorem 3.4 | Stretch equals the trace-diameter maximum; an upper bound alone would not satisfy this contract. |
| Theorem 6.1 | The four-spanner is a tree subgraph on the same vertices and satisfies both distance inequalities. |
| Theorem 7.1 | A bijection labels distinct hyperedges; alpha-acyclicity, graph isomorphism, exact edge sizes, and the maximum-degree rank bound all hold together. |
| Corollary 7.3 | Witnesses exist for every sufficiently large exact size, with n hyperedges, n component vertices, rank at most 3s+1, and a universal positive lower-bound constant. |

The definition review also confirms that `euclideanDistortion` targets real
Hilbert space and equals the paper's infimum of the Lipschitz-product
distortions on nontrivial finite spaces, by
`euclideanDistortion_eq_paperInfimum`. Running intersection is independently
equivalent to the join-path formulation, by `isJoinTree_iff_paths`.

The paper's upper bounds in Proposition 6.2 and Theorem 6.3 are asymptotic,
with n at least three. The explicit Lean numerical bound uses constant 256
and starts at n=256. This proves the stated asymptotic conclusion; it should
not be described as the same numerical estimate for every n from three.
Finite ambient encodings and stronger singleton/trace statements are recorded
in the inventory. No additional statement mismatch was identified in this
review. Human review of the PDF against these statements and their definitions
remains the final semantic check; compilation does not interpret the PDF.

For reporting this research, distinguish formalizing the results from
transcribing the original arguments. A suitable description is: "We formalize
the stated results in Lean, following the principal constructions and
reductions, with documented alternative arguments and formal proofs of the
cited inputs." A different valid proof establishes the same result when its
definitions, assumptions and conclusion agree. It does not, by itself,
validate each inference of the paper's original proof. Any claimed algorithm,
complexity bound, constructive content, or specific numerical constant must
also be preserved if it is part of the research claim.
