# Euclidean Embeddings of Acyclic Hypergraph Line Metrics

Lean 4 / Mathlib formalization of Nicholas Popescu's
[arXiv preprint](https://arxiv.org/abs/2610.25658v1), with guidance from Fan Wei.
Lean and Mathlib are pinned to **4.35.0** by `lean-toolchain`, `lakefile.toml`,
and `lake-manifest.json`.

## Submission snapshot

This source-only supplement accompanies the SIDMA submission of the paper.
The theorem inventory and audit were originally prepared against arXiv v1;
the revised manuscript retains the numbered mathematical results and renames
the trace-diameter parameter to Δ_s(C,J). The revision clarifies singleton
components, unused ground vertices, and distinct vertices in the tree
realization proof. No Lean source has been changed for this packaging step.
The audit reports describe earlier validation runs; reproduce the checks below
for this snapshot.

Generative AI tools were used to assist in the development and debugging of
the Lean formalization, not in developing the mathematical results or their
proofs in the manuscript. Original project code is licensed under Apache 2.0
(see `LICENSE` and `NOTICE`). The third-party AKS source retains its original
license and provenance documentation.

## Build and check

Install Lean using [elan](https://github.com/leanprover/elan) and ensure `lake`
is on your PATH. From the extracted project root, optionally fetch Mathlib's
precompiled cache with `lake exe cache get` before building. The first run
requires network access to obtain the pinned toolchain and dependencies.
Do not run `lake update` if reproducing this exact snapshot.

From the project root, run:

```bash
bash scripts/check.sh
```

This runs `lake build` on the complete library, then checks that every source
module under `ThesisFormalization/` is imported by the library entry point.
It also audits every project declaration's transitive axiom dependencies,
including generated and private declarations. The accepted foundational axioms
are `propext`, `Classical.choice`, and `Quot.sound`.

The audit is strict: any declaration depending on `sorryAx` or another
unapproved axiom fails. There are no temporary exceptions. CI runs the same
check command as the local workflow.

For a build without the coverage and axiom audit, use `lake build`. There is no
need to generate `.olean` files manually or add the project root to `LEAN_PATH`.
For a fresh project build, run `lake clean ThesisFormalization` before the
check command. This removes project artifacts and preserves dependency caches;
plain `lake clean` also removes the Mathlib build.

## Current mathematical status

| Module | Contents | Status |
|---|---|---|
| `ThesisFormalization/HypergraphFoundations.lean` | Finite hypergraphs, s-line graphs, traces, trace clique lemma | Checked; Lemma 2.5(ii) complete |
| `ThesisFormalization/GraphRealization.lean` | Private vertices, shared blocks, intersection formula, graph isomorphism | Checked; Proposition 2.2's graph assertion complete |
| `ThesisFormalization/JoinTrees.lean` | Path characterization, trace subtrees, unique components, relabeling and connected restrictions | Lemma 2.5 complete |
| `ThesisFormalization/TreeRealization.lean` | Tree realization, alpha-acyclicity, hyperedge sizes, rank bound | Theorem 7.1 complete |
| `ThesisFormalization/NativeMetric.lean` | Connected graph/native metrics, isometries, realization metrics, subtree distance preservation | Proposition 2.2 metric consequence and Corollary 2.3 complete |
| `ThesisFormalization/JoinTreeComponents.lean` | Component join subtrees, spanning trees, component hypergraph restriction | Lemmas 3.1–3.2 and Proposition 3.3 complete |
| `ThesisFormalization/TreeStretch.lean` | Finite stretch/diameter maxima, spanning bounds, exact trace identity, positivity | Theorem 3.4 complete |
| `ThesisFormalization/EuclideanDistortion.lean` | Positive-scale Hilbert embeddings, finite-space infima, comparison and isometry principles | Distortion framework checked |
| `ThesisFormalization/ForcedJoinPath.lean` | Exact common-core/connector construction, unique join path, stretch and distortion | Proposition 4.1 complete |
| `ThesisFormalization/FiniteSupport.lean` | Remove unused vertices; preserve line graphs and alpha-acyclicity; represent native components on finite ground sets | Checked without classical inputs |
| `ThesisFormalization/NativeUpperBounds.lean` | Multiplicative 4-spanning-tree reduction, uniform numerical distortion bound, big-O families | Theorem 6.1, Proposition 6.2 and Theorem 6.3 unconditional |
| `ThesisFormalization/RootedTreeMetrics.lean` | Decreasing-parent trees, heap/path padding, degree control, tree embedding isometries | Checked without classical inputs |
| `ThesisFormalization/BinaryTreeMetrics.lean` | Complete binary heaps, maximal depth, exact-n padded trees, isometric binary subspaces | Combinatorial and metric construction checked |
| `ThesisFormalization/BinaryTreeLowerBounds.lean` | Depth-to-size estimate, exact-n lower bound, rank at most `3*s+1` realizations | Unconditional primary results; C4 supplied internally |
| `ThesisFormalization/FiniteMetricModels.lean` | Ground relabeling across universes, canonical `Fin n` models, native-component correspondence | Checked without classical inputs |
| `ThesisFormalization/WorstCaseDistortion.lean` | Finite-model supremum, uniform two-sided estimates, main Theta theorem and bounded-rank families | Theorems 1.2/7.2 and Corollary 7.3 unconditional |
| `ThesisFormalization/GraphPadding.lean` | Exact-size connected-graph padding with an isometric original subspace | Checked without classical inputs |
| `ThesisFormalization/ContextualGeometry.lean` | Small-edge isolation, vertex-distance counterexample, trace remark, forced stretch, characterization alias | No classical-input hypotheses |
| `ThesisFormalization/DistortionDefinitions.lean` | Exact Lipschitz-product and normalized-embedding definitions agree with the distortion API | Checked without classical inputs |
| `ThesisFormalization/GeneralGraphDistortion.lean` | Unrestricted native/graph supremum equality, dyadic-to-exact-size transfer, logarithmic Theta comparison | Both C5 witnesses supplied internally; primary comparison unconditional |
| `ThesisFormalization/ThresholdTransforms.lean` | Subset/private-vertex lift, block expansion, independent maximum-neighborhood definition | Transformations complete; original conditional API retained |
| `ThesisFormalization/OrdinaryLineCharacterization.lean` and six supporting modules | Rooted-subtree gates, ordering/tree equivalence, maximal-clique hypergraph construction, universe transfer | C1 checked; Theorems 1.1/5.1 unconditional |
| `ThesisFormalization/FourSpanningTrees.lean`, `NeighborhoodBalls.lean`, `LayerClusters.lean` | Connected balls, shared layer predecessors, parent tree with decreasing root distance, edge-to-all-pairs bounds | C2 checked; Theorem 6.1 unconditional |
| `ThesisFormalization/FiniteHilbertCoordinates.lean`, `TreeEmbeddingPotentials.lean` | Finite-coordinate isometry, energy-to-distortion conversion, truncated potentials and logarithmic scalar estimates | Step 13.4.1 checked; used by C3 |
| `ThesisFormalization/RootedDescendants.lean`, `HeavyPathBudget.lean`, `MonotonePathColors.lean` | Descendant-size heavy paths, consistent monotone colors, logarithmic root-path segment budget | Step 13.4.2 checked; used by C3 |
| `ThesisFormalization/RootPathCoordinates.lean`, `TreePotentialLowerBounds.lean`, `TreeColorPotentials.lean`, `TreeHilbertEmbedding.lean` | Root-path distance identities, global truncated coordinates, shared/private branch estimates, all-pairs noncontraction | Step 13.4.3 checked; used by C3 |
| `ThesisFormalization/OrderedHarmonicBounds.lean`, `TreeEdgeIncrements.lean`, `TreeEdgeEnergy.lean`, `TreeEmbeddingLipschitz.lean` | Active-coordinate increments, weighted harmonic estimate, logarithmic edge energy, all-pairs Lipschitz and segment-budget distortion bounds | Step 13.4.4 checked; used by C3 |
| `ThesisFormalization/TreeHilbertUpperBound.lean` | Universal tree bound with constant 64 and threshold 256, in every vertex universe | C3 proved and supplied internally |
| `ThesisFormalization/DyadicPathEnergy.lean`, `BinaryLeafPaths.lean`, `BinaryForkEnergy.lean`, `BinaryTreeHilbertLowerBound.lean` | Dyadic path energy, heap-path fork distances, finite bit-flip averaging, Hilbert distortion lower bound | C4 proved with constant 1/8 and depth threshold 4 |
| `ThesisFormalization/FiniteSubsetEmbeddings.lean`, `FiniteBernoulliSubsets.lean`, `BernoulliSubsetEmbeddings.lean`, `MultiscaleSubsetEmbeddings.lean` | Weighted subset-distance maps, exact finite Bernoulli sampling laws, hit/avoid energy, multiscale aggregation | Checked foundations used by C5 upper |
| `ThesisFormalization/FiniteMetricQuantiles.lean`, `BernoulliSeparationProbability.lean`, `BourgainSeparation.lean` | Point-count radii, uniform hit/avoid probability, telescoping geometric gaps, all-pairs subset-embedding bounds | Step 13.7.2 checked; used by C5 upper |
| `ThesisFormalization/BourgainUpperBound.lean` | Positive-scale distortion certificate and universal logarithmic bound for every finite metric space with at least two points | C5 upper proved with constant 32 and threshold 2 |
| `ThesisFormalization/FiniteHilbertPoincare.lean`, `BoundedDegreeGrowth.lean`, `PoincareDistortionLower.lean` | Scalar-to-Hilbert Poincare transfer, bounded-degree distance counting, explicit logarithmic distortion lower estimate | Checked tools used by the explicit C5 lower witnesses |
| `ThesisFormalization/External/AKS/` (12 modules), `RegularGraphBridge.lean`, `MGGWitnesses.lean` | Ported MGG spectral proof, simple-graph degree and Poincare transfer, connected explicit lower witnesses | C5 lower proved; source revision, license and hashes recorded in `External/AKS/PROVENANCE.md` |

`worstCaseDistortion_uniform_bounds` combines the upper and lower reductions:
one pair of positive constants and one size threshold work for every `s > 0`.
`worstCaseDistortion_isTheta` packages Theorem 7.2 in Mathlib's asymptotic
notation. Theorem 1.2 reuses that theorem and the bounded-rank lower witnesses.
These results have no C1–C4 theorem hypotheses. Their checked proofs are
supplied internally, including `binaryTreeHilbertLowerBoundInput` for C4.
The separate contextual C5 comparison is also unconditional: both inputs
are supplied by checked proofs.

The supremum ranges over a finite set of connected graph models on `Fin n`.
Its correspondence with native components, finiteness, boundedness and
nonemptiness at positive thresholds and sizes are proved without C1–C4.
`D_s(0) = 0`; `D_s(1) = 1` for positive s. Components from arbitrary ambient
universes are captured by canonical finite models through checked isometries.

The exact-size padded-tree and rank-at-most-`3*s+1` lower constructions are
checked. Their primary lower-bound inequalities and asymptotic families now
use C4 internally. The padded-tree numerical bound is
`sqrt(log(log n))/16` for every `n ≥ 31`. The forced-path example, Theorem 7.1 and the trace/component geometry are
unconditional. The contextual claims and paper-to-code audit are recorded in
[PAPER_AUDIT.md](PAPER_AUDIT.md). The unrestricted logarithmic comparison is
checked without C5 hypotheses, including exact-size padding. The concrete vertex
distance counterexample and equivalence with the paper's Lipschitz-product
definition are unconditional. C3 is proved through five substeps:
13.4.1 supplies the coordinate and scalar foundations; 13.4.2 proves the
monotone path decomposition and logarithmic segment budget; 13.4.3 constructs
the global truncated embedding and proves all-pairs noncontraction after
rescaling by 16; 13.4.4 proves the all-pairs Lipschitz factor
`16*sqrt(1 + 2*log(4*(m+1)))`, with the logarithmic segment budget
`m = Nat.log 2 (Fintype.card A) + 1`. The corresponding finite-tree distortion
bound is unconditional. Step 13.4.5 proves
`64*sqrt(log(log n))` for every tree with `n ≥ 256`, supplies
`treeHilbertEmbeddingInput`, and removes C3 from the upper/main signatures.
The native and dually chordal upper bounds have constant 256 and threshold
256. Step 13.5 proves C4 using dyadic path energy and finite fork averaging:
binary trees of depth `h ≥ 4` have distortion at least `sqrt(log h)/8`.
Step 13.6 supplies this witness internally, removing C4 from the public
lower/main signatures. Step 13.7 is now split into checked units for the
contextual C5 comparison. The first supplies finite random-subset embeddings
and exact sampling-event estimates. Step 13.7.2 proves multiscale geometric
separation: for `|X| ≤ 2^K`, the fixed Hilbert map satisfies
`dist (f x) (f y) ≤ sqrt K * dist x y` and
`dist x y ^ 2 ≤ 40*K*dist (f x) (f y) ^ 2` for every pair.
Step 13.7.3 converts these bounds to distortion at most `32*log n` for
every finite metric space with `n ≥ 2`. The graph and unrestricted native
upper bounds are unconditional. Step 13.7.4 proves the lower-witness tools: a
connected graph with degree bound `d` and scalar Poincare constant `κ`
has distortion at least `log n/(4*log(d+1)*sqrt(2*κ*d))` for `n ≥ (d+1)^4`,
`d ≥ 1`, and `κ > 0`. Steps 13.7.5–13.7.6 verify the explicit MGG family,
prove degree at most 8 and scalar Poincare constant 512, and supply the
original C5 lower input by isometric dyadic padding. The dyadic lower
constant is 1/4096 for exponents at least 8. Primary graph/native Theta
results have no C5 parameters. Step 13.8 is the final paper-wide clean-build audit.

See [THEOREM_INVENTORY.md](THEOREM_INVENTORY.md) for the paper-to-Lean mapping,
explicit conventions, and classical dependencies. See [PAPER_AUDIT.md](PAPER_AUDIT.md) for the detailed validation history and statement contracts.

## Layout

`ThesisFormalization.lean` imports all seventy-four library modules. Lean declarations
retain the `Thesis` namespace; their module names begin with
`ThesisFormalization`. Add new source modules inside `ThesisFormalization/`
and import them from the entry point. The check fails if a module is omitted.

`scripts/CheckProject.lean` is the import and axiom audit, and
`scripts/check.sh` is the shared local/CI entry point. Generated `.olean` files and dependency caches are not included in this archive.

## Classical characterization boundary

`IsDuallyChordal` is defined independently through maximum-neighborhood
orderings. It is not defined as hypergraph representability.
`lineRealizable_threshold_iff` proves threshold independence unconditionally
for positive thresholds and finite-ground alpha-acyclic representations.
`OrdinaryLineCharacterization` names the C1 proposition. Its proof is implemented
as `ordinaryLineCharacterization`; `sLineGraph_characterization_proved` and
`acyclicLineGraph_characterization` supply Theorems 5.1 and 1.1 without C1
hypotheses. The package-only clean build and strict declaration audit pass
for all 3024 project declarations across 74 modules, including the twelve
locally rebuilt external spectral-proof modules. All 126 headline axiom
checks, 37 signature prints, six concrete unconditional API checks, and eight
paper-facing statement contracts pass. The contracts and semantic review are
documented in `PAPER_AUDIT.md` under "Explicit statement contracts".
All plan steps through 13.8 are complete. C1–C5 are supplied internally;
the primary paper and contextual comparison APIs have no classical-input
arguments. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

Alpha-acyclicity includes the empty edge family. For nonempty edge families,
`isAlphaAcyclic_iff_exists_joinTree` recovers exactly the join-tree definition.
Ordinary join trees themselves remain nonempty. This concerns an empty family
of hyperedges, not a nonempty family containing an empty hyperedge.

`lineRealizable_of_isEmpty` represents every empty graph by an empty
alpha-acyclic hypergraph, at every threshold and across universe levels.
`ordinaryLineCharacterization_of_isEmpty` proves the empty C1 case without
classical input. `OrdinaryLineCharacterizationInput` and its reduction lemmas
remain as compatibility interfaces; `ordinaryLineCharacterizationInput` supplies
that input. The native upper bounds and main asymptotic theorem now use C1
internally instead of taking it as a hypothesis.

`duallyChordalSpannerInput` also supplies C2 through a distance-layer parent
construction. Theorem 6.1 has no classical-input hypotheses. The quantitative
upper bounds use the proved C3 internally, and the main asymptotic theorem
uses the proved C4 internally. Compatibility interfaces remain available:
alternative bounds can use the reductions with names ending in
`_of_treeBound`, `_of_depthBound`, and `_of_input`. The primary acyclic
theorem signatures do not take those inputs.

For the human-readable headline axiom list and reduced public signatures, run
`lake env lean scripts/PrintHeadlineAxioms.lean`. The shared check already audits
all project declarations, including generated and private ones.
