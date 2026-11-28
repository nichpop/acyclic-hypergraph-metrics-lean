# Euclidean Embeddings of Acyclic Hypergraph Line Metrics

Lean 4 formalization accompanying Nicholas Popescu's paper,
[*Euclidean Embeddings of Acyclic Hypergraph Line Metrics*](https://arxiv.org/abs/2610.25658)
(arXiv:2610.25658), with guidance from Fan Wei. The
[theorem correspondence](THEOREM_CORRESPONDENCE.md)
locates the manuscript's numbered results in the source.

## Mathematical results

For a finite hypergraph $H$ and an integer $s\geq 1$, the $s$-line graph
$L_s(H)$ has the hyperedges of $H$ as vertices; distinct hyperedges are
adjacent when their intersection has at least $s$ elements. The *native*
metric is its shortest-path metric on each connected component.

The formalization covers the following results.

- Every finite graph is an $s$-line graph of a hypergraph. Consequently,
  unrestricted native metrics realize all finite connected graph metrics, with
  worst-case Euclidean distortion $\Theta(\log n)$.
- The $s$-line graphs of $\alpha$-acyclic hypergraphs are exactly the dually
  chordal graphs. Every connected such graph has a spanning tree with
  multiplicative stretch at most $4$.
- For a join tree $J$, the induced tree on each native component is spanning.
  Its exact stretch is the maximum diameter of the relevant $s$-traces in
  $J$. An explicit example has arbitrarily large join-tree stretch while its
  native metric has Euclidean distortion $1$.
- Every finite tree $Q$ is an $s$-line graph of an $\alpha$-acyclic
  hypergraph whose rank is at most $1+s\Delta(Q)$.
- If $D_s(n)$ is the supremum of Euclidean distortions of $n$-point native
  components of $\alpha$-acyclic hypergraphs, then
  $D_s(n)=\Theta(\sqrt{\log\log n})$ for every fixed $s\geq1$.
  Positive lower and upper constants can be chosen uniformly over $s$.
  The lower bound already holds with hypergraph rank at most $3s+1$.

The library also formalizes supporting classical results used in these
arguments: the ordinary-line characterization of dually chordal graphs,
four-stretch spanning trees, upper bounds for tree embeddings into Hilbert
space, binary-tree lower bounds, Bourgain's logarithmic upper bound for finite
metrics, and logarithmic graph lower-bound witnesses. The last group uses
attributed third-party AKS spectral proof modules.

## Reproduce the checks

The project pins Lean to `leanprover/lean4:v4.35.0` in `lean-toolchain` and
Mathlib to `v4.35.0` in `lakefile.toml`; `lake-manifest.json` locks the exact
dependency revisions. Install [elan](https://github.com/leanprover/elan),
ensure `lake` is on `PATH`, and run these commands from the repository root:

```bash
lake exe cache get       # optional: download the pinned Mathlib build cache
bash scripts/check.sh
lake env lean scripts/PrintHeadlineAxioms.lean  # optional: readable headline audit
```

The first run downloads the pinned toolchain and dependencies. To build
without the audit, run `lake build`. For a clean build of the project library
while retaining dependency caches, run `lake clean ThesisFormalization` before
`bash scripts/check.sh`. Reproduction of this snapshot does not require a
dependency update.

`scripts/check.sh` builds the library and runs `scripts/CheckProject.lean`.
That check confirms that every project source module is imported and audits
the transitive axioms of every project declaration, including generated and
private declarations. The separate headline script prints axiom dependencies
and principal signatures for inspection.

Local verification on **November 28, 2026** completed a build of **9,122
jobs**. The strict audit checked **3,024 project declarations** and found no
unapproved axioms. All **126 explicitly checked headline and supporting
declarations** depended only on `propext`, `Classical.choice`, and `Quot.sound`.
These are Lean's standard foundations for propositional extensionality,
classical choice, and quotient equality. They are not project-specific
mathematical assumptions; reliance on an unapproved axiom, including a proof
placeholder, fails the strict audit.

## Source navigation

| Topic | Main source files |
|---|---|
| Hypergraphs, line graphs, join trees, and components | [HypergraphFoundations](ThesisFormalization/HypergraphFoundations.lean), [JoinTrees](ThesisFormalization/JoinTrees.lean), [JoinTreeComponents](ThesisFormalization/JoinTreeComponents.lean) |
| Graph and tree realization | [GraphRealization](ThesisFormalization/GraphRealization.lean), [TreeRealization](ThesisFormalization/TreeRealization.lean) |
| Native metrics, trace stretch, forced path | [NativeMetric](ThesisFormalization/NativeMetric.lean), [TreeStretch](ThesisFormalization/TreeStretch.lean), [ForcedJoinPath](ThesisFormalization/ForcedJoinPath.lean) |
| Dually chordal characterization | [ThresholdTransforms](ThesisFormalization/ThresholdTransforms.lean), [OrdinaryLineCharacterization](ThesisFormalization/OrdinaryLineCharacterization.lean) |
| Four-stretch trees and upper bound | [FourSpanningTrees](ThesisFormalization/FourSpanningTrees.lean), [TreeHilbertUpperBound](ThesisFormalization/TreeHilbertUpperBound.lean), [NativeUpperBounds](ThesisFormalization/NativeUpperBounds.lean) |
| Binary-tree lower bound and main asymptotics | [BinaryTreeHilbertLowerBound](ThesisFormalization/BinaryTreeHilbertLowerBound.lean), [BinaryTreeLowerBounds](ThesisFormalization/BinaryTreeLowerBounds.lean), [WorstCaseDistortion](ThesisFormalization/WorstCaseDistortion.lean) |
| Unrestricted comparison | [BourgainUpperBound](ThesisFormalization/BourgainUpperBound.lean), [GeneralGraphDistortion](ThesisFormalization/GeneralGraphDistortion.lean) |

All library modules are imported by [ThesisFormalization.lean](ThesisFormalization.lean).
The [theorem correspondence](THEOREM_CORRESPONDENCE.md) gives declaration-level
navigation and records differences between manuscript and Lean formulations.

## License, attribution, and disclosure

Original project code is licensed under Apache License 2.0; see
[LICENSE](LICENSE) and [NOTICE](NOTICE). The third-party AKS modules retain
their own [license](ThesisFormalization/External/AKS/LICENSE),
[provenance](ThesisFormalization/External/AKS/PROVENANCE.md), and
[source manifest](ThesisFormalization/External/AKS/SOURCE_MANIFEST.json).

Generative AI was used exclusively to assist in developing and debugging the
Lean formalization. It was not used to develop the mathematical results or the
proofs in the manuscript.
