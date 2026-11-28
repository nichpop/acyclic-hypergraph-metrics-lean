import ThesisFormalization
import Lean.Util.CollectAxioms

/-!
Check import coverage and transitive axiom dependencies of every declaration
in the project modules, including private declarations and generated helpers.
Run from the project root after `lake build`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  for path in ← System.FilePath.walkDir "ThesisFormalization" do
    if path.extension == some "lean" then
      let modName := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless moduleNames.contains modName do
        throwError "Project module {modName} is not imported by ThesisFormalization.lean"
  let permittedAxioms := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (declName, _) in env.constants.toList do
    if let some modIdx := env.getModuleIdxFor? declName then
      let modName := moduleNames[modIdx.toNat]!
      if (`ThesisFormalization).isPrefixOf modName then
        checked := checked + 1
        for axiomName in ← Lean.collectAxioms declName do
          unless permittedAxioms.contains axiomName do
            throwError "{declName} depends on unapproved axiom {axiomName}"
  logInfo m!"Checked {checked} project declarations; no unapproved axioms."

/-! These concrete uses fail if classical-input arguments return to primary APIs. -/
namespace Thesis

example : GeneralGraphHilbertUpperInput := generalGraphHilbertUpperInput

example : DyadicGraphHilbertLowerInput := dyadicGraphHilbertLowerInput

example (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (worstCaseDistortion s) treeDistortionRate :=
  acyclicLineDistortion_isTheta s hs

example : Asymptotics.IsTheta Filter.atTop generalGraphWorstCase
    (fun n : ℕ => Real.log (n : ℝ)) := generalGraphWorstCase_isTheta

example (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (unrestrictedNativeWorstCase s)
      (fun n : ℕ => Real.log (n : ℝ)) := unrestrictedNativeDistortion_isTheta s hs

example {A : Type} [Fintype A] (G : SimpleGraph A) (s : ℕ) (hs : 0 < s) :
    IsDuallyChordal G ↔ IsLineRealizable G s := sLineGraph_characterization_proved G s hs

end Thesis

/-!
Paper-facing statement contracts. These explicitly expose hypotheses,
quantifier order, and conclusions for comparison with the PDF. They use the
library's definitions, so reviewing those definitions remains essential.
These are type-checked contracts, not an independent kernel/comparator run.
-/
namespace Thesis.PaperStatementAudit

attribute [local instance] Classical.propDecidable

-- Theorems 1.2/7.2: write the component supremum directly, without the
-- implementation's finite graph model. Both constants and N precede s.
example : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 3 ≤ N ∧
    ∀ s, 0 < s → ∀ n, N ≤ n →
      let D := sSup {d : ℝ | ∃ m : ℕ, ∃ (H : FiniteHypergraph (Fin m))
        (C : (sLineGraph H s).ConnectedComponent),
        IsAlphaAcyclic H ∧ Nat.card C = n ∧
          d = euclideanDistortion (NativeMetric H s C)}
      c * Real.sqrt (Real.log (Real.log (n : ℝ))) ≤ D ∧
        D ≤ K * Real.sqrt (Real.log (Real.log (n : ℝ))) := by
  obtain ⟨c, hc, K, hK, N, hN, hb⟩ := worstCaseDistortion_uniform_bounds
  refine ⟨c, hc, K, hK, N, hN, ?_⟩
  intro s hs n hn
  simpa only [worstCaseDistortion_eq_componentSup, nativeDistortionValues,
    treeDistortionRate] using hb s hs n hn

-- Fin m in the preceding contract does not restrict the ambient universe:
-- every native component on any ground type contributes to the same values.
example {V : Type*} [DecidableEq V] (H : FiniteHypergraph V)
    (hH : IsAlphaAcyclic H) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    ∃ m : ℕ, ∃ (K : FiniteHypergraph (Fin m))
      (D : (sLineGraph K s).ConnectedComponent),
      IsAlphaAcyclic K ∧ Nat.card D = Nat.card C ∧
        euclideanDistortion (NativeMetric H s C) =
          euclideanDistortion (NativeMetric K s D) := by
  have h := nativeDistortion_mem_values hH s (Nat.card C) C rfl
  rw [realizableDistortionValues_eq_native] at h
  exact h

-- Lemma 2.5(i),(ii): the same trace is a join subtree and a native clique.
example {V : Type*} [DecidableEq V] {H : FiniteHypergraph V}
    {J : SimpleGraph H.edges} (hJ : IsJoinTree H J)
    (s : ℕ) (S : Finset V) (hS : S.card = s) (hne : (trace H S).Nonempty) :
    (J.induce (↑(trace H S) : Set H.edges)).IsTree ∧
      (sLineGraph H s).IsClique (↑(trace H S) : Set H.edges) :=
  ⟨trace_isJoinSubtree hJ S hne, trace_is_clique H S s hS⟩

-- Lemmas 3.1–3.2 / Proposition 3.3: all components, with no extra hypothesis.
example {V : Type*} [DecidableEq V] {H : FiniteHypergraph V}
    {J : SimpleGraph H.edges} (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    (J.induce C.supp).IsTree ∧ J.induce C.supp ≤ C.toSimpleGraph :=
  joinComponent_isSpanningTree hJ s C

-- Theorem 3.4: exact equality, rather than only a stretch upper bound.
example {V : Type*} [DecidableEq V] {H : FiniteHypergraph V}
    {J : SimpleGraph H.edges} (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    edgeStretch (J.induce C.supp) C.toSimpleGraph = traceDiameterMax J s C :=
  joinStretch_eq_traceDiameter hJ s C

-- Theorem 6.1: the tree is a subgraph on the SAME vertices, with factor four.
example {V : Type*} [DecidableEq V] {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph H s).ConnectedComponent) [Fintype C] :
    ∃ T : SimpleGraph C, T.IsTree ∧ T ≤ C.toSimpleGraph ∧
      ∀ x y, C.toSimpleGraph.dist x y ≤ T.dist x y ∧
        T.dist x y ≤ 4 * C.toSimpleGraph.dist x y :=
  nativeComponent_exists_treeSpanner hH s hs C

-- Theorem 7.1: one DISTINCT edge per tree vertex, the exact edge size,
-- graph isomorphism, alpha acyclicity, and the maximum-degree rank bound.
example {U : Type*} [Fintype U] [DecidableEq U]
    (Q : SimpleGraph U) (hQ : Q.IsTree) (s : ℕ) (hs : 0 < s) :
    ∃ (H : FiniteHypergraph (RealizationVertex U s)) (E : U ≃ H.edges),
      IsAlphaAcyclic H ∧ Nonempty (Q ≃g sLineGraph H s) ∧
      (∀ u, (E u).val.card = 1 + s * Q.degree u) ∧
      H.rank ≤ 1 + s * Q.maxDegree :=
  exists_treeRealization Q hQ s hs

-- Corollary 7.3: every sufficiently large EXACT size, with rank 3s+1;
-- this is stronger than a lower bound only along a binary-tree subsequence.
example : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧
    ∀ n, N ≤ n → ∀ s, 0 < s →
      ∃ (H : FiniteHypergraph (RealizationVertex (Fin n) s))
        (C : (sLineGraph H s).ConnectedComponent),
        IsAlphaAcyclic H ∧ Nat.card H.edges = n ∧ Nat.card C = n ∧
        H.rank ≤ 3 * s + 1 ∧
        c * Real.sqrt (Real.log (Real.log (n : ℝ))) ≤
          euclideanDistortion (NativeMetric H s C) :=
  exists_boundedRank_distortion_lower

end Thesis.PaperStatementAudit
