import ThesisFormalization.ForcedJoinPath
import ThesisFormalization.ThresholdTransforms
import ThesisFormalization.OrdinaryLineCharacterization

/-!
# Contextual geometry and the vertex-distance counterexample

The auxiliary vertex distance is only evaluated on represented vertices in a
connected native graph. The total definition uses zero for undefined pairs.
-/

namespace Thesis

universe u v

theorem smallEdge_isIsolated {V : Type*} [DecidableEq V] (H : FiniteHypergraph V)
    (s : ℕ) (e : H.edges) (he : e.val.card < s) : (sLineGraph H s).IsIsolated e := by
  intro f hf
  have hover := hf.2
  have hi := Finset.card_le_card (Finset.inter_subset_left (s₁ := e.val) (s₂ := f.val))
  omega

/-- Theorem 1.1 reuses the proved positive-threshold characterization. -/
theorem acyclicLineGraph_characterization {A : Type v} [Fintype A] (G : SimpleGraph A)
    (s : ℕ) (hs : 0 < s) :
    IsDuallyChordal G ↔ IsLineRealizable.{u, v} G s :=
  sLineGraph_characterization_proved G s hs

theorem empty_isDuallyChordal (G : SimpleGraph Empty) : IsDuallyChordal G := by
  refine ⟨(Fintype.equivFin Empty).symm, ?_⟩
  intro i
  exact Fin.elim0 i

theorem empty_lineRealizable (s : ℕ) :
    IsLineRealizable.{u, 0} (⊥ : SimpleGraph Empty) s :=
  lineRealizable_of_isEmpty _ s

/-- The formerly obstructed case is proved without the classical C1 input. -/
theorem ordinaryLineCharacterization_empty :
    OrdinaryLineCharacterization.{u, 0} (⊥ : SimpleGraph Empty) :=
  ordinaryLineCharacterization_of_isEmpty _

theorem empty_sLineGraph_characterization (s : ℕ) :
    IsDuallyChordal (⊥ : SimpleGraph Empty) ↔
      IsLineRealizable.{u, 0} (⊥ : SimpleGraph Empty) s :=
  ⟨fun _ => empty_lineRealizable s, fun _ => empty_isDuallyChordal _⟩

/-- Remark 3.5: every distinct pair in a trace has native distance one. -/
theorem trace_native_dist_eq_one {V : Type*} [DecidableEq V] (H : FiniteHypergraph V)
    (s : ℕ) (S : Finset V) (hS : S.card = s) (C : (sLineGraph H s).ConnectedComponent)
    (e f : C) (he : e.val ∈ trace H S) (hf : f.val ∈ trace H S) (hne : e ≠ f) :
    C.toSimpleGraph.dist e f = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  exact trace_is_clique H S s hS he hf (Subtype.val_injective.ne hne)

/-- The discussion after Proposition 4.1: even the unique join tree can have
arbitrarily large trace stretch while the native distortion stays one. -/
theorem exists_forcedJoinPath_largeStretch (s : ℕ) (hs : 0 < s) (B : ℕ) :
    ∃ (H : FiniteHypergraph (Fin s ⊕ Fin ((B + 3) - 1)))
      (J : SimpleGraph H.edges) (C : (sLineGraph H s).ConnectedComponent),
      IsJoinTree H J ∧ (∀ K, IsJoinTree H K → K = J) ∧
      euclideanDistortion (NativeMetric H s C) = 1 ∧ B < traceDiameterMax J s C := by
  obtain ⟨H, E, J, hJ, hUnique, _, _, hb⟩ := exists_forcedJoinPath (B + 3) s (by omega) hs
  let C := (sLineGraph H s).connectedComponentMk (E ⟨0, by omega⟩)
  refine ⟨H, J, C, hJ, hUnique, (hb C).2, ?_⟩
  rw [(hb C).1]
  omega

noncomputable def vertexDistanceValues {A V : Type*} [Fintype A] [DecidableEq V]
    (G : SimpleGraph A) (E : A → Finset V) (u v : V) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun p : A × A => u ∈ E p.1 ∧ v ∈ E p.2).image
    (fun p => G.dist p.1 p.2 + 1)

@[simp] theorem mem_vertexDistanceValues {A V : Type*} [Fintype A] [DecidableEq V]
    (G : SimpleGraph A) (E : A → Finset V) (u v : V) (k : ℕ) :
    k ∈ vertexDistanceValues G E u v ↔
      ∃ a b, u ∈ E a ∧ v ∈ E b ∧ G.dist a b + 1 = k := by
  classical
  simp only [vertexDistanceValues, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  aesop

/-- Section 2.2's minimum, with zero assigned to otherwise undefined pairs. -/
noncomputable def vertexDistance {A V : Type*} [Fintype A] [DecidableEq V]
    (G : SimpleGraph A) (E : A → Finset V) (u v : V) : ℕ := by
  classical
  exact if u = v then 0 else
    if h : (vertexDistanceValues G E u v).Nonempty then
      (vertexDistanceValues G E u v).min' h else 0

theorem vertexDistance_eq_of_min {A V : Type*} [Fintype A] [DecidableEq V]
    (G : SimpleGraph A) (E : A → Finset V) {u v : V} (huv : u ≠ v)
    (a b : A) (ha : u ∈ E a) (hb : v ∈ E b) (k : ℕ) (hk : G.dist a b + 1 = k)
    (hmin : ∀ a b, u ∈ E a → v ∈ E b → k ≤ G.dist a b + 1) :
    vertexDistance G E u v = k := by
  classical
  have hm : k ∈ vertexDistanceValues G E u v :=
    (mem_vertexDistanceValues G E u v k).mpr ⟨a, b, ha, hb, hk⟩
  have hn : (vertexDistanceValues G E u v).Nonempty := ⟨k, hm⟩
  rw [vertexDistance, if_neg huv, dif_pos hn]
  apply le_antisymm ((vertexDistanceValues G E u v).min'_le _ hm)
  apply Finset.le_min'
  intro j hj
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_vertexDistanceValues G E u v j).mp hj
  exact hmin a b ha hb

def vertexExampleEdge : Fin 3 → Finset (Fin 7) :=
  ![{0, 1, 2, 3}, {2, 3, 4, 5}, {1, 6, 4, 5}]

def vertexExampleHypergraph : FiniteHypergraph (Fin 7) :=
  ⟨Finset.univ.image vertexExampleEdge⟩

theorem vertexExampleEdge_injective : Function.Injective vertexExampleEdge := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

noncomputable def vertexExampleEquiv : Fin 3 ≃ vertexExampleHypergraph.edges := by
  refine Equiv.ofBijective (fun a => ⟨vertexExampleEdge a, by simp [vertexExampleHypergraph]⟩) ?_
  constructor
  · intro a b h
    exact vertexExampleEdge_injective (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
    exact ⟨a, Subtype.ext ha⟩

noncomputable def vertexExample_nativeIso :
    SimpleGraph.pathGraph 3 ≃g sLineGraph vertexExampleHypergraph 2 where
  toEquiv := vertexExampleEquiv
  map_rel_iff' := by
    intro a b
    change (vertexExampleEdge a ≠ vertexExampleEdge b ∧
      2 ≤ (vertexExampleEdge a ∩ vertexExampleEdge b).card) ↔ _
    fin_cases a <;> fin_cases b <;> decide

theorem vertexExample_native_connected : (sLineGraph vertexExampleHypergraph 2).Connected :=
  vertexExample_nativeIso.connected_iff.mp (SimpleGraph.isTree_pathGraph.mpr (by decide)).connected

theorem vertexExample_zero_mem (i : Fin 3) : (0 : Fin 7) ∈ vertexExampleEdge i ↔ i = 0 := by
  fin_cases i <;> decide

theorem vertexExample_six_mem (i : Fin 3) : (6 : Fin 7) ∈ vertexExampleEdge i ↔ i = 2 := by
  fin_cases i <;> decide

/-- Actual minimum values in one connected native 2-line metric: 3,1,1. -/
theorem vertexExample_distances :
    vertexDistance (sLineGraph vertexExampleHypergraph 2) Subtype.val (0 : Fin 7) 6 = 3 ∧
    vertexDistance (sLineGraph vertexExampleHypergraph 2) Subtype.val (0 : Fin 7) 1 = 1 ∧
    vertexDistance (sLineGraph vertexExampleHypergraph 2) Subtype.val (1 : Fin 7) 6 = 1 := by
  let G := sLineGraph vertexExampleHypergraph 2
  let e := vertexExampleEquiv
  have h0 (a : vertexExampleHypergraph.edges) (ha : (0 : Fin 7) ∈ a.val) : a = e 0 := by
    obtain ⟨i, rfl⟩ := e.surjective a
    have hi := (vertexExample_zero_mem i).mp ha
    exact congrArg e hi
  have h6 (a : vertexExampleHypergraph.edges) (ha : (6 : Fin 7) ∈ a.val) : a = e 2 := by
    obtain ⟨i, rfl⟩ := e.surjective a
    have hi := (vertexExample_six_mem i).mp ha
    exact congrArg e hi
  have hd : G.dist (e 0) (e 2) = 2 := by
    have hi := graphIso_dist_eq vertexExample_nativeIso
      (SimpleGraph.isTree_pathGraph.mpr (by decide)).connected (0 : Fin 3) 2
    have hp : (SimpleGraph.pathGraph 3).dist (0 : Fin 3) 2 = 2 := by
      simpa using pathGraph_end_dist 3 (by omega)
    exact hi.trans hp
  refine ⟨?_, ?_, ?_⟩
  · apply vertexDistance_eq_of_min G Subtype.val (by decide) (e 0) (e 2)
      (by change (0 : Fin 7) ∈ vertexExampleEdge 0; decide)
      (by change (6 : Fin 7) ∈ vertexExampleEdge 2; decide) 3 (by omega)
    intro a b ha hb
    rw [h0 a ha, h6 b hb, hd]
  · apply vertexDistance_eq_of_min G Subtype.val (by decide) (e 0) (e 0)
      (by change (0 : Fin 7) ∈ vertexExampleEdge 0; decide)
      (by change (1 : Fin 7) ∈ vertexExampleEdge 0; decide) 1 (by simp)
    intros; omega
  · apply vertexDistance_eq_of_min G Subtype.val (by decide) (e 2) (e 2)
      (by change (1 : Fin 7) ∈ vertexExampleEdge 2; decide)
      (by change (6 : Fin 7) ∈ vertexExampleEdge 2; decide) 1 (by simp)
    intros; omega

theorem vertexExample_triangle_failure :
    vertexDistance (sLineGraph vertexExampleHypergraph 2) Subtype.val (0 : Fin 7) 6 >
      vertexDistance (sLineGraph vertexExampleHypergraph 2) Subtype.val (0 : Fin 7) 1 +
      vertexDistance (sLineGraph vertexExampleHypergraph 2) Subtype.val (1 : Fin 7) 6 := by
  obtain ⟨h, h', h''⟩ := vertexExample_distances
  omega

end Thesis
