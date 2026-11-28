import ThesisFormalization.DuallyChordalNeighborhoods

/-! Closed neighborhoods of an ordinary line graph are join-tree subtrees. -/

namespace Thesis

theorem closedAdjacent_line_iff {V : Type*} [DecidableEq V]
    (H : FiniteHypergraph V) (e f : H.edges) :
    ClosedAdjacent (sLineGraph H 1) e f ↔ e = f ∨ (e.val ∩ f.val).Nonempty := by
  constructor
  · rintro (he | hadj)
    · exact Or.inl he
    · exact Or.inr (Finset.card_pos.mp hadj.2)
  · rintro (he | hi)
    · exact Or.inl he
    · by_cases he : e = f
      · exact Or.inl he
      · exact Or.inr ⟨fun hv => he (Subtype.ext hv), Finset.card_pos.mpr hi⟩

theorem IsJoinTree.neighborhood_connected {V : Type*} [DecidableEq V]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J)
    (e : H.edges) : (J.induce {f | ClosedAdjacent (sLineGraph H 1) e f}).Connected := by
  let S : Set H.edges := {f | ClosedAdjacent (sLineGraph H 1) e f}
  have he : e ∈ S := Or.inl rfl
  have hr (f : H.edges) (hf : f ∈ S) :
      (J.induce S).Reachable ⟨f, hf⟩ ⟨e, he⟩ := by
    rcases (closedAdjacent_line_iff H e f).mp hf with hef | hi
    · subst f; exact SimpleGraph.Reachable.refl _
    · obtain ⟨x, hx⟩ := hi
      obtain ⟨hxe, hxf⟩ := Finset.mem_inter.mp hx
      apply (tree_induce_reachable_iff hJ.1 S hf he).mpr
      intro p hp w hw
      have hxw := (isJoinTree_iff_paths H J).mp hJ |>.2 x f e hxf hxe p hp w hw
      exact (closedAdjacent_line_iff H e w).mpr
        (Or.inr ⟨x, Finset.mem_inter.mpr ⟨hxe, hxw⟩⟩)
  letI : Nonempty S := ⟨⟨e, he⟩⟩
  exact ⟨fun f g => (hr f.val f.property).trans (hr g.val g.property).symm⟩

theorem IsJoinTree.lineGraph_duallyChordal {V : Type*} [DecidableEq V]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J) :
    IsDuallyChordal (sLineGraph H 1) := by
  obtain ⟨e⟩ := hJ.1.connected.nonempty
  apply isDuallyChordal_of_neighborhood_subtrees (sLineGraph H 1) (treeRootData hJ.1 e)
  simpa only [treeRootData_graph] using hJ.neighborhood_connected

theorem IsLineRealizable.duallyChordal {A : Type*} [Fintype A]
    {G : SimpleGraph A} (h : IsLineRealizable G 1) : IsDuallyChordal G := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA =>
    exact (ordinaryLineCharacterization_of_isEmpty G).mpr h
  | inr hA =>
    obtain ⟨W, hfin, d, K, J, hJ, ⟨φ⟩⟩ := h.exists_joinTree
    exact hJ.lineGraph_duallyChordal.map φ.symm

end Thesis
