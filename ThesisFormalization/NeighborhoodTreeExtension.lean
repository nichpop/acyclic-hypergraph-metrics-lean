import ThesisFormalization.DuallyChordalNeighborhoods

/-! Adding the first vertex of a maximum-neighborhood ordering. -/

namespace Thesis

namespace RankedRoot

/-- Attach a new root and redirect selected parent edges to a root-level target. -/
noncomputable def extend {A : Type*} (D : RankedRoot A) (P : A → Prop)
    (y : Option A) (hy : ∀ a, y = some a → D.rank a = 0) : RankedRoot (Option A) := by
  classical
  exact {
    root := none
    parent := fun x => match x with
      | none => none
      | some a => if a = D.root then none else if P a then y else some (D.parent a)
    rank := fun x => match x with | none => 0 | some a => D.rank a + 1
    parent_lt := by
      intro x hx
      cases x with
      | none => exact (hx rfl).elim
      | some a =>
        dsimp
        split_ifs with ha hP
        · simp
        · cases y with
          | none => simp
          | some b =>
            have hb := hy b rfl
            have hl := D.rank_root_lt ha
            simp only
            omega
        · have hl := D.parent_lt a ha
          simp only
          omega }

theorem extend_connected_old {A : Type*} [Finite A] (D : RankedRoot A)
    (P : A → Prop) (y : Option A) (hy : ∀ a, y = some a → D.rank a = 0)
    (S : Set A) (hc : (D.graph.induce S).Connected)
    (hP : ∀ a ∈ S, a ≠ D.gate S hc → P a → y ∈ some '' S) :
    ((D.extend P y hy).graph.induce (some '' S)).Connected := by
  classical
  let g := D.gate S hc
  have hg : g ∈ S := D.gate_mem S hc
  apply (D.extend P y hy).connected_of_parent_closed (some '' S) (some g) ⟨g, hg, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Nat.add_le_add_right (D.gate_rank_le S hc ha) 1
  · rintro _ ⟨a, ha, rfl⟩ hne
    have hag : a ≠ g := fun he => hne (congrArg some he)
    have har : a ≠ D.root := by
      intro he
      have hl := D.gate_rank_lt S hc ha hag
      have hm := D.rank_root_le (D.gate S hc)
      rw [he] at hl
      omega
    change (if a = D.root then none else if P a then y else some (D.parent a)) ∈ some '' S
    rw [if_neg har]
    split_ifs with hp
    · exact hP a ha hag hp
    · exact ⟨D.parent a, D.gate_parent_mem S hc ha hag, rfl⟩

end RankedRoot

/-- The tree property used between the ordering and hypergraph constructions. -/
def HasNeighborhoodTree {A : Type*} (G : SimpleGraph A) : Prop :=
  ∃ T : SimpleGraph A, T.IsTree ∧ ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected

theorem HasNeighborhoodTree.map {A B : Type*} {G : SimpleGraph A} {K : SimpleGraph B}
    (h : HasNeighborhoodTree G) (φ : G ≃g K) : HasNeighborhoodTree K := by
  obtain ⟨T, ht, hc⟩ := h
  let ψ := SimpleGraph.Iso.comap φ.toEquiv.symm T
  refine ⟨T.comap φ.toEquiv.symm, ψ.isTree_iff.mpr ht, ?_⟩
  intro b
  have hb : Set.BijOn ψ {a | ClosedAdjacent K b a}
      {a | ClosedAdjacent G (φ.symm b) a} := by
    constructor
    · intro a ha
      exact (closedAdjacent_iso φ.symm b a).mpr ha
    constructor
    · exact fun _ _ _ _ he => ψ.injective he
    · intro a ha
      refine ⟨φ a, ?_, ?_⟩
      · change ClosedAdjacent K b (φ a)
        have hh := (closedAdjacent_iso φ (φ.symm b) a).mpr ha
        rw [φ.apply_symm_apply] at hh
        exact hh
      · exact φ.symm_apply_apply a
  exact (ψ.induce hb).connected_iff.mpr (hc (φ.symm b))

theorem closedAdjacent_comap {A B : Type*} (G : SimpleGraph B) (f : A → B)
    (hf : Function.Injective f) (a b : A) :
    ClosedAdjacent (G.comap f) a b ↔ ClosedAdjacent G (f a) (f b) := by
  simp only [ClosedAdjacent, SimpleGraph.comap_adj, hf.eq_iff]

/-- A maximum neighbor permits reinserting the first vertex, even across components. -/
theorem neighborhoodTree_extend {A : Type*} [Finite A] [Nonempty A]
    (G : SimpleGraph (Option A)) (y : Option A)
    (hm : IsMaximumNeighborOn G Set.univ none y)
    (hT : HasNeighborhoodTree (G.comap some)) : HasNeighborhoodTree G := by
  classical
  obtain ⟨T, ht, hc⟩ := hT
  let P : A → Prop := fun a => ClosedAdjacent G none (some a)
  let N : A → Set A := fun a => {b | ClosedAdjacent G (some a) (some b)}
  have hc' (a : A) : (T.induce (N a)).Connected := by
    have he : N a = {b | ClosedAdjacent (G.comap some) a b} := by
      ext b
      exact (closedAdjacent_comap G some (Option.some_injective A) a b).symm
    rw [he]
    exact hc a
  have dom (a b : A) (ha : P a) (hab : b ∈ N a) : ClosedAdjacent G y (some b) :=
    hm.2.2 (some a) (Set.mem_univ _) ha (some b) (Set.mem_univ _) hab
  cases y with
  | some r =>
    let D := treeRootData ht r
    have hd : D.graph = T := treeRootData_graph ht r
    have hcD (a : A) : (D.graph.induce (N a)).Connected := by rw [hd]; exact hc' a
    have hy : ∀ a, some r = some a → D.rank a = 0 := by
      intro a ha
      have he : r = a := Option.some.inj ha
      subst a
      exact SimpleGraph.dist_self
    let E := D.extend P (some r) hy
    have hyr : P r := hm.2.1
    refine ⟨E.graph, E.isTree, ?_⟩
    intro z
    cases z with
    | none =>
      apply E.connected_of_parent_closed _ none (Or.inl rfl)
      · intro b hb; cases b <;> simp [E, RankedRoot.extend]
      · intro b hb hne
        cases b with
        | none => exact (hne rfl).elim
        | some a =>
          change (if a = D.root then none else if P a then some r else some (D.parent a)) ∈ _
          split_ifs with har hP
          · exact Or.inl rfl
          · exact hyr
          · exact (hP hb).elim
    | some z =>
      by_cases hz : P z
      · have hr : D.root ∈ N z := (dom z z hz (Or.inl rfl)).symm
        apply E.connected_of_parent_closed _ none hz.symm
        · intro b hb; cases b <;> simp [E, RankedRoot.extend]
        · intro b hb hne
          cases b with
          | none => exact (hne rfl).elim
          | some a =>
            change (if a = D.root then none else if P a then some r else some (D.parent a)) ∈ _
            split_ifs with har hP
            · exact hz.symm
            · exact (dom a z hP hb.symm).symm
            · exact D.parent_mem_of_root_mem (N z) (hcD z) hr hb har
      · have he : {b | ClosedAdjacent G (some z) b} = some '' N z := by
          ext b
          cases b with
          | none => simp only [Set.mem_setOf_eq, Set.mem_image, Option.some_ne_none, and_false,
              exists_false, iff_false]; exact fun h => hz h.symm
          | some a => simp [N]
        rw [he]
        exact D.extend_connected_old P (some r) hy (N z) (hcD z)
          (fun a ha _ hp => ⟨r, (dom a z hp ha.symm).symm, rfl⟩)
  | none =>
    let r : A := Classical.choice inferInstance
    let D := treeRootData ht r
    have hd : D.graph = T := treeRootData_graph ht r
    have hcD (a : A) : (D.graph.induce (N a)).Connected := by rw [hd]; exact hc' a
    have hy : ∀ a : A, none = some a → D.rank a = 0 := by simp
    let E := D.extend P none hy
    refine ⟨E.graph, E.isTree, ?_⟩
    intro z
    cases z with
    | none =>
      apply E.connected_of_parent_closed _ none (Or.inl rfl)
      · intro b hb; cases b <;> simp [E, RankedRoot.extend]
      · intro b hb hne
        cases b with
        | none => exact (hne rfl).elim
        | some a =>
          change (if a = D.root then none else if P a then none else some (D.parent a)) ∈ _
          split_ifs with har hP
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact (hP hb).elim
    | some z =>
      by_cases hz : P z
      · apply E.connected_of_parent_closed _ none hz.symm
        · intro b hb; cases b <;> simp [E, RankedRoot.extend]
        · intro b hb hne
          cases b with
          | none => exact (hne rfl).elim
          | some a =>
            change (if a = D.root then none else if P a then none else some (D.parent a)) ∈ _
            split_ifs with har hP
            · exact hz.symm
            · exact hz.symm
            · exact (hP (dom z a hz hb)).elim
      · have he : {b | ClosedAdjacent G (some z) b} = some '' N z := by
          ext b
          cases b with
          | none => simp only [Set.mem_setOf_eq, Set.mem_image, Option.some_ne_none, and_false,
              exists_false, iff_false]; exact fun h => hz h.symm
          | some a => simp [N]
        rw [he]
        exact D.extend_connected_old P none hy (N z) (hcD z)
          (fun a ha _ hp => (hz (dom a z hp ha.symm)).elim)

end Thesis
