import ThesisFormalization.NeighborhoodTreeExtension

/-! Construct a neighborhood-compatible tree from an ordering by induction. -/

namespace Thesis

theorem IsMNOAt.tail {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h : IsMNOAt G (Equiv.refl _)) :
    IsMNOAt (G.comap Fin.succ) (Equiv.refl (Fin n)) := by
  intro i
  obtain ⟨j, hij, hm⟩ := h i.succ
  obtain hj | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ j
  · subst j
    have hi := i.isLt
    have hh : i.val + 1 ≤ 0 := hij
    omega
  · have hik : i ≤ k := by simpa using hij
    refine ⟨k, hik, ⟨⟨k, hik, rfl⟩, ?_, ?_⟩⟩
    · exact (closedAdjacent_comap G Fin.succ (Fin.succ_injective _) i k).mpr hm.2.1
    · rintro z ⟨l, hl, rfl⟩ hsz w ⟨m, hm', rfl⟩ hzw
      apply (closedAdjacent_comap G Fin.succ (Fin.succ_injective _) k m).mpr
      exact hm.2.2 l.succ ⟨l.succ, by simpa using hl, rfl⟩
        ((closedAdjacent_comap G Fin.succ (Fin.succ_injective _) i l).mp hsz)
        m.succ ⟨m.succ, by simpa using hm', rfl⟩
        ((closedAdjacent_comap G Fin.succ (Fin.succ_injective _) l m).mp hzw)

theorem neighborhoodTree_of_fin_mno : ∀ n, 0 < n → ∀ G : SimpleGraph (Fin n),
    IsMNOAt G (Equiv.refl _) → HasNeighborhoodTree G := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn G ho
    cases n with
    | zero =>
      let D : RankedRoot (Fin 1) := {
        root := 0, parent := fun _ => 0, rank := fun _ => 0
        parent_lt := by intro a ha; exact (ha (Subsingleton.elim _ _)).elim }
      refine ⟨D.graph, D.isTree, ?_⟩
      intro a
      apply D.connected_of_parent_closed _ a (Or.inl rfl)
      · intro b hb; exact le_refl _
      · intro b hb hne; exact (hne (Subsingleton.elim _ _)).elim
    | succ n =>
      have hold := ih (Nat.succ_pos _) (G.comap Fin.succ) ho.tail
      let e : Fin (n + 1 + 1) ≃ Option (Fin (n + 1)) := finSuccEquiv' 0
      let K := G.comap e.symm
      let φ : K ≃g G := SimpleGraph.Iso.comap e.symm G
      have he0 : e.symm none = 0 := finSuccEquiv'_symm_none 0
      have hes (a : Fin (n + 1)) : e.symm (some a) = a.succ := by
        simp [e, finSuccEquiv'_symm_some]
      have heK : K.comap some = G.comap Fin.succ := by
        ext a b
        change G.Adj (e.symm (some a)) (e.symm (some b)) ↔ G.Adj a.succ b.succ
        rw [hes, hes]
      obtain ⟨j, hj, hm⟩ := ho 0
      have huniv : {x | ∃ k : Fin (n + 1 + 1), 0 ≤ k ∧ (Equiv.refl _) k = x} = Set.univ := by
        ext a; simp
      rw [huniv] at hm
      have hmax : IsMaximumNeighborOn K Set.univ none (e j) := by
        have hh := hm.map φ.symm Set.univ
        have hu : φ.symm '' Set.univ = Set.univ := Set.image_univ_of_surjective φ.symm.surjective
        rw [hu] at hh
        change IsMaximumNeighborOn K Set.univ (e 0) (e j) at hh
        have hezero : e 0 = none := finSuccEquiv'_at 0
        rw [hezero] at hh
        exact hh
      exact (neighborhoodTree_extend K (e j) hmax (heK.symm ▸ hold)).map φ

theorem IsDuallyChordal.neighborhoodTree {A : Type*} [Fintype A] [Nonempty A]
    {G : SimpleGraph A} (h : IsDuallyChordal G) : HasNeighborhoodTree G := by
  obtain ⟨o, ho⟩ := h
  let K := G.comap o
  let φ : K ≃g G := SimpleGraph.Iso.comap o G
  have hk : IsMNOAt K (Equiv.refl _) := by
    have hh := IsMNOAt.map o (show IsMNOAt G o from ho) φ.symm
    have he : o.trans φ.symm.toEquiv = Equiv.refl _ := by
      apply Equiv.ext
      intro i
      change o.symm (o i) = i
      exact o.symm_apply_apply i
    simpa only [he] using hh
  exact (neighborhoodTree_of_fin_mno (Fintype.card A) Fintype.card_pos K hk).map φ

end Thesis
