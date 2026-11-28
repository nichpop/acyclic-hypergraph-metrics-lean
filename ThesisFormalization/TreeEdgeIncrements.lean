import ThesisFormalization.TreeHilbertEmbedding

/-! # Parent-edge updates of global color lengths and truncated potentials -/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

theorem colorHeads_parent_insert {v : A} (hv : v ≠ D.root) :
    D.colorHeads v = insert (D.pathColor v) (D.colorHeads (D.parent v)) := by
  classical
  rw [colorHeads, D.segmentHeads_of_ne hv, D.pathColor_of_ne hv]
  split_ifs with hh
  · exact (Finset.insert_eq_of_mem
      ((D.mem_colorHeads _ _).mpr (D.pathColor_mem_segmentHeads _))).symm
  · simp [colorHeads, Finset.union_comm]

theorem head_rank_le_last {v j : A} (hj : j ∈ D.colorHeads v) :
    D.rank j ≤ D.rank (D.pathColor v) :=
  D.fixed_ancestor_rank_le_top
    (D.segmentHead_ancestor ((D.mem_colorHeads _ _).mp hj))
    (D.segmentHead_color_fixed ((D.mem_colorHeads _ _).mp hj))

theorem colorLength_parent {v : A} (hv : v ≠ D.root) (c : A) :
    D.colorLength c v = D.colorLength c (D.parent v) +
      if c = D.pathColor v then 1 else 0 := by
  classical
  have hnot : v ∉ D.colorEdges c (D.parent v) :=
    fun h => D.not_mem_rootEdges_parent hv (Finset.mem_filter.mp h).1
  have he : D.colorEdges c v =
      if c = D.pathColor v then insert v (D.colorEdges c (D.parent v))
        else D.colorEdges c (D.parent v) := by
    by_cases hc : c = D.pathColor v
    · rw [ite_eq_left hc]
      subst c
      ext x
      simp only [colorEdges, D.rootEdges_parent hv, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hcol⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hcol⟩
      · rintro (rfl | ⟨hx, hcol⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr hx, hcol⟩
    · rw [ite_eq_right hc]
      ext x
      simp only [colorEdges, D.rootEdges_parent hv, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx | hx, hcol⟩
        · subst x; exact (hc hcol.symm).elim
        · exact ⟨hx, hcol⟩
      · rintro ⟨hx, hcol⟩; exact ⟨Or.inr hx, hcol⟩
  unfold colorLength
  rw [he]
  split_ifs <;> simp [Finset.card_insert_of_notMem hnot]

theorem colorLength_sum_parent {v : A} (hv : v ≠ D.root) (P : Finset A) :
    (∑ c ∈ P, D.colorLength c v) = (∑ c ∈ P, D.colorLength c (D.parent v)) +
      if D.pathColor v ∈ P then 1 else 0 := by
  classical
  simp only [D.colorLength_parent hv, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem colorLength_sum_filter_heads (v : A) (P : Finset A) :
    (∑ c ∈ P.filter (fun c => c ∈ D.colorHeads v), D.colorLength c v) =
      ∑ c ∈ P, D.colorLength c v := by
  classical
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc hcn
  have hh : c ∉ D.colorHeads v := by simpa [hc] using hcn
  exact D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using hh)

theorem tailLength_eq_univ (c v : A) : D.tailLength c v =
    ∑ j ∈ Finset.univ.filter (fun j => D.rank c ≤ D.rank j), D.colorLength j v := by
  have he : D.tailHeads c v =
      (Finset.univ.filter (fun j => D.rank c ≤ D.rank j)).filter
        (fun j => j ∈ D.colorHeads v) := by ext j; simp [tailHeads]; tauto
  rw [tailLength, he, D.colorLength_sum_filter_heads]

theorem prefixLength_eq_univ (c j v : A) : D.prefixLength c j v =
    ∑ k ∈ Finset.univ.filter (fun k => D.rank c ≤ D.rank k ∧ D.rank k ≤ D.rank j),
      D.colorLength k v := by
  have he : (D.tailHeads c v).filter (fun k => D.rank k ≤ D.rank j) =
      (Finset.univ.filter (fun k => D.rank c ≤ D.rank k ∧ D.rank k ≤ D.rank j)).filter
        (fun k => k ∈ D.colorHeads v) := by ext k; simp [tailHeads]; tauto
  rw [prefixLength, he, D.colorLength_sum_filter_heads]

theorem tailLength_parent {v : A} (hv : v ≠ D.root) (c : A) :
    D.tailLength c v = D.tailLength c (D.parent v) +
      if D.rank c ≤ D.rank (D.pathColor v) then 1 else 0 := by
  classical
  rw [D.tailLength_eq_univ, D.tailLength_eq_univ, D.colorLength_sum_parent hv]
  simp

theorem prefixLength_parent {v : A} (hv : v ≠ D.root) (c j : A) :
    D.prefixLength c j v = D.prefixLength c j (D.parent v) +
      if D.rank c ≤ D.rank (D.pathColor v) ∧ D.rank (D.pathColor v) ≤ D.rank j
        then 1 else 0 := by
  classical
  rw [D.prefixLength_eq_univ, D.prefixLength_eq_univ, D.colorLength_sum_parent hv]
  simp

theorem prefixLength_eq_tail_of_last {v t : A}
    (hlast : ∀ j ∈ D.colorHeads v, D.rank j ≤ D.rank t) (c : A) :
    D.prefixLength c t v = D.tailLength c v := by
  have he : (D.tailHeads c v).filter (fun j => D.rank j ≤ D.rank t) = D.tailHeads c v := by
    apply Finset.filter_true_of_mem
    intro j hj
    exact hlast j ((D.mem_tailHeads _ _ _).mp hj).1
  simp [prefixLength, tailLength, he]

theorem colorPotential_split_last {ε : ℝ} (hε : 0 ≤ ε) {v t : A}
    (hlast : ∀ j ∈ D.colorHeads v, D.rank j ≤ D.rank t) (c : A) :
    D.colorPotential ε c v =
      (∑ j ∈ (D.tailHeads c v).erase t,
        max 0 (D.colorLength j v - ε * D.prefixLength c j v)) +
      if D.rank c ≤ D.rank t then
        max 0 (D.colorLength t v - ε * D.tailLength c v) else 0 := by
  classical
  by_cases ht : t ∈ D.tailHeads c v
  · rw [ite_eq_left ((D.mem_tailHeads _ _ _).mp ht).2,
      ← D.prefixLength_eq_tail_of_last hlast c]
    exact (Finset.sum_erase_add _ _ ht).symm
  · have he : (D.tailHeads c v).erase t = D.tailHeads c v := Finset.erase_eq_of_notMem ht
    rw [he]
    have hz : (if D.rank c ≤ D.rank t then
        max 0 (D.colorLength t v - ε * D.tailLength c v) else 0) = 0 := by
      split_ifs with hct
      · have hth : t ∉ D.colorHeads v := fun hh => ht
          ((D.mem_tailHeads _ _ _).mpr ⟨hh, hct⟩)
        have hl := D.colorLength_eq_zero_of_not_head
          (by simpa only [D.mem_colorHeads] using hth)
        rw [hl, max_eq_left (by nlinarith [mul_nonneg hε (D.tailLength_nonneg c v)])]
      · rfl
    rw [hz, add_zero]
    rfl

theorem potential_parent_residual {ε : ℝ} {v : A} (hv : v ≠ D.root) (c : A) :
    (∑ j ∈ (D.tailHeads c v).erase (D.pathColor v),
      max 0 (D.colorLength j v - ε * D.prefixLength c j v)) =
    ∑ j ∈ (D.tailHeads c (D.parent v)).erase (D.pathColor v),
      max 0 (D.colorLength j (D.parent v) - ε * D.prefixLength c j (D.parent v)) := by
  classical
  have he : (D.tailHeads c v).erase (D.pathColor v) =
      (D.tailHeads c (D.parent v)).erase (D.pathColor v) := by
    ext j
    simp only [Finset.mem_erase, D.mem_tailHeads, D.colorHeads_parent_insert hv,
      Finset.mem_insert]
    tauto
  apply Finset.sum_congr he
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  have hjh := ((D.mem_tailHeads _ _ _).mp (Finset.mem_erase.mp hj).2).1
  have hjv : j ∈ D.colorHeads v := by
    rw [D.colorHeads_parent_insert hv]
    exact Finset.mem_insert_of_mem hjh
  have hlt : D.rank j < D.rank (D.pathColor v) := by
    have hle := D.head_rank_le_last hjv
    have hn : D.rank j ≠ D.rank (D.pathColor v) := fun heq =>
      hne (D.head_rank_injective hjv
        ((D.mem_colorHeads _ _).mpr (D.pathColor_mem_segmentHeads v)) heq)
    omega
  rw [D.colorLength_parent hv, ite_eq_right hne, add_zero, D.prefixLength_parent hv,
    ite_eq_right (by omega), add_zero]

theorem colorPotential_parent_difference {ε : ℝ} (hε : 0 ≤ ε)
    {v : A} (hv : v ≠ D.root) (c : A) :
    D.colorPotential ε c v - D.colorPotential ε c (D.parent v) =
      if D.rank c ≤ D.rank (D.pathColor v) then
        max 0 (D.colorLength (D.pathColor v) v - ε * D.tailLength c v) -
        max 0 (D.colorLength (D.pathColor v) (D.parent v) -
          ε * D.tailLength c (D.parent v)) else 0 := by
  have hvlast : ∀ j ∈ D.colorHeads v, D.rank j ≤ D.rank (D.pathColor v) :=
    fun _ hj => D.head_rank_le_last hj
  have hplast : ∀ j ∈ D.colorHeads (D.parent v), D.rank j ≤ D.rank (D.pathColor v) := by
    intro j hj
    apply hvlast
    rw [D.colorHeads_parent_insert hv]
    exact Finset.mem_insert_of_mem hj
  rw [D.colorPotential_split_last hε hvlast c, D.colorPotential_split_last hε hplast c,
    D.potential_parent_residual hv c]
  split_ifs <;> ring

theorem colorPotential_parent_increment {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {v : A} (hv : v ≠ D.root) (c : A) :
    0 ≤ D.colorPotential ε c v - D.colorPotential ε c (D.parent v) ∧
      D.colorPotential ε c v - D.colorPotential ε c (D.parent v) ≤ 1 := by
  rw [D.colorPotential_parent_difference hε hv]
  split_ifs with hc
  · rw [D.colorLength_parent hv, ite_eq_left rfl, D.tailLength_parent hv,
      ite_eq_left hc]
    have he : D.colorLength (D.pathColor v) (D.parent v) + 1 -
        ε * (D.tailLength c (D.parent v) + 1) =
        (D.colorLength (D.pathColor v) (D.parent v) -
          ε * D.tailLength c (D.parent v)) + (1 - ε) := by ring
    rw [he]
    have h := Thesis.positivePart_increment (x := D.colorLength (D.pathColor v) (D.parent v) -
      ε * D.tailLength c (D.parent v)) (show 0 ≤ 1 - ε by linarith)
    exact ⟨h.1, h.2.trans (by linarith)⟩
  · exact ⟨le_rfl, by norm_num⟩

theorem colorPotential_parent_eq_of_inactive {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {v : A} (hv : v ≠ D.root) (c : A)
    (hinactive : D.colorLength (D.pathColor v) v ≤ ε * D.tailLength c v) :
    D.colorPotential ε c v = D.colorPotential ε c (D.parent v) := by
  have hd := D.colorPotential_parent_difference hε hv c
  have hn := le_max_left 0 (D.colorLength (D.pathColor v) (D.parent v) -
    ε * D.tailLength c (D.parent v))
  rw [max_eq_left (by linarith)] at hd
  have hinc : D.colorPotential ε c v - D.colorPotential ε c (D.parent v) ≤ 0 := by
    rw [hd]
    split_ifs <;> linarith
  have hmono := (D.colorPotential_parent_increment hε hε₁ hv c).1
  linarith

end Thesis.RankedRoot
