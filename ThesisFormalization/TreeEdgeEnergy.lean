import ThesisFormalization.TreeEdgeIncrements
import ThesisFormalization.OrderedHarmonicBounds

/-! # Logarithmic energy bound across a single tree edge -/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

theorem last_coordinate_formula {ε : ℝ} (hε₁ : ε ≤ 1) {v t : A}
    (hlast : ∀ j ∈ D.colorHeads v, D.rank j ≤ D.rank t) :
    D.treeCoordinates ε v t = Real.sqrt (1 - ε) * D.colorLength t v := by
  classical
  by_cases ht : t ∈ D.colorHeads v
  · have he : D.tailHeads t v = {t} := by
      ext j
      simp only [D.mem_tailHeads, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, htj⟩
        exact D.head_rank_injective hj ht (Nat.le_antisymm (hlast j hj) htj)
      · rintro rfl; exact ⟨ht, le_rfl⟩
    have hp : D.colorPotential ε t v = (1 - ε) * D.colorLength t v := by
      simp only [colorPotential, he, Finset.sum_singleton, D.prefixLength_self ht]
      have hn := mul_nonneg (show 0 ≤ 1 - ε by linarith) (D.colorLength_nonneg t v)
      rw [max_eq_right (by nlinarith)]
      ring
    have hs : D.treeCoordinates ε v t ^ 2 =
        (Real.sqrt (1 - ε) * D.colorLength t v) ^ 2 := by
      rw [D.treeCoordinates_sq, hp, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hn : 0 ≤ Real.sqrt (1 - ε) * D.colorLength t v :=
      mul_nonneg (Real.sqrt_nonneg _) (D.colorLength_nonneg t v)
    have hcoord : 0 ≤ D.treeCoordinates ε v t := Real.sqrt_nonneg _
    nlinarith
  · have hz := D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using ht)
    rw [D.treeCoordinates_eq_zero ht, hz, mul_zero]

theorem last_coordinate_parent_energy {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {v : A} (hv : v ≠ D.root) :
    (D.treeCoordinates ε v (D.pathColor v) -
      D.treeCoordinates ε (D.parent v) (D.pathColor v)) ^ 2 ≤ 1 := by
  have hvlast : ∀ j ∈ D.colorHeads v, D.rank j ≤ D.rank (D.pathColor v) :=
    fun _ hj => D.head_rank_le_last hj
  have hplast : ∀ j ∈ D.colorHeads (D.parent v), D.rank j ≤ D.rank (D.pathColor v) := by
    intro j hj
    apply hvlast
    rw [D.colorHeads_parent_insert hv]
    exact Finset.mem_insert_of_mem hj
  rw [D.last_coordinate_formula hε₁ hvlast, D.last_coordinate_formula hε₁ hplast,
    D.colorLength_parent hv, ite_eq_left rfl]
  have he : Real.sqrt (1 - ε) * (D.colorLength (D.pathColor v) (D.parent v) + 1) -
      Real.sqrt (1 - ε) * D.colorLength (D.pathColor v) (D.parent v) =
      Real.sqrt (1 - ε) := by ring
  rw [he, Real.sq_sqrt (by linarith)]
  linarith

theorem tailLength_ge_last {v c : A} (hc : c ∈ D.colorHeads v) :
    D.colorLength (D.pathColor v) v ≤ D.tailLength c v := by
  apply Finset.single_le_sum (fun j _ => D.colorLength_nonneg j v)
  exact (D.mem_tailHeads _ _ _).mpr
    ⟨(D.mem_colorHeads _ _).mpr (D.pathColor_mem_segmentHeads v), D.head_rank_le_last hc⟩

theorem last_colorLength_pos {v : A} (hv : v ≠ D.root) :
    0 < D.colorLength (D.pathColor v) v := by
  rw [D.colorLength_parent hv, ite_eq_left rfl]
  linarith [D.colorLength_nonneg (D.pathColor v) (D.parent v)]

theorem off_last_parent_energy {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hsmall : ε * D.segmentBudget ≤ 1 / 2) {v c : A} (hv : v ≠ D.root)
    (hc : c ∈ D.colorHeads v) (hne : c ≠ D.pathColor v) :
    (D.treeCoordinates ε v c - D.treeCoordinates ε (D.parent v) c) ^ 2 ≤
      2 * (D.colorLength c v / D.tailLength c v) := by
  have hd : D.colorLength c v = D.colorLength c (D.parent v) := by
    rw [D.colorLength_parent hv, ite_eq_right hne, add_zero]
  have hinc := D.colorPotential_parent_increment hε hε₁ hv c
  have hs := D.colorPotential_nonneg ε c (D.parent v)
  have hsq := Thesis.sqrt_product_increment_energy (D.colorLength_nonneg c v) hs
    (show D.colorPotential ε c (D.parent v) ≤ D.colorPotential ε c v by linarith)
  have hbound : (D.colorPotential ε c v - D.colorPotential ε c (D.parent v)) ^ 2 ≤ 1 :=
    by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hbound (D.colorLength_nonneg c v)
  have hhalf := D.colorPotential_half_lower hε hsmall c v
  have htail : 0 < D.tailLength c v :=
    (D.last_colorLength_pos hv).trans_le (D.tailLength_ge_last hc)
  have he : D.treeCoordinates ε v c - D.treeCoordinates ε (D.parent v) c =
      Real.sqrt (D.colorLength c v * D.colorPotential ε c v) -
      Real.sqrt (D.colorLength c v * D.colorPotential ε c (D.parent v)) := by
    simp only [treeCoordinates, hd]
  rw [← he] at hsq
  have hm := mul_le_mul_of_nonneg_right hhalf
    (sq_nonneg (D.treeCoordinates ε v c - D.treeCoordinates ε (D.parent v) c))
  rw [← mul_div_assoc, le_div_iff₀ htail]
  nlinarith

noncomputable def activeHeads (ε : ℝ) (v : A) : Finset A :=
  (D.colorHeads v).filter (fun c => c ≠ D.pathColor v ∧
    ε * D.tailLength c v < D.colorLength (D.pathColor v) v)

theorem active_harmonic_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {v : A} (hv : v ≠ D.root) :
    (∑ c ∈ D.activeHeads ε v, D.colorLength c v / D.tailLength c v) ≤
      Real.log (1 / ε) := by
  classical
  let P := D.activeHeads ε v
  let L := D.colorLength (D.pathColor v) v
  have hL : 0 < L := D.last_colorLength_pos hv
  have hsub : P ⊆ D.colorHeads v := Finset.filter_subset _ _
  have hinj : Set.InjOn D.rank (↑P : Set A) := fun c hc j hj he =>
    D.head_rank_injective (hsub hc) (hsub hj) he
  have hR : L ≤ L / ε := (le_div_iff₀ hε).mpr (by
    nlinarith [mul_nonneg (show 0 ≤ 1 - ε by linarith) hL.le])
  have hlower (c : A) (hc : c ∈ P) :
      L + (∑ j ∈ P, if D.rank c ≤ D.rank j then D.colorLength j v else 0) ≤
        D.tailLength c v := by
    have ht : D.pathColor v ∈ D.tailHeads c v := (D.mem_tailHeads _ _ _).mpr
      ⟨(D.mem_colorHeads _ _).mpr (D.pathColor_mem_segmentHeads v),
        D.head_rank_le_last (hsub hc)⟩
    have hs : P.filter (fun j => D.rank c ≤ D.rank j) ⊆
        (D.tailHeads c v).erase (D.pathColor v) := by
      intro j hj
      obtain ⟨hj, hle⟩ := Finset.mem_filter.mp hj
      have hjactive := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨hjactive.2.1,
        (D.mem_tailHeads _ _ _).mpr ⟨hjactive.1, hle⟩⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun j _ _ => D.colorLength_nonneg j v)
    rw [Finset.sum_filter] at hh
    have he := Finset.sum_erase_add (D.tailHeads c v) (fun j => D.colorLength j v) ht
    change (∑ j ∈ (D.tailHeads c v).erase (D.pathColor v), D.colorLength j v) + L =
      D.tailLength c v at he
    linarith
  have hupper (c : A) (hc : c ∈ P) : D.tailLength c v ≤ L / ε := by
    have hact := (Finset.mem_filter.mp hc).2.2
    exact (le_div_iff₀ hε).mpr (by nlinarith)
  have hh := Thesis.ordered_fraction_sum_le_log P D.rank (fun c => D.colorLength c v)
    (fun c => D.tailLength c v) hL hR (fun c _ => D.colorLength_nonneg c v)
    hinj hlower hupper
  have he : Real.log (L / ε) - Real.log L = Real.log (1 / ε) := by
    rw [Real.log_div hL.ne' hε.ne', Real.log_div (by norm_num) hε.ne', Real.log_one]
    ring
  exact he ▸ hh

theorem coordinateEnergy_parent_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hsmall : ε * D.segmentBudget ≤ 1 / 2) {v : A} (hv : v ≠ D.root) :
    D.coordinateEnergy ε v (D.parent v) ≤ 1 + 2 * Real.log (1 / ε) := by
  classical
  let t := D.pathColor v
  let e := fun c => (D.treeCoordinates ε v c - D.treeCoordinates ε (D.parent v) c) ^ 2
  have hpoint (c : A) : e c ≤ (if c = t then 1 else 0) +
      if c ∈ D.activeHeads ε v then 2 * (D.colorLength c v / D.tailLength c v) else 0 := by
    by_cases ht : c = t
    · subst c
      have hnot : t ∉ D.activeHeads ε v := by simp [activeHeads, t]
      simpa only [ite_eq_left rfl, ite_true, ite_eq_right hnot, add_zero, e, t] using
        D.last_coordinate_parent_energy hε.le hε₁ hv
    · rw [ite_eq_right ht, zero_add]
      by_cases hc : c ∈ D.activeHeads ε v
      · rw [ite_eq_left hc]
        exact D.off_last_parent_energy hε.le hε₁ hsmall hv (Finset.mem_filter.mp hc).1 ht
      · rw [ite_eq_right hc]
        have heq : D.treeCoordinates ε v c = D.treeCoordinates ε (D.parent v) c := by
          by_cases hch : c ∈ D.colorHeads v
          · have hinactive : D.colorLength (D.pathColor v) v ≤ ε * D.tailLength c v := by
              by_contra h
              exact hc (Finset.mem_filter.mpr ⟨hch, ht, lt_of_not_ge h⟩)
            have hp := D.colorPotential_parent_eq_of_inactive hε.le hε₁ hv c hinactive
            have hl : D.colorLength c v = D.colorLength c (D.parent v) := by
              rw [D.colorLength_parent hv, ite_eq_right ht, add_zero]
            simp only [treeCoordinates, hp, hl]
          · have hparent : c ∉ D.colorHeads (D.parent v) := by
              intro hh
              apply hch
              rw [D.colorHeads_parent_insert hv]
              exact Finset.mem_insert_of_mem hh
            rw [D.treeCoordinates_eq_zero hch, D.treeCoordinates_eq_zero hparent]
        simp [e, heq]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpoint c)
  have hs : D.coordinateEnergy ε v (D.parent v) ≤
      1 + 2 * ∑ c ∈ D.activeHeads ε v, D.colorLength c v / D.tailLength c v := by
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_mem_eq, ← Finset.mul_sum, coordinateEnergy, e] using hsum
  have hh := D.active_harmonic_bound hε hε₁ hv
  linarith

end Thesis.RankedRoot
