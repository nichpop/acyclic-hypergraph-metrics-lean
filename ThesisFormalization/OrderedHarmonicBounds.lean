import ThesisFormalization.TreeEmbeddingPotentials

/-! # Weighted harmonic sums over finite ordered color sets -/

namespace Thesis

theorem ordered_harmonic_sum_le_log {ι : Type*} (P : Finset ι) (key : ι → ℕ)
    (w : ι → ℝ) {base : ℝ} (hb : 0 < base)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hinj : Set.InjOn key (↑P : Set ι)) :
    (∑ i ∈ P, w i / (base + ∑ j ∈ P, if key i ≤ key j then w j else 0)) ≤
      Real.log (base + ∑ i ∈ P, w i) - Real.log base := by
  classical
  induction P using Finset.strongInductionOn with | _ P ih
  by_cases hP : P.Nonempty
  · obtain ⟨a, ha, hmin⟩ := P.exists_min_image key hP
    let Q := P.erase a
    have hQ : Q ⊂ P := Finset.erase_ssubset ha
    have hsub : Q ⊆ P := Finset.erase_subset _ _
    have hwQ : ∀ i ∈ Q, 0 ≤ w i := fun i hi => hw i (hsub hi)
    have hinjQ : Set.InjOn key (↑Q : Set ι) :=
      fun i hi j hj he => hinj (hsub hi) (hsub hj) he
    have ht := ih Q hQ hwQ hinjQ
    have hsum : (∑ i ∈ P, w i) = (∑ i ∈ Q, w i) + w a :=
      (Finset.sum_erase_add _ _ ha).symm
    have htail : (∑ j ∈ P, if key a ≤ key j then w j else 0) = ∑ j ∈ P, w j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_left (hmin j hj)
    have hrest (i : ι) (hi : i ∈ Q) :
        (∑ j ∈ P, if key i ≤ key j then w j else 0) =
          ∑ j ∈ Q, if key i ≤ key j then w j else 0 := by
      have hne : i ≠ a := (Finset.mem_erase.mp hi).1
      have hlt : key a < key i := by
        have hl := hmin i (hsub hi)
        have hn : key a ≠ key i := fun he => hne (hinj (hsub hi) ha he.symm)
        omega
      rw [← Finset.sum_erase_add _ _ ha, ite_eq_right (by omega), add_zero]
    have hleft : (∑ i ∈ P, w i / (base + ∑ j ∈ P, if key i ≤ key j then w j else 0)) =
        (∑ i ∈ Q, w i / (base + ∑ j ∈ Q, if key i ≤ key j then w j else 0)) +
          w a / (base + (∑ i ∈ Q, w i) + w a) := by
      rw [← Finset.sum_erase_add _ _ ha, htail, hsum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hrest i hi]
      · congr 1; ring
    have hmass : 0 ≤ ∑ i ∈ Q, w i := Finset.sum_nonneg hwQ
    have hfrac := fraction_le_log_increment (hw a ha)
      (show 0 < base + ∑ i ∈ Q, w i by linarith)
    rw [hleft, hsum]
    have he : base + ((∑ i ∈ Q, w i) + w a) = base + (∑ i ∈ Q, w i) + w a := by ring
    rw [he]
    linarith
  · have he : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    subst P
    simp

theorem ordered_fraction_sum_le_log {ι : Type*} (P : Finset ι) (key : ι → ℕ)
    (w denominator : ι → ℝ) {base R : ℝ} (hb : 0 < base) (hR : base ≤ R)
    (hw : ∀ i ∈ P, 0 ≤ w i) (hinj : Set.InjOn key (↑P : Set ι))
    (hlower : ∀ i ∈ P, base + (∑ j ∈ P, if key i ≤ key j then w j else 0) ≤ denominator i)
    (hupper : ∀ i ∈ P, denominator i ≤ R) :
    (∑ i ∈ P, w i / denominator i) ≤ Real.log R - Real.log base := by
  classical
  have hmass : base + (∑ i ∈ P, w i) ≤ R := by
    by_cases hP : P.Nonempty
    · obtain ⟨a, ha, hmin⟩ := P.exists_min_image key hP
      have he : (∑ j ∈ P, if key a ≤ key j then w j else 0) = ∑ j ∈ P, w j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_left (hmin j hj)
      have h := (hlower a ha).trans (hupper a ha)
      simpa only [he] using h
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hP] using hR
  have hpoint (i : ι) (hi : i ∈ P) : w i / denominator i ≤
      w i / (base + ∑ j ∈ P, if key i ≤ key j then w j else 0) := by
    have hn : 0 ≤ ∑ j ∈ P, if key i ≤ key j then w j else 0 := by
      apply Finset.sum_nonneg
      intro j hj
      split_ifs <;> first | exact hw j hj | exact le_rfl
    exact div_le_div_of_nonneg_left (hw i hi) (by linarith) (hlower i hi)
  have ht := ordered_harmonic_sum_le_log P key w hb hw hinj
  have hn : 0 ≤ ∑ i ∈ P, w i := Finset.sum_nonneg hw
  have hl := Real.log_le_log (show 0 < base + ∑ i ∈ P, w i by linarith) hmass
  exact (Finset.sum_le_sum hpoint).trans (ht.trans (by linarith))

end Thesis
