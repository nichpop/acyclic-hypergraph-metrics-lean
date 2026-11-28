import ThesisFormalization.TreeEmbeddingPotentials

/-! # Ordered-tail and fork estimates for the global tree embedding -/

namespace Thesis

theorem ordered_tail_energy_lower {ι : Type*} (P : Finset ι) (key : ι → ℕ)
    (w s : ι → ℝ) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hs : ∀ i ∈ P, (∑ j ∈ P, if key i ≤ key j then w j else 0) / 2 ≤ s i) :
    (∑ i ∈ P, w i) ^ 2 / 4 ≤ ∑ i ∈ P, w i * s i := by
  classical
  let H : ℝ := ∑ i ∈ P, ∑ j ∈ P, if key i ≤ key j then w i * w j else 0
  have hswap : (∑ i ∈ P, ∑ j ∈ P, if key j ≤ key i then w i * w j else 0) = H := by
    rw [Finset.sum_comm]
    dsimp [H]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring
  have hprod : (∑ i ∈ P, w i) ^ 2 = ∑ i ∈ P, ∑ j ∈ P, w i * w j := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hhalf : (∑ i ∈ P, w i) ^ 2 ≤ 2 * H := by
    rw [hprod]
    calc
      (∑ i ∈ P, ∑ j ∈ P, w i * w j) ≤
          ∑ i ∈ P, ∑ j ∈ P, ((if key i ≤ key j then w i * w j else 0) +
            (if key j ≤ key i then w i * w j else 0)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hp := mul_nonneg (hw i hi) (hw j hj)
        rcases le_total (key i) (key j) with hh | hh
        · rw [if_pos hh]; split_ifs <;> linarith
        · rw [if_pos hh]; split_ifs <;> linarith
      _ = H + H := by simp only [Finset.sum_add_distrib, hswap, H]
      _ = 2 * H := by ring
  have hH : H ≤ 2 * ∑ i ∈ P, w i * s i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have he : (∑ j ∈ P, if key i ≤ key j then w i * w j else 0) =
        w i * (∑ j ∈ P, if key i ≤ key j then w j else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp
    change (∑ j ∈ P, if key i ≤ key j then w i * w j else 0) ≤ 2 * (w i * s i)
    rw [he]
    have hm := mul_le_mul_of_nonneg_left (hs i hi) (hw i hi)
    nlinarith
  nlinarith

theorem sqrt_product_difference_sq_lower {a b s t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (a - b) * (s - t) ≤ (Real.sqrt (a * s) - Real.sqrt (b * t)) ^ 2 := by
  have he : (Real.sqrt a * Real.sqrt s - Real.sqrt b * Real.sqrt t) ^ 2 -
      ((Real.sqrt a) ^ 2 - (Real.sqrt b) ^ 2) *
        ((Real.sqrt s) ^ 2 - (Real.sqrt t) ^ 2) =
      (Real.sqrt a * Real.sqrt t - Real.sqrt b * Real.sqrt s) ^ 2 := by ring
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hs, Real.sq_sqrt ht] at he
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb]
  nlinarith [sq_nonneg (Real.sqrt a * Real.sqrt t - Real.sqrt b * Real.sqrt s)]

/-- A shared partial segment and two private branches control the fork distance. -/
theorem fork_distance_sq_le_energy {ε a b S T U V E : ℝ}
    (hε : ε ≤ 1 / 4) (hb : 0 ≤ b) (hab : b ≤ a)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hSl : (1 - ε) * a ≤ S) (hTu : T ≤ (1 - ε) * b + V)
    (hE : (Real.sqrt (a * S) - Real.sqrt (b * T)) ^ 2 + U ^ 2 / 4 + V ^ 2 / 4 ≤ E) :
    (a - b + U + V) ^ 2 ≤ 256 * E := by
  have ha := hb.trans hab
  have hdelta : 0 ≤ a - b := sub_nonneg.mpr hab
  have hq := sq_nonneg (Real.sqrt (a * S) - Real.sqrt (b * T))
  have hEn : 0 ≤ E := by nlinarith [sq_nonneg U, sq_nonneg V]
  have hthree : (a - b + U + V) ^ 2 ≤ 3 * ((a - b) ^ 2 + U ^ 2 + V ^ 2) := by
    nlinarith [sq_nonneg (a - b - U), sq_nonneg (U - V), sq_nonneg (V - (a - b))]
  by_cases hsmall : a - b ≤ 2 * V
  · have hsquare : (a - b) ^ 2 ≤ 4 * V ^ 2 := by nlinarith
    nlinarith [sq_nonneg U, sq_nonneg V]
  · have hm := mul_nonneg (show 0 ≤ 1 / 4 - ε by linarith) hdelta
    have hdiff : (a - b) / 4 ≤ S - T := by nlinarith
    have hp := mul_nonneg hdelta (show 0 ≤ S - T - (a - b) / 4 by linarith)
    have hqlo := sqrt_product_difference_sq_lower ha hb hS hT
    nlinarith

theorem treeTruncationParameter_le_quarter (m : ℕ) : treeTruncationParameter m ≤ 1 / 4 := by
  have hd : 0 < 4 * ((m : ℝ) + 1) := by positivity
  rw [treeTruncationParameter]
  apply (div_le_iff₀ hd).mpr
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  nlinarith

end Thesis
