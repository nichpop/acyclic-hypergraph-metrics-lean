import ThesisFormalization.EuclideanDistortion

/-! # Dyadic second-difference energy on Hilbert-valued paths

The parallelogram identity telescopes across all dyadic interval lengths.
This is the geometric path estimate used in the binary-tree lower bound.
-/

namespace Thesis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def secondDifference (a b c : E) : E := a - b + (c - b)

theorem secondDifference_parallelogram (a b c : E) :
    ‖secondDifference a b c‖ ^ 2 + ‖a - c‖ ^ 2 =
      2 * (‖a - b‖ ^ 2 + ‖c - b‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ (a - b) (c - b)
  have he : (a - b) - (c - b) = a - c := by abel
  simpa only [he, secondDifference] using h

theorem norm_sub_sq_le_two (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ a b
  nlinarith [sq_nonneg ‖a + b‖]

theorem fork_secondDifference_lower (a b c d : E) :
    ‖c - d‖ ^ 2 ≤
      2 * (‖secondDifference a b c‖ ^ 2 + ‖secondDifference a b d‖ ^ 2) := by
  have he : secondDifference a b c - secondDifference a b d = c - d := by
    unfold secondDifference
    abel
  simpa only [he] using norm_sub_sq_le_two (secondDifference a b c) (secondDifference a b d)

noncomputable def pathChordEnergy (x : ℕ → E) (r p : ℕ) : ℝ :=
  ‖x (p + r) - x p‖ ^ 2 / (r : ℝ) ^ 2

noncomputable def pathBendEnergy (x : ℕ → E) (r p : ℕ) : ℝ :=
  ‖secondDifference (x p) (x (p + r)) (x (p + 2 * r))‖ ^ 2 / (2 * (r : ℝ)) ^ 2

noncomputable def chordEnergySum (x : ℕ → E) (n r : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1 - r), pathChordEnergy x r p

noncomputable def bendEnergySum (x : ℕ → E) (n r : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1 - 2 * r), pathBendEnergy x r p

theorem pathChordEnergy_nonneg (x : ℕ → E) (r p : ℕ) : 0 ≤ pathChordEnergy x r p := by
  unfold pathChordEnergy
  positivity

theorem pathBendEnergy_nonneg (x : ℕ → E) (r p : ℕ) : 0 ≤ pathBendEnergy x r p := by
  unfold pathBendEnergy
  positivity

theorem chordEnergySum_nonneg (x : ℕ → E) (n r : ℕ) : 0 ≤ chordEnergySum x n r :=
  Finset.sum_nonneg (fun p _ => pathChordEnergy_nonneg x r p)

theorem bendEnergySum_nonneg (x : ℕ → E) (n r : ℕ) : 0 ≤ bendEnergySum x n r :=
  Finset.sum_nonneg (fun p _ => pathBendEnergy_nonneg x r p)

theorem path_energy_split (x : ℕ → E) (r p : ℕ) (hr : 0 < r) :
    pathBendEnergy x r p + pathChordEnergy x (2 * r) p =
      (pathChordEnergy x r p + pathChordEnergy x r (p + r)) / 2 := by
  have h := secondDifference_parallelogram (x p) (x (p + r)) (x (p + 2 * r))
  have he : p + r + r = p + 2 * r := by omega
  simp only [pathBendEnergy, pathChordEnergy, Nat.cast_mul, Nat.cast_ofNat, he]
  rw [norm_sub_rev (x (p + 2 * r)) (x p)]
  rw [norm_sub_rev (x (p + r)) (x p)]
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  nlinarith

theorem bend_add_chord_le (x : ℕ → E) (n r : ℕ) (hr : 0 < r) :
    bendEnergySum x n r + chordEnergySum x n (2 * r) ≤ chordEnergySum x n r := by
  classical
  have hsplit : bendEnergySum x n r + chordEnergySum x n (2 * r) =
      ((∑ p ∈ Finset.range (n + 1 - 2 * r), pathChordEnergy x r p) +
        ∑ p ∈ Finset.range (n + 1 - 2 * r), pathChordEnergy x r (p + r)) / 2 := by
    simp only [bendEnergySum, chordEnergySum, ← Finset.sum_add_distrib]
    simp_rw [path_energy_split x r _ hr]
    rw [Finset.sum_div]
  have hfirst : (∑ p ∈ Finset.range (n + 1 - 2 * r), pathChordEnergy x r p) ≤
      chordEnergySum x n r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_mono; omega
    · intro p _ _; exact pathChordEnergy_nonneg x r p
  have hsecond : (∑ p ∈ Finset.range (n + 1 - 2 * r), pathChordEnergy x r (p + r)) ≤
      chordEnergySum x n r := by
    have he : (∑ p ∈ Finset.range (n + 1 - 2 * r), pathChordEnergy x r (p + r)) =
        ∑ p ∈ (Finset.range (n + 1 - 2 * r)).image (fun p => p + r), pathChordEnergy x r p := by
      rw [Finset.sum_image]
      intro a ha b hb heq
      exact Nat.add_right_cancel heq
    rw [he]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_range] at hq ⊢
      omega
    · intro p _ _; exact pathChordEnergy_nonneg x r p
  rw [hsplit]
  linarith

/-- The nonnegative terminal chord energy makes the dyadic sum telescope. -/
theorem dyadic_path_energy_with_remainder (x : ℕ → E) (n k : ℕ) :
    (∑ i ∈ Finset.range k, bendEnergySum x n (2 ^ i)) +
      chordEnergySum x n (2 ^ k) ≤ chordEnergySum x n 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := bend_add_chord_le x n (2 ^ k) (by positivity)
    rw [Nat.mul_comm 2 (2 ^ k)] at h
    linarith

theorem dyadic_path_energy_le (x : ℕ → E) (n k : ℕ) :
    (∑ i ∈ Finset.range k, ∑ p ∈ Finset.range (n + 1 - 2 * 2 ^ i),
      pathBendEnergy x (2 ^ i) p) ≤ ∑ p ∈ Finset.range n, ‖x (p + 1) - x p‖ ^ 2 := by
  have h := dyadic_path_energy_with_remainder x n k
  have hn := chordEnergySum_nonneg x n (2 ^ k)
  have he : chordEnergySum x n 1 = ∑ p ∈ Finset.range n, ‖x (p + 1) - x p‖ ^ 2 := by
    simp [chordEnergySum, pathChordEnergy]
  rw [he] at h
  change (∑ i ∈ Finset.range k, bendEnergySum x n (2 ^ i)) ≤ _
  linarith

end Thesis
