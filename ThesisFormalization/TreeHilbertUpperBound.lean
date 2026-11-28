import ThesisFormalization.TreeEmbeddingLipschitz

/-! # The universal finite-tree Hilbert upper bound

The checked monotone embedding has distortion at most 64 sqrt(log(log n))
for n at least 256. Constants and threshold are independent of the tree,
root, vertex universe, and subsequent hypergraph realization.
-/

namespace Thesis

universe u

/-- The genuine, unregularized rate, used only above explicit size thresholds. -/
noncomputable def treeDistortionRate (n : ℕ) : ℝ :=
  Real.sqrt (Real.log (Real.log (n : ℝ)))

theorem treeDistortionRate_nonneg (n : ℕ) : 0 ≤ treeDistortionRate n :=
  Real.sqrt_nonneg _

/-- Quantitative tree bound with the same constant and threshold for every tree. -/
def TreeHilbertBound (c : ℝ) (N : ℕ) : Prop :=
  ∀ (A : Type u) [Fintype A] (T : SimpleGraph A) (hT : T.IsTree),
    N ≤ Nat.card A → euclideanDistortion (GraphMetric T hT.connected) ≤
      c * treeDistortionRate (Nat.card A)

/-- The former C3 interface, now supplied by the checked embedding. -/
def TreeHilbertEmbeddingInput : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ TreeHilbertBound.{u} c N

theorem real_log_two_bounds : (1 : ℝ) / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have hl := fraction_le_log_increment (a := 1) (b := 1) (by norm_num) (by norm_num)
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at hl hu
  exact ⟨hl, hu⟩

theorem treeEmbeddingLipschitzBound_log_le (n : ℕ) (hn : 256 ≤ n) :
    treeEmbeddingLipschitzBound (Nat.log 2 n + 1) ≤ 64 * treeDistortionRate n := by
  have htwo := real_log_two_bounds
  have h2pos : 0 < Real.log 2 := by linarith
  have h256 := Real.log_pow (2 : ℝ) 8
  have h4 := Real.log_pow (2 : ℝ) 2
  have h16 := Real.log_pow (2 : ℝ) 4
  norm_num at h256 h4 h16
  have hnreal : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 4 ≤ Real.log (n : ℝ) := by
    have hh := Real.log_le_log (show (0 : ℝ) < 256 by norm_num) hnreal
    linarith
  have hy : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have hh := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hx
    linarith
  have hk0 : 0 ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hk : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hh := Real.natLog_le_logb n 2
    rw [Real.logb] at hh
    have hm := (le_div_iff₀ h2pos).mp hh
    have hl := mul_le_mul_of_nonneg_left htwo.1 hk0
    nlinarith
  have harg : 4 * ((Nat.log 2 n : ℝ) + 2) ≤ 16 * Real.log (n : ℝ) := by
    linarith
  have hlog := Real.log_le_log (show 0 < 4 * ((Nat.log 2 n : ℝ) + 2) by positivity) harg
  rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by linarith : Real.log (n : ℝ) ≠ 0)] at hlog
  have henergy : 1 + 2 * Real.log (4 * ((Nat.log 2 n : ℝ) + 2)) ≤
      16 * Real.log (Real.log (n : ℝ)) := by
    linarith
  unfold treeEmbeddingLipschitzBound treeDistortionRate
  simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  calc
    16 * Real.sqrt (1 + 2 * Real.log (4 * ((Nat.log 2 n : ℝ) + 2))) ≤
        16 * Real.sqrt (16 * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (by norm_num)
    _ = 64 * Real.sqrt (Real.log (Real.log (n : ℝ))) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 16 by norm_num)]
      norm_num
      ring

/-- C3 with explicit universal constant 64 and size threshold 256. -/
theorem treeHilbertBound : TreeHilbertBound.{u} 64 256 := by
  intro A _ T hT hsize
  obtain ⟨r⟩ := hT.connected.nonempty
  have hn : 256 ≤ Fintype.card A := by simpa only [Nat.card_eq_fintype_card] using hsize
  have hu := (finite_tree_distortion_le_segment_bound hT r).trans
    (treeEmbeddingLipschitzBound_log_le (Fintype.card A) hn)
  simpa only [Nat.card_eq_fintype_card] using hu

theorem treeHilbertEmbeddingInput : TreeHilbertEmbeddingInput.{u} :=
  ⟨64, by norm_num, 256, by norm_num, treeHilbertBound⟩

theorem finite_tree_distortion_upper {A : Type u} [Fintype A]
    {T : SimpleGraph A} (hT : T.IsTree) (hn : 256 ≤ Nat.card A) :
    euclideanDistortion (GraphMetric T hT.connected) ≤ 64 * treeDistortionRate (Nat.card A) :=
  treeHilbertBound A T hT hn

end Thesis
