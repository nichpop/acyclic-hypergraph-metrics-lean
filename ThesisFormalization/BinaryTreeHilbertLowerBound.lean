import ThesisFormalization.BinaryForkEnergy

/-! # The Hilbert distortion lower bound for complete binary trees

Finite fork averaging and dyadic path energy give a uniform depth bound.
The least-distortion argument applies to every feasible embedding and does
not assume the infimum is attained.
-/

namespace Thesis

/-- The former C4 interface, supplied below by the checked fork-averaging proof. -/
def BinaryTreeHilbertLowerBoundInput : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ h₀ : ℕ, 2 ≤ h₀ ∧
    ∀ h, h₀ ≤ h → b * Real.sqrt (Real.log (h : ℝ)) ≤
      euclideanDistortion (GraphMetric (binaryTree h) (binaryTree_isTree h).connected)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem binary_tree_scale_constraint {h k : ℕ} (f : Fin (binaryTreeSize h) → E)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hsep : ∀ u v, a * ((binaryTree h).dist u v : ℝ) ≤ ‖f u - f v‖)
    (hedge : ∀ u v, (binaryTree h).Adj u v → ‖f u - f v‖ ≤ L)
    (hh : 0 < h) (hscale : ∀ i < k, 4 * 2 ^ i ≤ h) :
    (k : ℝ) * a ^ 2 ≤ 8 * L ^ 2 := by
  classical
  let M : ℝ := Fintype.card (Fin h → Bool)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := Fin h → Bool)
  have hhreal : 0 < (h : ℝ) := by exact_mod_cast hh
  have hmass : 0 ≤ M * a ^ 2 := mul_nonneg hM.le (sq_nonneg a)
  have hupper : (∑ β : Fin h → Bool, ∑ i ∈ Finset.range k,
      ∑ p ∈ Finset.range (h + 1 - 2 * 2 ^ i),
        pathBendEnergy (binaryLeafImagePath f β) (2 ^ i) p) ≤ M * (h : ℝ) * L ^ 2 := by
    have hp (β : Fin h → Bool) :=
      (dyadic_path_energy_le (binaryLeafImagePath f β) h k).trans
        (binaryLeafPath_edge_energy f hL hedge β)
    simpa [M, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun β _ => hp β)
  have hlower (i : ℕ) (hi : i ∈ Finset.range k) :
      (h : ℝ) * M * a ^ 2 / 8 ≤
        ∑ p ∈ Finset.range (h + 1 - 2 * 2 ^ i),
          ∑ β : Fin h → Bool, pathBendEnergy (binaryLeafImagePath f β) (2 ^ i) p := by
    have hs := hscale i (Finset.mem_range.mp hi)
    have hcount : (h : ℝ) ≤ 2 * ((h + 1 - 2 * 2 ^ i : ℕ) : ℝ) := by
      exact_mod_cast (show h ≤ 2 * (h + 1 - 2 * 2 ^ i) by omega)
    have hp (p : ℕ) (hp : p ∈ Finset.range (h + 1 - 2 * 2 ^ i)) :=
      fork_average_energy_lower f ha hsep (r := 2 ^ i) (by positivity)
        (show p + 2 * 2 ^ i ≤ h by have := Finset.mem_range.mp hp; omega)
    have hsum := Finset.sum_le_sum hp
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hm := mul_le_mul_of_nonneg_right hcount hmass
    change ((h + 1 - 2 * 2 ^ i : ℕ) : ℝ) * (M * a ^ 2 / 4) ≤ _ at hsum
    nlinarith
  have hsum := Finset.sum_le_sum hlower
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : (∑ i ∈ Finset.range k, ∑ p ∈ Finset.range (h + 1 - 2 * 2 ^ i),
      ∑ β : Fin h → Bool, pathBendEnergy (binaryLeafImagePath f β) (2 ^ i) p) =
      ∑ β : Fin h → Bool, ∑ i ∈ Finset.range k,
        ∑ p ∈ Finset.range (h + 1 - 2 * 2 ^ i),
          pathBendEnergy (binaryLeafImagePath f β) (2 ^ i) p := by
    calc
      _ = ∑ i ∈ Finset.range k, ∑ β : Fin h → Bool,
          ∑ p ∈ Finset.range (h + 1 - 2 * 2 ^ i),
            pathBendEnergy (binaryLeafImagePath f β) (2 ^ i) p :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hswap] at hsum
  have hprod : 0 < (h : ℝ) * M := mul_pos hhreal hM
  apply (mul_le_mul_iff_of_pos_left hprod).mp
  nlinarith

theorem binary_lower_scale_count (h : ℕ) (hh : 4 ≤ h) :
    1 ≤ Nat.log 2 h - 1 ∧
      (∀ i < Nat.log 2 h - 1, 4 * 2 ^ i ≤ h) ∧
      Real.log (h : ℝ) ≤ 3 * ((Nat.log 2 h - 1 : ℕ) : ℝ) := by
  have hh0 : h ≠ 0 := by omega
  have hs : 2 ≤ Nat.log 2 h :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < (2 : ℕ)) hh0).mpr (by simpa using hh)
  have hk : 1 ≤ Nat.log 2 h - 1 := by omega
  refine ⟨hk, ?_, ?_⟩
  · intro i hi
    have hp := (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
      (show i + 2 ≤ Nat.log 2 h by omega)).trans (Nat.pow_log_le_self 2 hh0)
    have he : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; norm_num; omega
    simpa only [he] using hp
  · have hp := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) h
    have hpr : (h : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 h + 1) := by exact_mod_cast hp.le
    have hl := Real.log_le_log (show 0 < (h : ℝ) by exact_mod_cast (show 0 < h by omega)) hpr
    rw [Real.log_pow] at hl
    push_cast at hl
    have hm := mul_le_mul_of_nonneg_left real_log_two_bounds.2
      (show 0 ≤ (Nat.log 2 h : ℝ) + 1 by positivity)
    have he : (Nat.log 2 h : ℝ) = ((Nat.log 2 h - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show Nat.log 2 h = (Nat.log 2 h - 1) + 1 by omega)
    have hkr : (1 : ℝ) ≤ ((Nat.log 2 h - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    linarith

/-- Complete binary trees of depth at least four have distortion at least sqrt(log h)/8. -/
theorem binaryTree_distortion_depth_lower (h : ℕ) (hh : 4 ≤ h) :
    (1 / 8 : ℝ) * Real.sqrt (Real.log (h : ℝ)) ≤
      euclideanDistortion (GraphMetric (binaryTree h) (binaryTree_isTree h).connected) := by
  apply le_csInf (feasibleDistortions_nonempty _)
  rintro D ⟨hD, f, a, ha, hf⟩
  let g : Fin (binaryTreeSize h) → HilbertTarget :=
    fun v => f (⟨v⟩ : GraphMetric (binaryTree h) (binaryTree_isTree h).connected)
  have hD0 : 0 ≤ D := (show (0 : ℝ) ≤ 1 by norm_num).trans hD
  have hsep (u v : Fin (binaryTreeSize h)) :
      a * ((binaryTree h).dist u v : ℝ) ≤ ‖g u - g v‖ := by
    simpa only [GraphMetric.dist_eq, dist_eq_norm, g] using
      (hf (⟨u⟩ : GraphMetric (binaryTree h) (binaryTree_isTree h).connected) ⟨v⟩).1
  have hedge (u v : Fin (binaryTreeSize h)) (huv : (binaryTree h).Adj u v) :
      ‖g u - g v‖ ≤ D * a := by
    have hd := SimpleGraph.dist_eq_one_iff_adj.mpr huv
    simpa only [GraphMetric.dist_eq, hd, Nat.cast_one, mul_one, dist_eq_norm, g] using
      (hf (⟨u⟩ : GraphMetric (binaryTree h) (binaryTree_isTree h).connected) ⟨v⟩).2
  have hs := binary_lower_scale_count h hh
  have hc := binary_tree_scale_constraint g ha (mul_nonneg hD0 ha.le) hsep hedge
    (show 0 < h by omega) hs.2.1
  have hdiv : ((Nat.log 2 h - 1 : ℕ) : ℝ) ≤ 8 * D ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos ha)).mp
    nlinarith
  have hlog : Real.log (h : ℝ) ≤ 24 * D ^ 2 := by linarith [hs.2.2]
  have hlog0 : 0 ≤ Real.log (h : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))
  have hsq : ((1 / 8 : ℝ) * Real.sqrt (Real.log (h : ℝ))) ^ 2 ≤ D ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog0]
    nlinarith [sq_nonneg D]
  exact (sq_le_sq₀ (by positivity) hD0).mp hsq

/-- C4 with explicit constant 1/8 and depth threshold 4. -/
theorem binaryTreeHilbertLowerBoundInput : BinaryTreeHilbertLowerBoundInput :=
  ⟨1 / 8, by norm_num, 4, by norm_num, fun h hh => binaryTree_distortion_depth_lower h hh⟩

end Thesis
