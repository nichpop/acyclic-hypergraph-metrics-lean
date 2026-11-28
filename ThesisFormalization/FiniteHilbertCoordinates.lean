import ThesisFormalization.EuclideanDistortion

/-!
# Finite coordinates in the fixed Hilbert target

Embed arbitrary finite real coordinate families into `HilbertTarget`, preserving
their exact squared Euclidean distances. Squared estimates then certify the
positive-scale distortion bounds used by the tree-embedding construction.
-/

namespace Thesis

noncomputable def finiteHilbertVector {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    HilbertTarget := ∑ i, lp.single 2 (finiteMetricIndex ι i) (x i)

@[simp] theorem finiteHilbertVector_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (i : ι) : finiteHilbertVector x (finiteMetricIndex ι i) = x i := by
  classical
  simp only [finiteHilbertVector, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j hj hji
    exact lp.single_apply_ne _ _ _ ((finiteMetricIndex ι).injective.ne hji.symm)
  · simp

theorem finiteHilbertVector_injective {ι : Type*} [Fintype ι] :
    Function.Injective (finiteHilbertVector (ι := ι)) := by
  intro x y h
  funext i
  have hi := congrArg (fun z : HilbertTarget => z (finiteMetricIndex ι i)) h
  simpa only [finiteHilbertVector_apply] using hi

@[simp] theorem finiteHilbertVector_zero {ι : Type*} [Fintype ι] :
    finiteHilbertVector (fun _ : ι => 0) = 0 := by
  classical
  simp [finiteHilbertVector]

theorem finiteHilbertVector_add {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    finiteHilbertVector (fun i => x i + y i) = finiteHilbertVector x + finiteHilbertVector y := by
  classical
  simp only [finiteHilbertVector, lp.single_add, Finset.sum_add_distrib]

theorem finiteHilbertVector_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    finiteHilbertVector (fun i => x i - y i) = finiteHilbertVector x - finiteHilbertVector y := by
  classical
  simp only [finiteHilbertVector, lp.single_sub, Finset.sum_sub_distrib]

theorem finiteHilbertVector_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    finiteHilbertVector (fun i => c * x i) = c • finiteHilbertVector x := by
  classical
  simp only [finiteHilbertVector, ← smul_eq_mul, lp.single_smul, Finset.smul_sum]

theorem finiteHilbertVector_inner {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    inner ℝ (finiteHilbertVector x) (finiteHilbertVector y) = ∑ i, x i * y i := by
  classical
  change inner ℝ (∑ i, lp.single 2 (finiteMetricIndex ι i) (x i)) (finiteHilbertVector y) = _
  simp only [sum_inner, lp.inner_single_left, finiteHilbertVector_apply, Real.inner_apply, mul_comm]

theorem finiteHilbertVector_norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖finiteHilbertVector x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, finiteHilbertVector_inner]
  simp only [pow_two]

theorem finiteHilbertVector_dist_sq {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    dist (finiteHilbertVector x) (finiteHilbertVector y) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [dist_eq_norm, ← finiteHilbertVector_sub, finiteHilbertVector_norm_sq]

/-- Finite-dimensional Euclidean embeddings can use the project's fixed target. -/
noncomputable def finiteHilbertIsometry (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →ₗᵢ[ℝ] HilbertTarget where
  toFun x := finiteHilbertVector (fun i => x i)
  map_add' x y := by simpa only [PiLp.add_apply] using finiteHilbertVector_add (fun i => x i) (fun i => y i)
  map_smul' c x := by
    change finiteHilbertVector (fun i => c * x i) = c • finiteHilbertVector (fun i => x i)
    exact finiteHilbertVector_smul c (fun i => x i)
  norm_map' x := by
    change ‖finiteHilbertVector (fun i => x i)‖ = ‖x‖
    have hsq : ‖finiteHilbertVector (fun i => x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [finiteHilbertVector_norm_sq, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg (finiteHilbertVector (fun i => x i)), norm_nonneg x]

theorem distortionBounds_of_coordinate_sq_bounds {X ι : Type*} [MetricSpace X] [Fintype ι]
    (c : X → ι → ℝ) {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (h : ∀ x y, (a * dist x y) ^ 2 ≤ ∑ i, (c x i - c y i) ^ 2 ∧
      (∑ i, (c x i - c y i) ^ 2) ≤ (D * a * dist x y) ^ 2) :
    DistortionBounds (fun x => finiteHilbertVector (c x)) a D := by
  intro x y
  have hxy := h x y
  rw [← finiteHilbertVector_dist_sq] at hxy
  constructor
  · exact (sq_le_sq₀ (mul_nonneg ha.le dist_nonneg) dist_nonneg).mp hxy.1
  · exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hxy.2

/-- Convert lower and upper coordinate energies to a least-distortion bound. -/
theorem euclideanDistortion_le_of_coordinate_energies {X ι : Type*}
    [MetricSpace X] [Fintype ι] (c : X → ι → ℝ) {L U : ℝ}
    (hL : 0 < L) (hLU : L ≤ U)
    (h : ∀ x y, L * dist x y ^ 2 ≤ ∑ i, (c x i - c y i) ^ 2 ∧
      (∑ i, (c x i - c y i) ^ 2) ≤ U * dist x y ^ 2) :
    euclideanDistortion X ≤ Real.sqrt U / Real.sqrt L := by
  have hU : 0 < U := hL.trans_le hLU
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsU : 0 ≤ Real.sqrt U := Real.sqrt_nonneg U
  have hD : 1 ≤ Real.sqrt U / Real.sqrt L := by
    apply (le_div_iff₀ hsL).mpr
    simpa only [one_mul] using Real.sqrt_le_sqrt hLU
  apply euclideanDistortion_le
  refine ⟨hD, (fun x => finiteHilbertVector (c x)), Real.sqrt L, hsL, ?_⟩
  apply distortionBounds_of_coordinate_sq_bounds c hsL (div_nonneg hsU hsL.le)
  intro x y
  have hxy := h x y
  rw [div_mul_cancel₀ _ hsL.ne']
  simpa only [mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hU.le] using hxy

end Thesis
