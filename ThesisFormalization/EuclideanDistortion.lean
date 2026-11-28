import Mathlib
import ThesisFormalization.NativeMetric

/-!
# Euclidean distortion of finite metric spaces

The target is the real Hilbert space l2(N). Bounds carry a positive scale;
the infimum is never assumed to be attained. Distortion is one on subsingletons.
-/

namespace Thesis

abbrev HilbertTarget := lp (fun _ : ℕ => ℝ) 2

/-- Bounds with distortion D and positive scale a (positivity supplied separately). -/
def DistortionBounds {X : Type*} [MetricSpace X] (f : X → HilbertTarget) (a D : ℝ) : Prop :=
  ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * a * dist x y

/-- Feasible distortion values; the lower bound fixes the subsingleton convention. -/
def HasEuclideanDistortion (X : Type*) [MetricSpace X] (D : ℝ) : Prop :=
  1 ≤ D ∧ ∃ (f : X → HilbertTarget) (a : ℝ), 0 < a ∧ DistortionBounds f a D

/-- Least feasible Euclidean distortion. All uses below establish nonemptiness. -/
noncomputable def euclideanDistortion (X : Type*) [MetricSpace X] : ℝ :=
  sInf {D : ℝ | HasEuclideanDistortion X D}

theorem distortionBounds_injective {X : Type*} [MetricSpace X]
    {f : X → HilbertTarget} {a D : ℝ} (ha : 0 < a) (h : DistortionBounds f a D) :
    Function.Injective f := by
  intro x y hxy
  apply dist_eq_zero.mp
  have hl := (h x y).1
  rw [hxy, dist_self] at hl
  nlinarith [(dist_nonneg : 0 ≤ dist x y)]

/-- On a nontrivial space, the bounds themselves force D at least one. -/
theorem distortionBounds_one_le {X : Type*} [MetricSpace X] [Nontrivial X]
    {f : X → HilbertTarget} {a D : ℝ} (ha : 0 < a) (h : DistortionBounds f a D) : 1 ≤ D := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd : 0 < a * dist x y := mul_pos ha (dist_pos.mpr hxy)
  have hl := (h x y).1
  have hu := (h x y).2
  nlinarith

/-- Finite metric spaces give uniform two-sided bounds for any injective map. -/
theorem finite_injective_metric_bounds {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Finite X] (f : X → Y) (hinj : Function.Injective f) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ b * dist x y := by
  classical
  by_cases hX : Nonempty X
  · letI := hX
    letI := Fintype.ofFinite X
    let r : X × X → ℝ := fun p => if p.1 = p.2 then 1 else
      dist (f p.1) (f p.2) / dist p.1 p.2
    let R := Finset.univ.image r
    have hR : R.Nonempty := Finset.univ_nonempty.image r
    have hpos : ∀ z ∈ R, 0 < z := by
      intro z hz
      obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hz
      by_cases hxy : x = y
      · simp [r, hxy]
      · simpa [r, hxy] using div_pos (dist_pos.mpr (hinj.ne hxy)) (dist_pos.mpr hxy)
    refine ⟨R.min' hR, R.max' hR, hpos _ (R.min'_mem hR), R.min'_le_max' hR, ?_⟩
    intro x y
    by_cases hxy : x = y
    · subst y; simp
    · have hd : 0 < dist x y := dist_pos.mpr hxy
      have hm : r (x, y) ∈ R := Finset.mem_image_of_mem r (Finset.mem_univ _)
      have hl := R.min'_le _ hm
      have hu := R.le_max' _ hm
      simp only [r, if_neg hxy] at hl hu
      exact ⟨(le_div_iff₀ hd).mp hl, (div_le_iff₀ hd).mp hu⟩
  · letI : IsEmpty X := not_nonempty_iff.mp hX
    exact ⟨1, 1, by norm_num, le_rfl, fun x => isEmptyElim x⟩

/-- A canonical finite index map, used only for existence constructions. -/
noncomputable def finiteMetricIndex (X : Type*) [Finite X] : X ↪ ℕ := by
  classical
  letI := Fintype.ofFinite X
  exact ⟨fun x => (Fintype.equivFin X x).val,
    fun x y h => (Fintype.equivFin X).injective (Fin.ext h)⟩

/-- The feasible distortion family is nonempty for every finite metric space. -/
theorem feasibleDistortions_nonempty (X : Type*) [MetricSpace X] [Finite X] :
    {D : ℝ | HasEuclideanDistortion X D}.Nonempty := by
  let f : X → HilbertTarget := fun x => lp.single 2 0 (finiteMetricIndex X x : ℝ)
  have hinj : Function.Injective f := by
    intro x y h
    have hi := congrArg (fun z : HilbertTarget => z 0) h
    have he : (finiteMetricIndex X x : ℝ) = (finiteMetricIndex X y : ℝ) := by
      simpa only [f, lp.single_apply_self] using hi
    apply (finiteMetricIndex X).injective
    exact_mod_cast he
  obtain ⟨a, b, ha, hab, h⟩ := finite_injective_metric_bounds f hinj
  refine ⟨b / a, ⟨(le_div_iff₀ ha).mpr (by simpa using hab), f, a, ha, ?_⟩⟩
  intro x y
  simpa only [div_mul_cancel₀ b ha.ne'] using h x y

theorem feasibleDistortions_bddBelow (X : Type*) [MetricSpace X] :
    BddBelow {D : ℝ | HasEuclideanDistortion X D} := ⟨1, fun _ h => h.1⟩

theorem euclideanDistortion_one_le (X : Type*) [MetricSpace X] [Finite X] :
    1 ≤ euclideanDistortion X :=
  le_csInf (feasibleDistortions_nonempty X) (fun _ h => h.1)

theorem euclideanDistortion_le {X : Type*} [MetricSpace X] {D : ℝ}
    (h : HasEuclideanDistortion X D) : euclideanDistortion X ≤ D :=
  csInf_le (feasibleDistortions_bddBelow X) h

/-- Pull back an embedding to an isometric subspace. -/
theorem hasEuclideanDistortion_comp_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (i : X → Y) (hi : Isometry i) {D : ℝ} (h : HasEuclideanDistortion Y D) :
    HasEuclideanDistortion X D := by
  obtain ⟨hD, f, a, ha, hb⟩ := h
  refine ⟨hD, f ∘ i, a, ha, ?_⟩
  intro x y
  simpa only [Function.comp_apply, hi.dist_eq] using hb (i x) (i y)

/-- Least distortion cannot increase on isometric subspaces. -/
theorem euclideanDistortion_mono_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Finite X] [Finite Y] (i : X → Y) (hi : Isometry i) :
    euclideanDistortion X ≤ euclideanDistortion Y := by
  apply le_csInf (feasibleDistortions_nonempty Y)
  intro D hD
  exact euclideanDistortion_le (hasEuclideanDistortion_comp_isometry i hi hD)

theorem euclideanDistortion_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Finite X] [Finite Y] (i : X ≃ᵢ Y) : euclideanDistortion X = euclideanDistortion Y :=
  le_antisymm (euclideanDistortion_mono_isometry i i.isometry)
    (euclideanDistortion_mono_isometry i.symm i.symm.isometry)

/-- Target rescaling changes the scale factor but preserves distortion. -/
theorem distortionBounds_smul {X : Type*} [MetricSpace X] {f : X → HilbertTarget}
    {a D : ℝ} (h : DistortionBounds f a D) (r : ℝ) :
    DistortionBounds (fun x => r • f x) (|r| * a) D := by
  intro x y
  have hd : dist (r • f x) (r • f y) = |r| * dist (f x) (f y) := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [hd]
  constructor
  · simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h x y).1 (abs_nonneg r)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left (h x y).2 (abs_nonneg r)

theorem distortionBounds_rescaling_iff {X : Type*} [MetricSpace X] (f : X → HilbertTarget)
    (D r : ℝ) (hr : r ≠ 0) :
    (∃ a > 0, DistortionBounds (fun x => r • f x) a D) ↔
      ∃ a > 0, DistortionBounds f a D := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨|r⁻¹| * a, mul_pos (abs_pos.mpr (inv_ne_zero hr)) ha, ?_⟩
    simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using distortionBounds_smul h r⁻¹
  · rintro ⟨a, ha, h⟩
    exact ⟨|r| * a, mul_pos (abs_pos.mpr hr) ha, distortionBounds_smul h r⟩

/-- Transfer an embedding across multiplicatively comparable source metrics. -/
theorem hasEuclideanDistortion_of_comparison {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (i : X → Y) (K : ℝ) (hK : 1 ≤ K)
    (hc : ∀ x y, dist x y ≤ dist (i x) (i y) ∧ dist (i x) (i y) ≤ K * dist x y)
    {D : ℝ} (h : HasEuclideanDistortion Y D) : HasEuclideanDistortion X (K * D) := by
  obtain ⟨hD, f, a, ha, hb⟩ := h
  refine ⟨by nlinarith, f ∘ i, a, ha, ?_⟩
  intro x y
  constructor
  · exact (mul_le_mul_of_nonneg_left (hc x y).1 ha.le).trans (hb (i x) (i y)).1
  · have hu := ((hb (i x) (i y)).2).trans
      (mul_le_mul_of_nonneg_left (hc x y).2 (mul_nonneg (by linarith : 0 ≤ D) ha.le))
    simpa [Function.comp_apply, mul_assoc, mul_comm, mul_left_comm] using hu

/-- Infimum comparison uses lower bounds, not an assumed minimizing embedding. -/
theorem euclideanDistortion_of_comparison {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Finite X] [Finite Y] (i : X → Y) (K : ℝ) (hK : 1 ≤ K)
    (hc : ∀ x y, dist x y ≤ dist (i x) (i y) ∧ dist (i x) (i y) ≤ K * dist x y) :
    euclideanDistortion X ≤ K * euclideanDistortion Y := by
  have hKp : 0 < K := by linarith
  have hq : euclideanDistortion X / K ≤ euclideanDistortion Y := by
    apply le_csInf (feasibleDistortions_nonempty Y)
    intro D hD
    apply (div_le_iff₀ hKp).mpr
    simpa only [mul_comm K D] using
      euclideanDistortion_le (hasEuclideanDistortion_of_comparison i K hK hc hD)
  simpa only [mul_comm (euclideanDistortion Y) K] using (div_le_iff₀ hKp).mp hq

theorem euclideanDistortion_eq_one {X : Type*} [MetricSpace X] [Finite X]
    (h : HasEuclideanDistortion X 1) : euclideanDistortion X = 1 :=
  le_antisymm (euclideanDistortion_le h) (euclideanDistortion_one_le X)

/-- Explicit convention for empty and singleton source spaces. -/
theorem euclideanDistortion_subsingleton (X : Type*) [MetricSpace X] [Finite X]
    [Subsingleton X] : euclideanDistortion X = 1 := by
  apply euclideanDistortion_eq_one
  refine ⟨le_rfl, fun _ => 0, 1, by norm_num, ?_⟩
  intro x y
  have hxy : x = y := Subsingleton.elim x y
  subst y
  simp

/-- Coordinate vectors in the specified real Hilbert target. -/
def hilbertBasis (n : ℕ) : HilbertTarget := lp.single 2 n 1

theorem hilbertBasis_dist {m n : ℕ} (hne : m ≠ n) :
    dist (hilbertBasis m) (hilbertBasis n) = Real.sqrt 2 := by
  have hn (k : ℕ) : ‖hilbertBasis k‖ = 1 := by
    simpa [hilbertBasis] using (lp.norm_single (p := 2) (E := fun _ : ℕ => ℝ)
      (by norm_num) k (1 : ℝ))
  have hi : inner ℝ (hilbertBasis m) (hilbertBasis n) = 0 := by
    simp [hilbertBasis, lp.inner_single_left, lp.single_apply, hne, hne.symm]
  have hs : dist (hilbertBasis m) (hilbertBasis n) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hn m, hn n, hi]
    norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ), (dist_nonneg : 0 ≤ dist (hilbertBasis m) (hilbertBasis n))]

/-- Scaled coordinate-vector realization of a finite equilateral unit metric. -/
noncomputable def equilateralEmbedding (X : Type*) [Finite X] : X → HilbertTarget :=
  fun x => (Real.sqrt 2)⁻¹ • hilbertBasis (finiteMetricIndex X x)

/-- A uniform rescaling of source distances preserves feasible distortion. -/
theorem hasEuclideanDistortion_scaled_source {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (i : X → Y) (r : ℝ) (hr : 0 < r)
    (hd : ∀ x y, dist (i x) (i y) = r * dist x y)
    {D : ℝ} (h : HasEuclideanDistortion Y D) : HasEuclideanDistortion X D := by
  obtain ⟨hD, f, a, ha, hb⟩ := h
  refine ⟨hD, f ∘ i, a * r, mul_pos ha hr, ?_⟩
  intro x y
  simpa only [Function.comp_apply, hd, mul_assoc] using hb (i x) (i y)

/-- Least distortion is invariant under uniform rescaling of the source metric. -/
theorem euclideanDistortion_scaled_source {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Finite X] [Finite Y] (i : X ≃ Y) (r : ℝ) (hr : 0 < r)
    (hd : ∀ x y, dist (i x) (i y) = r * dist x y) :
    euclideanDistortion X = euclideanDistortion Y := by
  have hd' : ∀ y z, dist (i.symm y) (i.symm z) = r⁻¹ * dist y z := by
    intro y z
    have h := hd (i.symm y) (i.symm z)
    simp only [Equiv.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  apply le_antisymm
  · apply le_csInf (feasibleDistortions_nonempty Y)
    intro D hD
    exact euclideanDistortion_le (hasEuclideanDistortion_scaled_source i r hr hd hD)
  · apply le_csInf (feasibleDistortions_nonempty X)
    intro D hD
    exact euclideanDistortion_le
      (hasEuclideanDistortion_scaled_source i.symm r⁻¹ (inv_pos.mpr hr) hd' hD)

/-- Finite equilateral unit metrics embed isometrically in the fixed Hilbert target. -/
theorem equilateralEmbedding_isometry (X : Type*) [MetricSpace X] [Finite X]
    (hX : ∀ x y : X, x ≠ y → dist x y = 1) : Isometry (equilateralEmbedding X) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  by_cases hxy : x = y
  · subst y; simp
  · change dist ((Real.sqrt 2)⁻¹ • hilbertBasis (finiteMetricIndex X x))
      ((Real.sqrt 2)⁻¹ • hilbertBasis (finiteMetricIndex X y)) = dist x y
    rw [dist_smul₀, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (2 : ℝ))),
      hilbertBasis_dist ((finiteMetricIndex X).injective.ne hxy), hX x y hxy]
    exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))

/-- Finite equilateral unit metrics have least Euclidean distortion one. -/
theorem euclideanDistortion_equilateral (X : Type*) [MetricSpace X] [Finite X]
    (hX : ∀ x y : X, x ≠ y → dist x y = 1) : euclideanDistortion X = 1 := by
  apply euclideanDistortion_eq_one
  refine ⟨le_rfl, equilateralEmbedding X, 1, by norm_num, ?_⟩
  intro x y
  rw [(equilateralEmbedding_isometry X hX).dist_eq]
  simp

end Thesis
