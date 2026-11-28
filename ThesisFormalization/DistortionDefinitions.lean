import ThesisFormalization.EuclideanDistortion

/-!
# Agreement with the Lipschitz-product definition in Section 2.3

On nontrivial finite sources the two Lipschitz maxima use exactly the distinct
point pairs. Empty and singleton sources retain the separately proved convention.
-/

namespace Thesis

noncomputable def distinctMetricPairs (X : Type*) [Finite X] : Finset (X × X) := by
  classical
  letI := Fintype.ofFinite X
  exact Finset.univ.filter fun p => p.1 ≠ p.2

@[simp] theorem mem_distinctMetricPairs (X : Type*) [Finite X] (x y : X) :
    (x, y) ∈ distinctMetricPairs X ↔ x ≠ y := by
  classical
  simp [distinctMetricPairs]

theorem distinctMetricPairs_nonempty (X : Type*) [Finite X] [Nontrivial X] :
    (distinctMetricPairs X).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨(x, y), (mem_distinctMetricPairs X x y).mpr hxy⟩

variable {X : Type*} [MetricSpace X] [Finite X] [Nontrivial X]

noncomputable def forwardRatioValues (f : X → HilbertTarget) : Finset ℝ := by
  classical
  exact (distinctMetricPairs X).image (fun p => dist (f p.1) (f p.2) / dist p.1 p.2)

noncomputable def inverseRatioValues (f : X → HilbertTarget) : Finset ℝ := by
  classical
  exact (distinctMetricPairs X).image (fun p => dist p.1 p.2 / dist (f p.1) (f p.2))

theorem forwardRatioValues_nonempty (f : X → HilbertTarget) : (forwardRatioValues f).Nonempty :=
  (distinctMetricPairs_nonempty X).image _

theorem inverseRatioValues_nonempty (f : X → HilbertTarget) : (inverseRatioValues f).Nonempty :=
  (distinctMetricPairs_nonempty X).image _

noncomputable def paperLip (f : X → HilbertTarget) : ℝ :=
  (forwardRatioValues f).max' (forwardRatioValues_nonempty f)

noncomputable def paperInverseLip (f : X → HilbertTarget) : ℝ :=
  (inverseRatioValues f).max' (inverseRatioValues_nonempty f)

noncomputable def paperEmbeddingDistortion (f : X → HilbertTarget) : ℝ :=
  paperLip f * paperInverseLip f

theorem paperLip_pos (f : X → HilbertTarget) (hf : Function.Injective f) : 0 < paperLip f := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hm : dist (f x) (f y) / dist x y ∈ forwardRatioValues f :=
    Finset.mem_image.mpr ⟨(x, y), (mem_distinctMetricPairs X x y).mpr hxy, rfl⟩
  exact (div_pos (dist_pos.mpr (hf.ne hxy)) (dist_pos.mpr hxy)).trans_le
    ((forwardRatioValues f).le_max' _ hm)

theorem paperInverseLip_pos (f : X → HilbertTarget) (hf : Function.Injective f) :
    0 < paperInverseLip f := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hm : dist x y / dist (f x) (f y) ∈ inverseRatioValues f :=
    Finset.mem_image.mpr ⟨(x, y), (mem_distinctMetricPairs X x y).mpr hxy, rfl⟩
  exact (div_pos (dist_pos.mpr hxy) (dist_pos.mpr (hf.ne hxy))).trans_le
    ((inverseRatioValues f).le_max' _ hm)

theorem paperLip_bound (f : X → HilbertTarget) (x y : X) :
    dist (f x) (f y) ≤ paperLip f * dist x y := by
  classical
  by_cases hxy : x = y
  · subst y; simp
  · have hm : dist (f x) (f y) / dist x y ∈ forwardRatioValues f :=
      Finset.mem_image.mpr ⟨(x, y), (mem_distinctMetricPairs X x y).mpr hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mp ((forwardRatioValues f).le_max' _ hm)

theorem paperInverseLip_bound (f : X → HilbertTarget) (hf : Function.Injective f) (x y : X) :
    dist x y ≤ paperInverseLip f * dist (f x) (f y) := by
  classical
  by_cases hxy : x = y
  · subst y; simp
  · have hm : dist x y / dist (f x) (f y) ∈ inverseRatioValues f :=
      Finset.mem_image.mpr ⟨(x, y), (mem_distinctMetricPairs X x y).mpr hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr (hf.ne hxy))).mp ((inverseRatioValues f).le_max' _ hm)

theorem paperEmbeddingDistortion_one_le (f : X → HilbertTarget) (hf : Function.Injective f) :
    1 ≤ paperEmbeddingDistortion f := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hu := paperLip_bound f x y
  have hl := paperInverseLip_bound f hf x y
  have hv := paperInverseLip_pos f hf
  have hm := mul_le_mul_of_nonneg_left hu hv.le
  have hd := dist_pos.mpr hxy
  unfold paperEmbeddingDistortion
  nlinarith

theorem hasEuclideanDistortion_paperProduct (f : X → HilbertTarget) (hf : Function.Injective f) :
    HasEuclideanDistortion X (paperEmbeddingDistortion f) := by
  have hv := paperInverseLip_pos f hf
  refine ⟨paperEmbeddingDistortion_one_le f hf, f, (paperInverseLip f)⁻¹, inv_pos.mpr hv, ?_⟩
  intro x y
  constructor
  · have hl : dist x y / paperInverseLip f ≤ dist (f x) (f y) :=
      (div_le_iff₀ hv).mpr (by nlinarith [paperInverseLip_bound f hf x y])
    simpa only [div_eq_mul_inv, mul_comm] using hl
  · simpa [paperEmbeddingDistortion, mul_assoc, hv.ne'] using paperLip_bound f x y

theorem paperEmbeddingDistortion_le_of_bounds (f : X → HilbertTarget) {a D : ℝ}
    (ha : 0 < a) (hb : DistortionBounds f a D) : paperEmbeddingDistortion f ≤ D := by
  classical
  have hf := distortionBounds_injective ha hb
  have hU : paperLip f ≤ D * a := by
    apply Finset.max'_le
    intro r hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
    have hd := dist_pos.mpr ((mem_distinctMetricPairs X x y).mp hxy)
    exact (div_le_iff₀ hd).mpr (hb x y).2
  have hV : paperInverseLip f ≤ a⁻¹ := by
    apply Finset.max'_le
    intro r hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
    have hd := dist_pos.mpr (hf.ne ((mem_distinctMetricPairs X x y).mp hxy))
    apply (div_le_iff₀ hd).mpr
    have hm := mul_le_mul_of_nonneg_left (hb x y).1 (inv_pos.mpr ha).le
    simpa only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using hm
  have hD := distortionBounds_one_le ha hb
  have hm := mul_le_mul hU hV (paperInverseLip_pos f hf).le
    (mul_nonneg (by linarith : 0 ≤ D) ha.le)
  simpa [paperEmbeddingDistortion, mul_assoc, ha.ne'] using hm

def paperDistortionValues (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X] : Set ℝ :=
  {D | ∃ f : X → HilbertTarget, Function.Injective f ∧ D = paperEmbeddingDistortion f}

theorem paperDistortionValues_nonempty : (paperDistortionValues X).Nonempty := by
  obtain ⟨D, _, f, a, ha, hb⟩ := feasibleDistortions_nonempty X
  exact ⟨paperEmbeddingDistortion f, f, distortionBounds_injective ha hb, rfl⟩

theorem paperDistortionValues_bddBelow : BddBelow (paperDistortionValues X) := by
  refine ⟨1, ?_⟩
  rintro D ⟨f, hf, rfl⟩
  exact paperEmbeddingDistortion_one_le f hf

/-- Our positive-scale infimum is exactly the paper's infimum of Lip(F)*Lip(F^-1).
Neither side is assumed to have a minimizing embedding. -/
theorem euclideanDistortion_eq_paperInfimum :
    euclideanDistortion X = sInf (paperDistortionValues X) := by
  apply le_antisymm
  · apply le_csInf paperDistortionValues_nonempty
    rintro D ⟨f, hf, rfl⟩
    exact euclideanDistortion_le (hasEuclideanDistortion_paperProduct f hf)
  · apply le_csInf (feasibleDistortions_nonempty X)
    rintro D ⟨_, f, a, ha, hb⟩
    exact (csInf_le paperDistortionValues_bddBelow
      (show paperEmbeddingDistortion f ∈ paperDistortionValues X from
        ⟨f, distortionBounds_injective ha hb, rfl⟩)).trans
          (paperEmbeddingDistortion_le_of_bounds f ha hb)

/-- The rescaling assertion in Section 2.3, including subsingleton sources. -/
theorem hasEuclideanDistortion_iff_normalized (Y : Type*) [MetricSpace Y] (D : ℝ) :
    HasEuclideanDistortion Y D ↔ 1 ≤ D ∧ ∃ f : Y → HilbertTarget, DistortionBounds f 1 D := by
  constructor
  · rintro ⟨hD, f, a, ha, hb⟩
    refine ⟨hD, fun x => a⁻¹ • f x, ?_⟩
    have h := distortionBounds_smul hb a⁻¹
    simpa only [abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne'] using h
  · rintro ⟨hD, f, hf⟩
    exact ⟨hD, f, 1, by norm_num, hf⟩

end Thesis
