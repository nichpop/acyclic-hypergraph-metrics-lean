import ThesisFormalization.FiniteHilbertCoordinates

/-! # Finite weighted subset-distance embeddings

Distance to an empty subset is zero. Every coordinate is 1-Lipschitz before
weighting; squared Hilbert distances are exactly weighted scalar energies.
-/

namespace Thesis

variable {X : Type*} [MetricSpace X]

noncomputable def subsetDistance (x : X) (S : Finset X) : ℝ := Metric.infDist x (S : Set X)

theorem subsetDistance_nonneg (x : X) (S : Finset X) : 0 ≤ subsetDistance x S :=
  Metric.infDist_nonneg

@[simp] theorem subsetDistance_empty (x : X) : subsetDistance x ∅ = 0 := by
  simp [subsetDistance]

@[simp] theorem subsetDistance_singleton (x y : X) : subsetDistance x {y} = dist x y := by
  simp [subsetDistance]

theorem subsetDistance_eq_zero_of_mem {x : X} {S : Finset X} (hx : x ∈ S) :
    subsetDistance x S = 0 := Metric.infDist_zero_of_mem hx

theorem subsetDistance_le_dist {x y : X} {S : Finset X} (hy : y ∈ S) :
    subsetDistance x S ≤ dist x y := Metric.infDist_le_dist_of_mem hy

theorem subsetDistance_lower {x : X} {S : Finset X} (hS : S.Nonempty) {r : ℝ}
    (hr : ∀ y ∈ S, r ≤ dist x y) : r ≤ subsetDistance x S := by
  apply (Metric.le_infDist (by simpa using hS)).mpr
  intro y hy
  exact hr y hy

theorem subsetDistance_attained (x : X) {S : Finset X} (hS : S.Nonempty) :
    ∃ y ∈ S, subsetDistance x S = dist x y :=
  S.finite_toSet.isCompact.exists_infDist_eq_dist (by simpa using hS) x

theorem subsetDistance_abs_sub_le (x y : X) (S : Finset X) :
    |subsetDistance x S - subsetDistance y S| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, subsetDistance] using
    (Metric.lipschitz_infDist_pt (S : Set X)).dist_le_mul x y

/-- A sampled set meeting the near region and avoiding the far ball separates two coordinates. -/
theorem subsetDistance_gap {x y : X} {S : Finset X} {r R : ℝ}
    (hhit : ∃ z ∈ S, dist x z ≤ r) (havoid : ∀ z ∈ S, R ≤ dist y z) :
    R - r ≤ |subsetDistance x S - subsetDistance y S| := by
  obtain ⟨z, hz, hxz⟩ := hhit
  have hl := subsetDistance_lower ⟨z, hz⟩ havoid
  have hu := (subsetDistance_le_dist hz).trans hxz
  have ha := le_abs_self (subsetDistance y S - subsetDistance x S)
  rw [abs_sub_comm] at ha
  linarith

variable {ι : Type*} [Fintype ι]

noncomputable def weightedSubsetCoordinates (S : ι → Finset X) (w : ι → ℝ) (x : X) : ι → ℝ :=
  fun i => Real.sqrt (w i) * subsetDistance x (S i)

noncomputable def weightedSubsetEmbedding (S : ι → Finset X) (w : ι → ℝ) (x : X) :
    HilbertTarget := finiteHilbertVector (weightedSubsetCoordinates S w x)

theorem weightedSubsetEmbedding_dist_sq (S : ι → Finset X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : X) :
    dist (weightedSubsetEmbedding S w x) (weightedSubsetEmbedding S w y) ^ 2 =
      ∑ i, w i * (subsetDistance x (S i) - subsetDistance y (S i)) ^ 2 := by
  rw [weightedSubsetEmbedding, weightedSubsetEmbedding, finiteHilbertVector_dist_sq]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [weightedSubsetCoordinates, ← mul_sub, mul_pow, Real.sq_sqrt (hw i)]

theorem weightedSubsetEmbedding_dist_sq_le (S : ι → Finset X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : X) :
    dist (weightedSubsetEmbedding S w x) (weightedSubsetEmbedding S w y) ^ 2 ≤
      (∑ i, w i) * dist x y ^ 2 := by
  classical
  rw [weightedSubsetEmbedding_dist_sq S w hw, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left ?_ (hw i)
  have h := subsetDistance_abs_sub_le x y (S i)
  have hs := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr h
  simpa only [sq_abs] using hs

theorem weightedSubsetEmbedding_dist_le (S : ι → Finset X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : X) :
    dist (weightedSubsetEmbedding S w x) (weightedSubsetEmbedding S w y) ≤
      Real.sqrt (∑ i, w i) * dist x y := by
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have h := weightedSubsetEmbedding_dist_sq_le S w hw x y
  have he : (Real.sqrt (∑ i, w i) * dist x y) ^ 2 = (∑ i, w i) * dist x y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum]
  rw [← he] at h
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp h

/-- A finite separated event contributes its weight times the squared gap. -/
theorem weightedSubsetEmbedding_event_lower (S : ι → Finset X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (P : Finset ι) (x y : X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ i ∈ P, δ ≤ |subsetDistance x (S i) - subsetDistance y (S i)|) :
    (∑ i ∈ P, w i) * δ ^ 2 ≤
      dist (weightedSubsetEmbedding S w x) (weightedSubsetEmbedding S w y) ^ 2 := by
  classical
  rw [weightedSubsetEmbedding_dist_sq S w hw, Finset.sum_mul]
  calc
    (∑ i ∈ P, w i * δ ^ 2) ≤
        ∑ i ∈ P, w i * (subsetDistance x (S i) - subsetDistance y (S i)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left ?_ (hw i)
      have h := (sq_le_sq₀ hδ (abs_nonneg _)).mpr (hgap i hi)
      simpa only [sq_abs] using h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
      (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

end Thesis
