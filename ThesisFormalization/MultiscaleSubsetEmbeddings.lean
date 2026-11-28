import ThesisFormalization.BernoulliSubsetEmbeddings

/-! # Combining finite Bernoulli subset embeddings over sampling scales

The map and its upper bound are unconditional for valid sampling parameters.
The lower-bound aggregation theorem isolates the geometric separator estimates
that the Bourgain ball-growth argument must still prove.
-/

namespace Thesis

variable {X ι : Type*} [Fintype X] [MetricSpace X] [Fintype ι]

noncomputable def multiscaleSubsetEmbedding (p : ι → ℝ) (x : X) : HilbertTarget := by
  classical
  exact weightedSubsetEmbedding (fun i : ι × (X → Bool) => bernoulliSubset i.2)
    (fun i => bernoulliSubsetWeight (p i.1) i.2) x

theorem multiscaleSubsetEmbedding_dist_sq (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (x y : X) :
    dist (multiscaleSubsetEmbedding p x) (multiscaleSubsetEmbedding p y) ^ 2 =
      ∑ i, dist (bernoulliSubsetEmbedding (p i) x) (bernoulliSubsetEmbedding (p i) y) ^ 2 := by
  classical
  rw [multiscaleSubsetEmbedding, multiscaleSubsetEmbedding,
    weightedSubsetEmbedding_dist_sq _ _ (fun i : ι × (X → Bool) =>
      bernoulliSubsetWeight_nonneg (hp i.1) (hp₁ i.1) i.2)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  exact (bernoulliSubsetEmbedding_dist_sq (hp i) (hp₁ i) x y).symm

theorem multiscaleSubsetEmbedding_dist_sq_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (x y : X) :
    dist (multiscaleSubsetEmbedding p x) (multiscaleSubsetEmbedding p y) ^ 2 ≤
      (Fintype.card ι : ℝ) * dist x y ^ 2 := by
  rw [multiscaleSubsetEmbedding_dist_sq p hp hp₁]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => bernoulliSubsetEmbedding_dist_sq_le (hp i) (hp₁ i) x y)

theorem multiscaleSubsetEmbedding_dist_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (x y : X) :
    dist (multiscaleSubsetEmbedding p x) (multiscaleSubsetEmbedding p y) ≤
      Real.sqrt (Fintype.card ι : ℝ) * dist x y := by
  have h := multiscaleSubsetEmbedding_dist_sq_le p hp hp₁ x y
  have he : (Real.sqrt (Fintype.card ι : ℝ) * dist x y) ^ 2 =
      (Fintype.card ι : ℝ) * dist x y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← he] at h
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp h

theorem multiscaleSubsetEmbedding_event_lower (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (x y : X) (A B : ι → Finset X)
    (hAB : ∀ i, Disjoint (A i) (B i)) (r R : ι → ℝ) (hrR : ∀ i, r i ≤ R i)
    (hnear : ∀ i z, z ∈ B i → dist x z ≤ r i)
    (hfar : ∀ i z, dist y z < R i → z ∈ A i) :
    (∑ i, ((1 - p i) ^ (A i).card * (1 - (1 - p i) ^ (B i).card)) * (R i - r i) ^ 2) ≤
      dist (multiscaleSubsetEmbedding p x) (multiscaleSubsetEmbedding p y) ^ 2 := by
  rw [multiscaleSubsetEmbedding_dist_sq p hp hp₁]
  apply Finset.sum_le_sum
  intro i hi
  exact bernoulliSubsetEmbedding_hit_avoid_lower (hp i) (hp₁ i) x y (A i) (B i)
    (hAB i) (hrR i) (hnear i) (hfar i)

/-- Cauchy-Schwarz converts accumulated scalar gaps to a squared metric lower bound. -/
theorem multiscaleSubsetEmbedding_gap_sum_lower (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp₁ : ∀ i, p i ≤ 1) (x y : X) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    {c : ℝ} (hc : 0 ≤ c) (hspan : dist x y / 2 ≤ ∑ i, δ i)
    (henergy : ∀ i, c * δ i ^ 2 ≤
      dist (bernoulliSubsetEmbedding (p i) x) (bernoulliSubsetEmbedding (p i) y) ^ 2) :
    c * dist x y ^ 2 ≤ 4 * (Fintype.card ι : ℝ) *
      dist (multiscaleSubsetEmbedding p x) (multiscaleSubsetEmbedding p y) ^ 2 := by
  classical
  have hsum0 : 0 ≤ ∑ i, δ i := Finset.sum_nonneg (fun i _ => hδ i)
  have hsquare : dist x y ^ 2 ≤ 4 * (∑ i, δ i) ^ 2 := by
    have hh := (sq_le_sq₀ (show 0 ≤ dist x y / 2 by positivity) hsum0).mpr hspan
    nlinarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) δ
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => henergy i)
  rw [← Finset.mul_sum, ← multiscaleSubsetEmbedding_dist_sq p hp hp₁ x y] at hsum
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsquare hc
  have h2 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 4 * c by positivity)
  have h3 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * (Fintype.card ι : ℝ) by positivity)
  nlinarith

end Thesis
