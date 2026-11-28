import ThesisFormalization.FiniteSubsetEmbeddings
import ThesisFormalization.FiniteBernoulliSubsets

/-! # Bernoulli-weighted Hilbert embeddings and separated sampling events -/

namespace Thesis

attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X] [MetricSpace X]

noncomputable def bernoulliSubsetEmbedding (p : ℝ) (x : X) : HilbertTarget :=
  weightedSubsetEmbedding bernoulliSubset (bernoulliSubsetWeight p) x

theorem bernoulliSubsetEmbedding_dist_sq {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (x y : X) :
    dist (bernoulliSubsetEmbedding p x) (bernoulliSubsetEmbedding p y) ^ 2 =
      ∑ β : X → Bool, bernoulliSubsetWeight p β *
        (subsetDistance x (bernoulliSubset β) - subsetDistance y (bernoulliSubset β)) ^ 2 :=
  weightedSubsetEmbedding_dist_sq _ _ (bernoulliSubsetWeight_nonneg hp hp₁) x y

theorem bernoulliSubsetEmbedding_dist_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (x y : X) :
    dist (bernoulliSubsetEmbedding p x) (bernoulliSubsetEmbedding p y) ≤ dist x y := by
  have h := weightedSubsetEmbedding_dist_le bernoulliSubset (bernoulliSubsetWeight p)
    (bernoulliSubsetWeight_nonneg hp hp₁) x y
  simpa only [sum_bernoulliSubsetWeight, Real.sqrt_one, one_mul, bernoulliSubsetEmbedding] using h

theorem bernoulliSubsetEmbedding_dist_sq_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (x y : X) :
    dist (bernoulliSubsetEmbedding p x) (bernoulliSubsetEmbedding p y) ^ 2 ≤ dist x y ^ 2 :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (bernoulliSubsetEmbedding_dist_le hp hp₁ x y)

@[simp] theorem bernoulliSubset_false : bernoulliSubset (fun _ : X => false) = ∅ := by
  ext x
  simp

theorem bernoulli_subset_gap {x y : X} {A B : Finset X} {β : X → Bool} {r R : ℝ}
    (hA : bernoulliAvoids β A) (hB : ¬bernoulliAvoids β B)
    (hnear : ∀ z ∈ B, dist x z ≤ r) (hfar : ∀ z, dist y z < R → z ∈ A) :
    R - r ≤ |subsetDistance x (bernoulliSubset β) - subsetDistance y (bernoulliSubset β)| := by
  obtain ⟨z, hzB, hzS⟩ := (bernoulli_not_avoids_iff_hits β B).mp hB
  have hdis := (bernoulliAvoids_iff_disjoint β A).mp hA
  apply subsetDistance_gap ⟨z, hzS, hnear z hzB⟩
  intro w hw
  by_contra h
  exact Finset.disjoint_left.mp hdis hw (hfar w (lt_of_not_ge h))

/-- Exact hit/avoid mass times the squared geometric gap contributes to Hilbert energy. -/
theorem bernoulliSubsetEmbedding_hit_avoid_lower {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (x y : X) (A B : Finset X) (hAB : Disjoint A B) {r R : ℝ} (hrR : r ≤ R)
    (hnear : ∀ z ∈ B, dist x z ≤ r) (hfar : ∀ z, dist y z < R → z ∈ A) :
    ((1 - p) ^ A.card * (1 - (1 - p) ^ B.card)) * (R - r) ^ 2 ≤
      dist (bernoulliSubsetEmbedding p x) (bernoulliSubsetEmbedding p y) ^ 2 := by
  classical
  let P : Finset (X → Bool) := Finset.univ.filter
    (fun β => bernoulliAvoids β A ∧ ¬bernoulliAvoids β B)
  have hgap (β : X → Bool) (hβ : β ∈ P) :
      R - r ≤ |subsetDistance x (bernoulliSubset β) - subsetDistance y (bernoulliSubset β)| := by
    obtain ⟨hA, hB⟩ := (Finset.mem_filter.mp hβ).2
    exact bernoulli_subset_gap hA hB hnear hfar
  have h := weightedSubsetEmbedding_event_lower bernoulliSubset (bernoulliSubsetWeight p)
    (bernoulliSubsetWeight_nonneg hp hp₁) P x y (show 0 ≤ R - r by linarith) hgap
  have hmass : (∑ β ∈ P, bernoulliSubsetWeight p β) =
      (1 - p) ^ A.card * (1 - (1 - p) ^ B.card) := by
    dsimp [P]
    rw [Finset.sum_filter]
    exact sum_bernoulli_hit_avoid p A B hAB
  rw [hmass] at h
  exact h

end Thesis
