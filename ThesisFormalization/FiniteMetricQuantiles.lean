import ThesisFormalization.FiniteSubsetEmbeddings

/-! # Point-count radii in finite metric spaces

The radius at count `k` is the least distance whose closed ball contains
`min k |X|` points. Open balls at this radius contain fewer than `k` points.
-/

namespace Thesis

variable {X : Type*} [Fintype X] [MetricSpace X]
attribute [local instance] Classical.propDecidable

noncomputable def finiteClosedBall (x : X) (r : ℝ) : Finset X :=
  Finset.univ.filter (fun z => dist x z ≤ r)

noncomputable def finiteOpenBall (x : X) (r : ℝ) : Finset X :=
  Finset.univ.filter (fun z => dist x z < r)

@[simp] theorem mem_finiteClosedBall (x z : X) (r : ℝ) :
    z ∈ finiteClosedBall x r ↔ dist x z ≤ r := by simp [finiteClosedBall]

@[simp] theorem mem_finiteOpenBall (x z : X) (r : ℝ) :
    z ∈ finiteOpenBall x r ↔ dist x z < r := by simp [finiteOpenBall]

theorem finiteClosedBall_mono (x : X) {r R : ℝ} (h : r ≤ R) :
    finiteClosedBall x r ⊆ finiteClosedBall x R := by
  intro z hz
  exact (mem_finiteClosedBall x z R).mpr (((mem_finiteClosedBall x z r).mp hz).trans h)

noncomputable def quantileCandidates (x : X) (k : ℕ) : Finset ℝ :=
  (Finset.univ.image (dist x)).filter
    (fun r => min k (Fintype.card X) ≤ (finiteClosedBall x r).card)

theorem quantileCandidates_nonempty (x : X) (k : ℕ) :
    (quantileCandidates x k).Nonempty := by
  classical
  let D := Finset.univ.image (dist x)
  have hD : D.Nonempty := ⟨0, by simp [D]⟩
  have hball : finiteClosedBall x (D.max' hD) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    exact (mem_finiteClosedBall _ _ _).mpr (Finset.le_max' _ _ (Finset.mem_image.mpr
      ⟨z, Finset.mem_univ z, rfl⟩))
  refine ⟨D.max' hD, Finset.mem_filter.mpr ⟨Finset.max'_mem D hD, ?_⟩⟩
  rw [hball, Finset.card_univ]
  exact min_le_right _ _

noncomputable def quantileRadius (x : X) (k : ℕ) : ℝ :=
  (quantileCandidates x k).min' (quantileCandidates_nonempty x k)

theorem quantileRadius_mem (x : X) (k : ℕ) :
    quantileRadius x k ∈ quantileCandidates x k :=
  Finset.min'_mem _ _

theorem quantileRadius_nonneg (x : X) (k : ℕ) : 0 ≤ quantileRadius x k := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (quantileRadius_mem x k)).1
  rw [← hz]
  exact dist_nonneg

theorem quantileRadius_card (x : X) (k : ℕ) :
    min k (Fintype.card X) ≤ (finiteClosedBall x (quantileRadius x k)).card :=
  (Finset.mem_filter.mp (quantileRadius_mem x k)).2

theorem quantileRadius_le (x : X) (k : ℕ) {r : ℝ}
    (hr : r ∈ Finset.univ.image (dist x))
    (hk : min k (Fintype.card X) ≤ (finiteClosedBall x r).card) :
    quantileRadius x k ≤ r :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hk⟩)

theorem quantileRadius_mono (x : X) : Monotone (quantileRadius x) := by
  intro k l hkl
  apply quantileRadius_le x k
  · exact (Finset.mem_filter.mp (quantileRadius_mem x l)).1
  · exact (min_le_min_right _ hkl).trans (quantileRadius_card x l)

@[simp] theorem quantileRadius_one (x : X) : quantileRadius x 1 = 0 := by
  apply le_antisymm _ (quantileRadius_nonneg x 1)
  apply quantileRadius_le x 1 (by simp)
  have hx : x ∈ finiteClosedBall x 0 := by simp
  exact (min_le_left _ _).trans (Finset.one_le_card.mpr ⟨x, hx⟩)

theorem quantileRadius_open_card_lt (x : X) {k : ℕ} (hk : 0 < k) :
    (finiteOpenBall x (quantileRadius x k)).card < k := by
  classical
  by_contra h
  have hcard : k ≤ (finiteOpenBall x (quantileRadius x k)).card := by omega
  have hS : (finiteOpenBall x (quantileRadius x k)).Nonempty :=
    Finset.card_pos.mp (hk.trans_le hcard)
  let D := (finiteOpenBall x (quantileRadius x k)).image (dist x)
  have hD : D.Nonempty := hS.image _
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  have hsmall : D.max' hD < quantileRadius x k := by
    rw [← he]
    exact (mem_finiteOpenBall _ _ _).mp hz
  have hsub : finiteOpenBall x (quantileRadius x k) ⊆ finiteClosedBall x (D.max' hD) := by
    intro w hw
    exact (mem_finiteClosedBall _ _ _).mpr
      (Finset.le_max' D _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
  have hle := quantileRadius_le x k
    (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, he⟩)
    ((min_le_left k _).trans (hcard.trans (Finset.card_le_card hsub)))
  exact (not_lt_of_ge hle) hsmall

theorem dist_le_quantileRadius_of_card_le (x y : X) {k : ℕ}
    (hk : Fintype.card X ≤ k) : dist x y ≤ quantileRadius x k := by
  have hc := quantileRadius_card x k
  rw [min_eq_right hk] at hc
  have he : finiteClosedBall x (quantileRadius x k) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hc)
  exact (mem_finiteClosedBall _ _ _).mp (by rw [he]; exact Finset.mem_univ y)

end Thesis
