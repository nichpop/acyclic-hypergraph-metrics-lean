import ThesisFormalization.RootPathCoordinates
import ThesisFormalization.TreePotentialLowerBounds

/-! # Truncated potentials indexed by global heavy-path colors

Finite ordered sums express the suffix potentials without choosing a separate
coordinate enumeration at each vertex.
-/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

noncomputable def tailHeads (c v : A) : Finset A :=
  (D.colorHeads v).filter (fun j => D.rank c ≤ D.rank j)

noncomputable def tailLength (c v : A) : ℝ :=
  ∑ j ∈ D.tailHeads c v, D.colorLength j v

noncomputable def prefixLength (c j v : A) : ℝ :=
  ∑ k ∈ (D.tailHeads c v).filter (fun k => D.rank k ≤ D.rank j), D.colorLength k v

noncomputable def colorPotential (ε : ℝ) (c v : A) : ℝ :=
  ∑ j ∈ D.tailHeads c v,
    max 0 (D.colorLength j v - ε * D.prefixLength c j v)

noncomputable def segmentBudget (_D : Thesis.RankedRoot A) : ℕ :=
  Nat.log 2 (Fintype.card A) + 1

noncomputable def embeddingParameter : ℝ := Thesis.treeTruncationParameter D.segmentBudget

theorem mem_tailHeads (c v j : A) : j ∈ D.tailHeads c v ↔
    j ∈ D.colorHeads v ∧ D.rank c ≤ D.rank j := by simp [tailHeads]

theorem tailLength_nonneg (c v : A) : 0 ≤ D.tailLength c v :=
  Finset.sum_nonneg (fun j _ => D.colorLength_nonneg j v)

theorem prefixLength_nonneg (c j v : A) : 0 ≤ D.prefixLength c j v :=
  Finset.sum_nonneg (fun k _ => D.colorLength_nonneg k v)

theorem prefixLength_le_tailLength (c j v : A) :
    D.prefixLength c j v ≤ D.tailLength c v := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => D.colorLength_nonneg k v)

theorem colorPotential_nonneg (ε : ℝ) (c v : A) : 0 ≤ D.colorPotential ε c v :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

theorem colorHeads_card_le_budget (v : A) : (D.colorHeads v).card ≤ D.segmentBudget :=
  (List.toFinset_card_le _).trans (D.segmentHeads_log_bound v)

theorem colorPotential_half_lower {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * D.segmentBudget ≤ 1 / 2) (c v : A) :
    D.tailLength c v / 2 ≤ D.colorPotential ε c v := by
  have hcard : ((D.tailHeads c v).card : ℝ) ≤ D.segmentBudget := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (D.colorHeads_card_le_budget v)
  have hmass := D.tailLength_nonneg c v
  have he := mul_le_mul_of_nonneg_left hcard hε
  have hs : ε * (D.tailHeads c v).card ≤ 1 / 2 := he.trans hsmall
  have hterm (j : A) (hj : j ∈ D.tailHeads c v) :
      D.colorLength j v - ε * D.tailLength c v ≤
        max 0 (D.colorLength j v - ε * D.prefixLength c j v) := by
    have hp := mul_le_mul_of_nonneg_left (D.prefixLength_le_tailLength c j v) hε
    exact (sub_le_sub_left hp _).trans (le_max_right _ _)
  have hsum := Finset.sum_le_sum hterm
  have hcalc : (∑ j ∈ D.tailHeads c v,
      (D.colorLength j v - ε * D.tailLength c v)) =
      D.tailLength c v - (D.tailHeads c v).card * ε * D.tailLength c v := by
    simp [Finset.sum_sub_distrib, tailLength, mul_assoc]
  rw [hcalc] at hsum
  change _ ≤ D.colorPotential ε c v at hsum
  have hm := mul_le_mul_of_nonneg_right hs hmass
  nlinarith

theorem prefixLength_self {c v : A} (hc : c ∈ D.colorHeads v) :
    D.prefixLength c c v = D.colorLength c v := by
  have he : (D.tailHeads c v).filter (fun k => D.rank k ≤ D.rank c) = {c} := by
    ext k
    simp only [Finset.mem_filter, D.mem_tailHeads, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk, hck⟩, hkc⟩
      exact D.head_rank_injective hk hc (Nat.le_antisymm hkc hck)
    · rintro rfl; exact ⟨⟨hc, le_rfl⟩, le_rfl⟩
  simp [prefixLength, he]

theorem colorPotential_head_lower {ε : ℝ} (hε : ε ≤ 1)
    {c v : A} (hc : c ∈ D.colorHeads v) :
    (1 - ε) * D.colorLength c v ≤ D.colorPotential ε c v := by
  have hmem : c ∈ D.tailHeads c v := (D.mem_tailHeads _ _ _).mpr ⟨hc, le_rfl⟩
  have hle := Finset.single_le_sum
    (fun j (_ : j ∈ D.tailHeads c v) => le_max_left 0
      (D.colorLength j v - ε * D.prefixLength c j v)) hmem
  rw [D.prefixLength_self hc] at hle
  have he : (1 - ε) * D.colorLength c v = D.colorLength c v - ε * D.colorLength c v := by ring
  rw [he]
  exact (le_max_right _ _).trans hle

theorem colorPotential_head_upper {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {c v : A} (hc : c ∈ D.colorHeads v) :
    D.colorPotential ε c v ≤ (1 - ε) * D.colorLength c v +
      ∑ j ∈ (D.tailHeads c v).erase c, D.colorLength j v := by
  have hmem : c ∈ D.tailHeads c v := (D.mem_tailHeads _ _ _).mpr ⟨hc, le_rfl⟩
  have hhead : max 0 (D.colorLength c v - ε * D.prefixLength c c v) =
      (1 - ε) * D.colorLength c v := by
    rw [D.prefixLength_self hc]
    have hn := mul_nonneg (show 0 ≤ 1 - ε by linarith) (D.colorLength_nonneg c v)
    rw [max_eq_right (by nlinarith)]
    ring
  unfold colorPotential
  rw [← Finset.sum_erase_add _ _ hmem, hhead]
  have htail : (∑ j ∈ (D.tailHeads c v).erase c,
      max 0 (D.colorLength j v - ε * D.prefixLength c j v)) ≤
      ∑ j ∈ (D.tailHeads c v).erase c, D.colorLength j v := by
    apply Finset.sum_le_sum
    intro j hj
    exact max_le (D.colorLength_nonneg j v)
      (sub_le_self _ (mul_nonneg hε (D.prefixLength_nonneg c j v)))
  linarith

theorem tailLength_private_lower {a b c : A} (hc : c ∈ D.privateHeads a b) :
    (∑ j ∈ D.privateHeads a b, if D.rank c ≤ D.rank j then D.colorLength j a else 0) ≤
      D.tailLength c a := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨hj, hle⟩ := Finset.mem_filter.mp hj
    exact (D.mem_tailHeads _ _ _).mpr ⟨(Finset.mem_sdiff.mp hj).1, hle⟩
  · intro j _ _; exact D.colorLength_nonneg j a

theorem privateLength_sq_le_energy {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * D.segmentBudget ≤ 1 / 2) (a b : A) :
    D.privateLength a b ^ 2 / 4 ≤
      ∑ c ∈ D.privateHeads a b, D.colorLength c a * D.colorPotential ε c a := by
  apply Thesis.ordered_tail_energy_lower _ D.rank _ _
    (fun c _ => D.colorLength_nonneg c a)
  intro c hc
  exact (div_le_div_of_nonneg_right (D.tailLength_private_lower hc) (by norm_num)).trans
    (D.colorPotential_half_lower hε hsmall c a)

theorem common_color_mem_heads (a b : A) :
    D.pathColor (D.commonAncestor a b) ∈ D.colorHeads a ∧
    D.pathColor (D.commonAncestor a b) ∈ D.colorHeads b := by
  have hs := D.commonAncestor_spec a b
  exact ⟨(D.mem_colorHeads _ _).mpr (D.ancestor_color_mem_segmentHeads hs.1),
    (D.mem_colorHeads _ _).mpr (D.ancestor_color_mem_segmentHeads hs.2.1)⟩

theorem common_color_tail_private (a b : A) :
    (D.tailHeads (D.pathColor (D.commonAncestor a b)) a).erase
      (D.pathColor (D.commonAncestor a b)) ⊆ D.privateHeads a b := by
  let c := D.pathColor (D.commonAncestor a b)
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hja, hle⟩ := (D.mem_tailHeads _ _ _).mp hj
  refine Finset.mem_sdiff.mpr ⟨hja, ?_⟩
  intro hjb
  have hrev := D.common_head_rank_le_top hja hjb
  exact hne (D.head_rank_injective hja (D.common_color_mem_heads a b).1
    (Nat.le_antisymm hrev hle))

theorem common_color_potential_upper {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (a b : A) :
    D.colorPotential ε (D.pathColor (D.commonAncestor a b)) a ≤
      (1 - ε) * D.colorLength (D.pathColor (D.commonAncestor a b)) a +
        D.privateLength a b := by
  have h := D.colorPotential_head_upper hε hε₁ (D.common_color_mem_heads a b).1
  have hs : (∑ j ∈ (D.tailHeads (D.pathColor (D.commonAncestor a b)) a).erase
      (D.pathColor (D.commonAncestor a b)), D.colorLength j a) ≤ D.privateLength a b :=
    Finset.sum_le_sum_of_subset_of_nonneg (D.common_color_tail_private a b)
      (fun j _ _ => D.colorLength_nonneg j a)
  linarith

end Thesis.RankedRoot
