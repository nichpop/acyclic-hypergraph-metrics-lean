import ThesisFormalization.BinaryTreeMetrics
import ThesisFormalization.RootPathCoordinates

/-! # Binary leaf paths, heap labels, and separating forks -/

namespace Thesis

attribute [local instance] Classical.propDecidable

def heapPathIndex (β : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * heapPathIndex β d + if β d then 2 else 1

@[simp] theorem heapPathIndex_zero (β : ℕ → Bool) : heapPathIndex β 0 = 0 := rfl

theorem heapPathIndex_succ (β : ℕ → Bool) (d : ℕ) :
    heapPathIndex β (d + 1) = 2 * heapPathIndex β d + if β d then 2 else 1 := rfl

theorem heapPathIndex_bounds (β : ℕ → Bool) (d : ℕ) :
    2 ^ d ≤ heapPathIndex β d + 1 ∧ heapPathIndex β d + 1 < 2 ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [heapPathIndex_succ]
    have hp : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ]; omega
    rw [hp, pow_succ]
    split_ifs <;> omega

theorem heapPathIndex_ne_zero (β : ℕ → Bool) {d : ℕ} (hd : 0 < d) : heapPathIndex β d ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [heapPathIndex_succ]
  split_ifs <;> omega

theorem heapPathIndex_depth_eq {β γ : ℕ → Bool} {d e : ℕ}
    (he : heapPathIndex β d = heapPathIndex γ e) : d = e := by
  have hd := heapPathIndex_bounds β d
  have hh := heapPathIndex_bounds γ e
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (show d + 1 ≤ e by omega)
    omega
  · have hp := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (show e + 1 ≤ d by omega)
    omega

theorem heapPathIndex_congr {β γ : ℕ → Bool} {d : ℕ}
    (h : ∀ i < d, β i = γ i) : heapPathIndex β d = heapPathIndex γ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [heapPathIndex_succ, heapPathIndex_succ,
      ih (fun i hi => h i (by omega)), h d (by omega)]

theorem heapPathIndex_prefix_injective {β γ : ℕ → Bool} {d : ℕ}
    (h : heapPathIndex β d = heapPathIndex γ d) : ∀ i < d, β i = γ i := by
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    have hp : heapPathIndex β d = heapPathIndex γ d ∧ β d = γ d := by
      rw [heapPathIndex_succ, heapPathIndex_succ] at h
      cases hb : β d <;> cases hg : γ d <;> simp [hb, hg] at h ⊢ <;> omega
    intro i hi
    by_cases he : i = d
    · simpa only [he] using hp.2
    · exact ih hp.1 i (by omega)

def heapPathVertex (h : ℕ) (β : ℕ → Bool) (d : ℕ) : Fin (binaryTreeSize h) :=
  ⟨heapPathIndex β (min d h), by
    have hb := (heapPathIndex_bounds β (min d h)).2
    have hp := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ))
      (show min d h + 1 ≤ h + 1 by omega)
    unfold binaryTreeSize
    omega⟩

@[simp] theorem heapPathVertex_val (h : ℕ) (β : ℕ → Bool) {d : ℕ} (hd : d ≤ h) :
    (heapPathVertex h β d).val = heapPathIndex β d := by simp [heapPathVertex, Nat.min_eq_left hd]

theorem heapPathVertex_depth_eq {h d e : ℕ} {β γ : ℕ → Bool} (hd : d ≤ h) (he : e ≤ h)
    (hh : heapPathVertex h β d = heapPathVertex h γ e) : d = e := by
  apply heapPathIndex_depth_eq (β := β) (γ := γ)
  simpa only [heapPathVertex_val h β hd, heapPathVertex_val h γ he] using congrArg Fin.val hh

theorem heapPathVertex_congr {h d : ℕ} {β γ : ℕ → Bool} (hd : d ≤ h)
    (hh : ∀ i < d, β i = γ i) : heapPathVertex h β d = heapPathVertex h γ d := by
  apply Fin.ext
  simp only [heapPathVertex_val h β hd, heapPathVertex_val h γ hd]
  exact heapPathIndex_congr hh

theorem heapPathVertex_ne_of_bit {h d e m : ℕ} {β γ : ℕ → Bool}
    (hd : d ≤ h) (he : e ≤ h) (hm : m < d) (hbit : β m ≠ γ m) :
    heapPathVertex h β d ≠ heapPathVertex h γ e := by
  intro hh
  have hde := heapPathVertex_depth_eq hd he hh
  subst e
  apply hbit
  apply heapPathIndex_prefix_injective (d := d) ?_ m hm
  simpa only [heapPathVertex_val h β hd, heapPathVertex_val h γ hd] using congrArg Fin.val hh

theorem heapPathVertex_adj {h d : ℕ} (β : ℕ → Bool) (hd : d < h) :
    (binaryTree h).Adj (heapPathVertex h β d) (heapPathVertex h β (d + 1)) := by
  rw [binaryTree_adj]
  simp only [heapPathVertex_val h β hd.le, heapPathVertex_val h β (by omega : d + 1 ≤ h),
    heapPathIndex_succ]
  left
  split_ifs <;> omega

def binaryHeapRoot (h : ℕ) : RankedRoot (Fin (binaryTreeSize h)) where
  root := ⟨0, binaryTreeSize_pos h⟩
  parent := heapTailParent (binaryTreeSize h) (binaryTreeSize h)
  rank := Fin.val
  parent_lt a ha := heapTailParentIndex_lt _ _ (by
    intro hz
    exact ha (Fin.ext hz))

theorem binaryHeapRoot_graph (h : ℕ) : (binaryHeapRoot h).graph = binaryTree h := by
  ext a b
  simp [RankedRoot.graph, binaryHeapRoot, binaryTree, heapTailTree, parentTree,
    heapTailParent, Fin.ext_iff]

@[simp] theorem heapPathVertex_zero (h : ℕ) (β : ℕ → Bool) :
    heapPathVertex h β 0 = (binaryHeapRoot h).root := by apply Fin.ext; simp [binaryHeapRoot]

theorem heapPathVertex_ne_root {h d : ℕ} (β : ℕ → Bool) (hd : d ≤ h) (hd0 : 0 < d) :
    heapPathVertex h β d ≠ (binaryHeapRoot h).root := by
  intro he
  have hh := congrArg Fin.val he
  simp only [heapPathVertex_val h β hd, binaryHeapRoot] at hh
  exact heapPathIndex_ne_zero β hd0 hh

theorem heapPathVertex_parent {h d : ℕ} (β : ℕ → Bool) (hd : d + 1 ≤ h) :
    (binaryHeapRoot h).parent (heapPathVertex h β (d + 1)) = heapPathVertex h β d := by
  apply Fin.ext
  change heapTailParentIndex (binaryTreeSize h) (heapPathVertex h β (d + 1)).val = _
  rw [heapTailParentIndex, ite_eq_left (heapPathVertex h β (d + 1)).isLt]
  rw [heapPathVertex_val h β hd, heapPathVertex_val h β (by omega : d ≤ h), heapPathIndex_succ]
  split_ifs <;> omega

theorem heapPathVertex_rootEdges {h d : ℕ} (β : ℕ → Bool) (hd : d ≤ h) :
    (binaryHeapRoot h).rootEdges (heapPathVertex h β d) =
      (Finset.Ico 1 (d + 1)).image (heapPathVertex h β) := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    rw [(binaryHeapRoot h).rootEdges_parent (heapPathVertex_ne_root β hd (by omega)),
      heapPathVertex_parent β hd, ih (by omega)]
    have he : Finset.Ico 1 (d + 1 + 1) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.image_insert]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image]

/-- Descendants reached after opposite choices at a fixed bit separate by twice their depth. -/
theorem binary_fork_dist_lower {h q m : ℕ} {β γ : ℕ → Bool}
    (hq : q ≤ h) (hm : m < q) (hbit : β m ≠ γ m) :
    2 * (q - m) ≤ (binaryTree h).dist (heapPathVertex h β q) (heapPathVertex h γ q) := by
  classical
  let D := binaryHeapRoot h
  let S := (Finset.Ico (m + 1) (q + 1)).image (heapPathVertex h β)
  let T := (Finset.Ico (m + 1) (q + 1)).image (heapPathVertex h γ)
  have hS : S ⊆ D.rootEdges (heapPathVertex h β q) \ D.rootEdges (heapPathVertex h γ q) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hmd, hdq⟩ := Finset.mem_Ico.mp hd
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [heapPathVertex_rootEdges β hq]
      exact Finset.mem_image.mpr ⟨d, Finset.mem_Ico.mpr ⟨by omega, hdq⟩, rfl⟩
    · rw [heapPathVertex_rootEdges γ hq]
      rintro hx
      obtain ⟨e, he, hnode⟩ := Finset.mem_image.mp hx
      have heq := (Finset.mem_Ico.mp he).2
      exact heapPathVertex_ne_of_bit (by omega) (by omega) (by omega) hbit hnode.symm
  have hT : T ⊆ D.rootEdges (heapPathVertex h γ q) \ D.rootEdges (heapPathVertex h β q) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hmd, hdq⟩ := Finset.mem_Ico.mp hd
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [heapPathVertex_rootEdges γ hq]
      exact Finset.mem_image.mpr ⟨d, Finset.mem_Ico.mpr ⟨by omega, hdq⟩, rfl⟩
    · rw [heapPathVertex_rootEdges β hq]
      rintro hx
      obtain ⟨e, he, hnode⟩ := Finset.mem_image.mp hx
      have heq := (Finset.mem_Ico.mp he).2
      exact heapPathVertex_ne_of_bit (by omega) (by omega) (by omega) (Ne.symm hbit) hnode.symm
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hS hx)).2 (Finset.mem_sdiff.mp (hT hy)).1
  have hsub : S ∪ T ⊆ D.rootDifference (heapPathVertex h β q) (heapPathVertex h γ q) := by
    intro x hx
    simp only [RankedRoot.rootDifference, Finset.mem_union, Finset.mem_sdiff]
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (Finset.mem_sdiff.mp (hS hx))
    · exact Or.inr (Finset.mem_sdiff.mp (hT hx))
  have hcard (δ : ℕ → Bool) :
      ((Finset.Ico (m + 1) (q + 1)).image (heapPathVertex h δ)).card = q - m := by
    have hinj : Set.InjOn (heapPathVertex h δ) (↑(Finset.Ico (m + 1) (q + 1)) : Set ℕ) := by
      intro d hd e he hnode
      exact heapPathVertex_depth_eq (by have := (Finset.mem_Ico.mp hd).2; omega)
        (by have := (Finset.mem_Ico.mp he).2; omega) hnode
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hcard β, hcard γ] at hc
  rw [← D.dist_eq_rootDifference_card, binaryHeapRoot_graph] at hc
  omega

end Thesis
