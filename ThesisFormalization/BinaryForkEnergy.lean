import ThesisFormalization.BinaryLeafPaths
import ThesisFormalization.DyadicPathEnergy

/-! # Finite averaging of dyadic binary-tree forks

Flipping one leaf bit is a permutation. Prefixes before that bit are fixed,
while the two endpoints separate by twice their remaining depth.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

def leafBits {h : ℕ} (β : Fin h → Bool) (i : ℕ) : Bool :=
  if hi : i < h then β ⟨i, hi⟩ else false

def flipLeaf {h : ℕ} (m : Fin h) (β : Fin h → Bool) : Fin h → Bool :=
  Function.update β m (!(β m))

theorem flipLeaf_involutive {h : ℕ} (m : Fin h) : Function.Involutive (flipLeaf m) := by
  intro β
  funext i
  by_cases he : i = m
  · subst i; simp [flipLeaf]
  · simp [flipLeaf, Function.update_of_ne he]

theorem leafBits_flip_ne {h : ℕ} (β : Fin h → Bool) (m : Fin h) {i : ℕ}
    (hi : i ≠ m.val) : leafBits (flipLeaf m β) i = leafBits β i := by
  unfold leafBits
  split_ifs with hih
  · have hne : (⟨i, hih⟩ : Fin h) ≠ m := fun he => hi (congrArg Fin.val he)
    simp [flipLeaf, Function.update_of_ne hne]
  · rfl

theorem leafBits_flip_at {h : ℕ} (β : Fin h → Bool) (m : Fin h) :
    leafBits β m.val ≠ leafBits (flipLeaf m β) m.val := by
  cases hm : β m <;> simp [leafBits, flipLeaf, m.isLt, hm]

theorem heapLeaf_flip_prefix {h : ℕ} (β : Fin h → Bool) (m : Fin h) {d : ℕ}
    (hd : d ≤ m.val) :
    heapPathVertex h (leafBits (flipLeaf m β)) d = heapPathVertex h (leafBits β) d := by
  apply heapPathVertex_congr (hd.trans m.isLt.le)
  intro i hi
  exact leafBits_flip_ne β m (by omega)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def binaryLeafImagePath {h : ℕ} (f : Fin (binaryTreeSize h) → E)
    (β : Fin h → Bool) (d : ℕ) : E := f (heapPathVertex h (leafBits β) d)

theorem fork_normalized_energy_lower {h p r : ℕ} (f : Fin (binaryTreeSize h) → E)
    {a : ℝ} (ha : 0 < a)
    (hsep : ∀ u v, a * ((binaryTree h).dist u v : ℝ) ≤ ‖f u - f v‖)
    (β : Fin h → Bool) (m : Fin h) (hm : m.val = p + r)
    (hr : 0 < r) (hq : p + 2 * r ≤ h) :
    a ^ 2 ≤ 2 * (pathBendEnergy (binaryLeafImagePath f β) r p +
      pathBendEnergy (binaryLeafImagePath f (flipLeaf m β)) r p) := by
  let u := heapPathVertex h (leafBits β) p
  let v := heapPathVertex h (leafBits β) (p + r)
  let w := heapPathVertex h (leafBits β) (p + 2 * r)
  let w' := heapPathVertex h (leafBits (flipLeaf m β)) (p + 2 * r)
  have hd := binary_fork_dist_lower hq (show m.val < p + 2 * r by omega)
    (leafBits_flip_at β m)
  have hdr : 2 * (r : ℝ) ≤ ((binaryTree h).dist w w' : ℝ) := by
    have hn : 2 * r ≤ (binaryTree h).dist w w' := by
      have he : p + 2 * r - m.val = r := by omega
      simpa only [he] using hd
    exact_mod_cast hn
  have hl := (mul_le_mul_of_nonneg_left hdr ha.le).trans (hsep w w')
  have hsq := (sq_le_sq₀ (show 0 ≤ a * (2 * (r : ℝ)) by positivity) (norm_nonneg _)).mpr hl
  have hf := fork_secondDifference_lower (f u) (f v) (f w) (f w')
  have hpfix := heapLeaf_flip_prefix β m (d := p) (by omega)
  have hmfix := heapLeaf_flip_prefix β m (d := p + r) (by omega)
  unfold pathBendEnergy binaryLeafImagePath
  rw [hpfix, hmfix]
  change a ^ 2 ≤ 2 * (‖secondDifference (f u) (f v) (f w)‖ ^ 2 / (2 * (r : ℝ)) ^ 2 +
    ‖secondDifference (f u) (f v) (f w')‖ ^ 2 / (2 * (r : ℝ)) ^ 2)
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2 * (r : ℝ)) ^ 2)]
  nlinarith

theorem fork_average_energy_lower {h p r : ℕ} (f : Fin (binaryTreeSize h) → E)
    {a : ℝ} (ha : 0 < a)
    (hsep : ∀ u v, a * ((binaryTree h).dist u v : ℝ) ≤ ‖f u - f v‖)
    (hr : 0 < r) (hq : p + 2 * r ≤ h) :
    (Fintype.card (Fin h → Bool) : ℝ) * a ^ 2 / 4 ≤
      ∑ β : Fin h → Bool, pathBendEnergy (binaryLeafImagePath f β) r p := by
  classical
  let m : Fin h := ⟨p + r, by omega⟩
  have hpoint (β : Fin h → Bool) := fork_normalized_energy_lower f ha hsep β m rfl hr hq
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun β _ => hpoint β)
  have hperm : (∑ β : Fin h → Bool,
      pathBendEnergy (binaryLeafImagePath f (flipLeaf m β)) r p) =
      ∑ β : Fin h → Bool, pathBendEnergy (binaryLeafImagePath f β) r p :=
    Equiv.sum_comp (flipLeaf_involutive m).toPerm
      (fun β => pathBendEnergy (binaryLeafImagePath f β) r p)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hperm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  nlinarith

theorem binaryLeafPath_edge_energy {h : ℕ} (f : Fin (binaryTreeSize h) → E)
    {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ u v, (binaryTree h).Adj u v → ‖f u - f v‖ ≤ L)
    (β : Fin h → Bool) :
    (∑ p ∈ Finset.range h, ‖binaryLeafImagePath f β (p + 1) - binaryLeafImagePath f β p‖ ^ 2) ≤
      (h : ℝ) * L ^ 2 := by
  have hp (p : ℕ) (hph : p ∈ Finset.range h) :
      ‖binaryLeafImagePath f β (p + 1) - binaryLeafImagePath f β p‖ ^ 2 ≤ L ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) hL).mpr
    exact hedge _ _ (heapPathVertex_adj (leafBits β) (Finset.mem_range.mp hph)).symm
  simpa using Finset.sum_le_sum hp

end Thesis
