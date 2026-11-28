import Mathlib

/-! # Finite independent subset sampling

Samples are Boolean functions. All probabilities are finite real sums of
product weights, including the empty sample. No sampling existence is assumed.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X]

noncomputable def bernoulliSubset (β : X → Bool) : Finset X :=
  Finset.univ.filter (fun x => β x = true)

@[simp] theorem mem_bernoulliSubset (β : X → Bool) (x : X) :
    x ∈ bernoulliSubset β ↔ β x = true := by simp [bernoulliSubset]

noncomputable def bernoulliSubsetWeight (p : ℝ) (β : X → Bool) : ℝ :=
  ∏ x, if β x then p else 1 - p

def bernoulliAvoids (β : X → Bool) (A : Finset X) : Prop := ∀ x ∈ A, β x = false

theorem bernoulliSubsetWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (β : X → Bool) :
    0 ≤ bernoulliSubsetWeight p β := by
  apply Finset.prod_nonneg
  intro x hx
  split_ifs <;> linarith

theorem sum_bernoulliSubsetWeight (p : ℝ) : (∑ β : X → Bool, bernoulliSubsetWeight p β) = 1 := by
  classical
  have h := Fintype.prod_sum (fun (_ : X) (b : Bool) => if b then p else 1 - p)
  have he : (∑ b : Bool, if b then p else 1 - p) = 1 := by
    simp [Fintype.sum_bool]
  simpa only [he, Finset.prod_const_one, bernoulliSubsetWeight] using h.symm

theorem bernoulliAvoids_union (β : X → Bool) (A B : Finset X) :
    bernoulliAvoids β (A ∪ B) ↔ bernoulliAvoids β A ∧ bernoulliAvoids β B := by
  simp [bernoulliAvoids, Finset.mem_union, or_imp, forall_and]

theorem bernoulliAvoids_iff_disjoint (β : X → Bool) (A : Finset X) :
    bernoulliAvoids β A ↔ Disjoint (bernoulliSubset β) A := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hA
    have ht := (mem_bernoulliSubset β x).mp hx
    have hf := h x hA
    simp_all
  · intro h x hx
    cases hb : β x
    · rfl
    · exact (Finset.disjoint_left.mp h ((mem_bernoulliSubset β x).mpr hb) hx).elim

theorem bernoulli_not_avoids_iff_hits (β : X → Bool) (B : Finset X) :
    ¬bernoulliAvoids β B ↔ ∃ x ∈ B, x ∈ bernoulliSubset β := by
  constructor
  · intro h
    unfold bernoulliAvoids at h
    push_neg at h
    obtain ⟨x, hx, hb⟩ := h
    refine ⟨x, hx, (mem_bernoulliSubset β x).mpr ?_⟩
    cases he : β x <;> simp_all
  · rintro ⟨x, hx, hs⟩ h
    have ht := (mem_bernoulliSubset β x).mp hs
    have hf := h x hx
    simp_all

noncomputable def bernoulliAvoidFactor (p : ℝ) (A : Finset X) (x : X) (b : Bool) : ℝ :=
  if x ∈ A then (if b then 0 else 1 - p) else (if b then p else 1 - p)

theorem prod_bernoulliAvoidFactor (p : ℝ) (A : Finset X) (β : X → Bool) :
    (∏ x, bernoulliAvoidFactor p A x (β x)) =
      if bernoulliAvoids β A then bernoulliSubsetWeight p β else 0 := by
  classical
  by_cases hA : bernoulliAvoids β A
  · rw [ite_eq_left hA]
    apply Finset.prod_congr rfl
    intro x hx
    by_cases hxA : x ∈ A
    · rw [bernoulliAvoidFactor, ite_eq_left hxA, hA x hxA]
      simp
    · simp [bernoulliAvoidFactor, hxA]
  · rw [ite_eq_right hA]
    unfold bernoulliAvoids at hA
    push_neg at hA
    obtain ⟨x, hx, hb⟩ := hA
    have ht : β x = true := by cases he : β x <;> simp_all
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [bernoulliAvoidFactor, hx, ht]

/-- The exact probability that all points of A are excluded. -/
theorem sum_bernoulli_avoids (p : ℝ) (A : Finset X) :
    (∑ β : X → Bool, if bernoulliAvoids β A then bernoulliSubsetWeight p β else 0) =
      (1 - p) ^ A.card := by
  classical
  calc
    _ = ∑ β : X → Bool, ∏ x, bernoulliAvoidFactor p A x (β x) :=
      Finset.sum_congr rfl (fun β _ => (prod_bernoulliAvoidFactor p A β).symm)
    _ = ∏ x, ∑ b : Bool, bernoulliAvoidFactor p A x b := (Fintype.prod_sum _).symm
    _ = ∏ x, if x ∈ A then (1 - p) else 1 := by
      apply Finset.prod_congr rfl
      intro x hx
      by_cases hxA : x ∈ A <;> simp [bernoulliAvoidFactor, hxA, Fintype.sum_bool]
    _ = (1 - p) ^ A.card := by rw [Finset.prod_ite_mem_eq]; simp

/-- The exact mass of avoiding A and hitting a disjoint B. -/
theorem sum_bernoulli_hit_avoid (p : ℝ) (A B : Finset X) (hAB : Disjoint A B) :
    (∑ β : X → Bool, if bernoulliAvoids β A ∧ ¬bernoulliAvoids β B
      then bernoulliSubsetWeight p β else 0) =
      (1 - p) ^ A.card * (1 - (1 - p) ^ B.card) := by
  classical
  have he (β : X → Bool) :
      (if bernoulliAvoids β A ∧ ¬bernoulliAvoids β B then bernoulliSubsetWeight p β else 0) =
      (if bernoulliAvoids β A then bernoulliSubsetWeight p β else 0) -
        (if bernoulliAvoids β (A ∪ B) then bernoulliSubsetWeight p β else 0) := by
    rw [bernoulliAvoids_union]
    by_cases hA : bernoulliAvoids β A <;> by_cases hB : bernoulliAvoids β B <;> simp [hA, hB]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, sum_bernoulli_avoids, sum_bernoulli_avoids,
    Finset.card_union_of_disjoint hAB, pow_add]
  ring

end Thesis
