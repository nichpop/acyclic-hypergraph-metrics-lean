import ThesisFormalization.FiniteBernoulliSubsets

/-! # Uniform hit/avoid estimates at reciprocal sampling scales -/

namespace Thesis

theorem bernoulli_pow_mul_linear_le_one {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b : ℕ) :
    (1 - p) ^ b * (1 + (b : ℝ) * p) ≤ 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
    have hstep : (1 - p) * (1 + ((b + 1 : ℕ) : ℝ) * p) ≤ 1 + (b : ℝ) * p := by
      push_cast
      nlinarith [mul_nonneg hb (sq_nonneg p), sq_nonneg p]
    calc
      _ = (1 - p) ^ b * ((1 - p) * (1 + ((b + 1 : ℕ) : ℝ) * p)) := by
        rw [pow_succ]; ring
      _ ≤ (1 - p) ^ b * (1 + (b : ℝ) * p) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg (sub_nonneg.mpr hp₁) _)
      _ ≤ 1 := ih

/-- Small avoidance regions and large hit regions have uniformly positive event mass. -/
theorem bernoulli_hit_avoid_mass_lower {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (a b : ℕ) (ha : (a : ℝ) * p ≤ 1 / 2) (hb : 1 / 4 ≤ (b : ℝ) * p) :
    (1 / 10 : ℝ) ≤ (1 - p) ^ a * (1 - (1 - p) ^ b) := by
  have havoid : (1 / 2 : ℝ) ≤ (1 - p) ^ a := by
    have h := one_add_mul_le_pow (a := -p) (by linarith : (-2 : ℝ) ≤ -p) a
    simp only [← sub_eq_add_neg] at h
    nlinarith
  have hpow : 0 ≤ (1 - p) ^ b := pow_nonneg (by linarith) _
  have hhit : (1 / 5 : ℝ) ≤ 1 - (1 - p) ^ b := by
    have h := bernoulli_pow_mul_linear_le_one hp hp₁ b
    have hh := mul_le_mul_of_nonneg_left hb hpow
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr havoid) (sub_nonneg.mpr hhit)]

noncomputable def separationProbability (m : ℕ) : ℝ := 1 / (2 * (m : ℝ))

theorem separationProbability_pos {m : ℕ} (hm : 0 < m) : 0 < separationProbability m := by
  unfold separationProbability
  positivity

theorem separationProbability_le_one {m : ℕ} (hm : 0 < m) : separationProbability m ≤ 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold separationProbability
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr
  linarith

theorem separationProbability_mass_lower {m a b : ℕ} (hm : 0 < m)
    (ha : a ≤ m) (hb : m ≤ 2 * b) :
    (1 / 10 : ℝ) ≤ (1 - separationProbability m) ^ a *
      (1 - (1 - separationProbability m) ^ b) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply bernoulli_hit_avoid_mass_lower (le_of_lt (separationProbability_pos hm))
    (separationProbability_le_one hm)
  · unfold separationProbability
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr
    have ha' : (a : ℝ) ≤ m := by exact_mod_cast ha
    linarith
  · unfold separationProbability
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mpr
    have hb' : (m : ℝ) ≤ 2 * b := by exact_mod_cast hb
    linarith

end Thesis
