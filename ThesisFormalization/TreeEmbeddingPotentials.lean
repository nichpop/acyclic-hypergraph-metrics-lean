import ThesisFormalization.FiniteHilbertCoordinates

/-!
# Truncated segment potentials for tree embeddings

The input list records lengths of successive monochromatic segments on a
root path. These scalar and finite-coordinate estimates are independent of
the later construction of a monotone coloring of a tree.
-/

namespace Thesis

theorem list_sum_nonneg_of_entries (xs : List ℝ) (h : ∀ a ∈ xs, 0 ≤ a) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- Sum positive parts after subtracting a cumulative prefix penalty. -/
def truncatedLengthSum (ε offset : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: xs => max 0 (a - ε * (offset + a)) + truncatedLengthSum ε (offset + a) xs

theorem truncatedLengthSum_nonneg (ε offset : ℝ) (xs : List ℝ) :
    0 ≤ truncatedLengthSum ε offset xs := by
  induction xs generalizing offset with
  | nil => exact le_rfl
  | cons a xs ih => exact add_nonneg (le_max_left _ _) (ih _)

theorem truncatedLengthSum_append (ε offset : ℝ) (xs ys : List ℝ) :
    truncatedLengthSum ε offset (xs ++ ys) = truncatedLengthSum ε offset xs +
      truncatedLengthSum ε (offset + xs.sum) ys := by
  induction xs generalizing offset with
  | nil => simp [truncatedLengthSum]
  | cons a xs ih => simp [truncatedLengthSum, ih, add_assoc]

theorem truncatedLengthSum_upper {ε : ℝ} (hε : 0 ≤ ε) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) (offset : ℝ) (ho : 0 ≤ offset) :
    truncatedLengthSum ε offset xs ≤ xs.sum := by
  revert offset
  induction xs with
  | nil => intro offset ho; exact le_rfl
  | cons a xs ih =>
    intro offset ho
    have ha : 0 ≤ a := hxs a (by simp)
    have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb => hxs b (by simp [hb])
    have hl := ih ht (offset + a) (add_nonneg ho ha)
    have hm : max 0 (a - ε * (offset + a)) ≤ a := by
      apply max_le ha
      nlinarith [mul_nonneg hε (add_nonneg ho ha)]
    exact add_le_add hm hl

theorem truncatedLengthSum_lower {ε : ℝ} (hε : 0 ≤ ε) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) (offset : ℝ) :
    xs.sum - ε * (xs.length : ℝ) * (offset + xs.sum) ≤ truncatedLengthSum ε offset xs := by
  revert offset
  induction xs with
  | nil => intro offset; simp [truncatedLengthSum]
  | cons a xs ih =>
    intro offset
    have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb => hxs b (by simp [hb])
    have hs := list_sum_nonneg_of_entries xs ht
    have hl := ih ht (offset + a)
    have hm := le_max_right 0 (a - ε * (offset + a))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      truncatedLengthSum]
    nlinarith [mul_nonneg hε hs]

theorem truncatedLengthSum_half_lower {ε : ℝ} (hε : 0 ≤ ε) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) (hsmall : ε * (xs.length : ℝ) ≤ 1 / 2) :
    xs.sum / 2 ≤ truncatedLengthSum ε 0 xs := by
  have hl := truncatedLengthSum_lower hε xs hxs 0
  have hs := list_sum_nonneg_of_entries xs hxs
  have hm := mul_le_mul_of_nonneg_right hsmall hs
  simp only [zero_add] at hl
  nlinarith

noncomputable def treeTruncationParameter (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 1))

theorem treeTruncationParameter_pos (m : ℕ) : 0 < treeTruncationParameter m := by
  unfold treeTruncationParameter
  positivity

theorem treeTruncationParameter_mul_card (m : ℕ) :
    treeTruncationParameter m * (m : ℝ) ≤ 1 / 4 := by
  have hd : 0 < 4 * ((m : ℝ) + 1) := by positivity
  rw [treeTruncationParameter, div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  norm_num
  nlinarith

theorem treeTruncationParameter_le_one (m : ℕ) : treeTruncationParameter m ≤ 1 := by
  have hd : 0 < 4 * ((m : ℝ) + 1) := by positivity
  rw [treeTruncationParameter]
  apply (div_le_iff₀ hd).mpr
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The sum of squared segment coordinates, defined by successive suffixes. -/
def treePotentialEnergy (ε : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: xs => a * truncatedLengthSum ε 0 (a :: xs) + treePotentialEnergy ε xs

theorem treePotentialEnergy_quadratic_lower {ε : ℝ} (hε : 0 ≤ ε) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) (hsmall : ε * (xs.length : ℝ) ≤ 1 / 2) :
    xs.sum ^ 2 / 4 ≤ treePotentialEnergy ε xs := by
  revert hxs hsmall
  induction xs with
  | nil => intro hxs hsmall; simp [treePotentialEnergy]
  | cons a xs ih =>
    intro hxs hsmall
    have ha : 0 ≤ a := hxs a (by simp)
    have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb => hxs b (by simp [hb])
    have htSmall : ε * (xs.length : ℝ) ≤ 1 / 2 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hsmall
      nlinarith
    have htail := ih ht htSmall
    have hhead := mul_le_mul_of_nonneg_left
      (truncatedLengthSum_half_lower hε (a :: xs) hxs hsmall) ha
    simp only [List.sum_cons] at hhead ⊢
    simp only [treePotentialEnergy]
    nlinarith [sq_nonneg a]

noncomputable def treePotentialCoordinates (ε : ℝ) (xs : List ℝ) : Fin xs.length → ℝ :=
  fun i => Real.sqrt (xs.get i * truncatedLengthSum ε 0 (xs.drop i.val))

theorem treePotentialCoordinates_energy (ε : ℝ) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) :
    (∑ i, treePotentialCoordinates ε xs i ^ 2) = treePotentialEnergy ε xs := by
  induction xs with
  | nil => simp [treePotentialEnergy]
  | cons a xs ih =>
    have ha : 0 ≤ a := hxs a (by simp)
    have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb => hxs b (by simp [hb])
    have hh : treePotentialCoordinates ε (a :: xs) 0 ^ 2 =
        a * truncatedLengthSum ε 0 (a :: xs) := by
      simp only [treePotentialCoordinates, List.get_eq_getElem, Fin.val_zero,
        List.getElem_cons_zero, List.drop_zero]
      exact Real.sq_sqrt (mul_nonneg ha (truncatedLengthSum_nonneg _ _ _))
    have hs (i : Fin xs.length) : treePotentialCoordinates ε (a :: xs) i.succ =
        treePotentialCoordinates ε xs i := by
      simp [treePotentialCoordinates]
    change (∑ i : Fin (xs.length + 1), treePotentialCoordinates ε (a :: xs) i ^ 2) = _
    rw [Fin.sum_univ_succ, hh]
    change _ = _ + treePotentialEnergy ε xs
    congr 1
    calc
      (∑ i : Fin xs.length, treePotentialCoordinates ε (a :: xs) i.succ ^ 2) =
          ∑ i : Fin xs.length, treePotentialCoordinates ε xs i ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hs]
      _ = _ := ih ht

theorem treePotentialCoordinates_norm_lower {ε : ℝ} (hε : 0 ≤ ε) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) (hsmall : ε * (xs.length : ℝ) ≤ 1 / 2) :
    xs.sum / 2 ≤ ‖finiteHilbertVector (treePotentialCoordinates ε xs)‖ := by
  have he := (finiteHilbertVector_norm_sq (treePotentialCoordinates ε xs)).trans
    (treePotentialCoordinates_energy ε xs hxs)
  have hl := treePotentialEnergy_quadratic_lower hε xs hxs hsmall
  have hs := list_sum_nonneg_of_entries xs hxs
  have hn := norm_nonneg (finiteHilbertVector (treePotentialCoordinates ε xs))
  nlinarith

theorem treePotentialCoordinates_norm_lower_of_length_le (m : ℕ) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) (hlen : xs.length ≤ m) :
    xs.sum / 2 ≤ ‖finiteHilbertVector (treePotentialCoordinates (treeTruncationParameter m) xs)‖ := by
  have hp := (treeTruncationParameter_pos m).le
  apply treePotentialCoordinates_norm_lower hp xs hxs
  have hcast : (xs.length : ℝ) ≤ m := by exact_mod_cast hlen
  have hm := mul_le_mul_of_nonneg_left hcast hp
  have hb := treeTruncationParameter_mul_card m
  linarith

theorem positivePart_increment {x h : ℝ} (hh : 0 ≤ h) :
    0 ≤ max 0 (x + h) - max 0 x ∧ max 0 (x + h) - max 0 x ≤ h := by
  have hl := max_le_max_left 0 (show x ≤ x + h by linarith)
  have hu : max 0 (x + h) ≤ max 0 x + h := by
    apply max_le
    · linarith [le_max_left 0 x]
    · linarith [le_max_right 0 x]
  exact ⟨by linarith, by linarith⟩

/-- Increasing the last segment by h changes each suffix potential by at most h. -/
theorem truncatedLengthSum_terminal_increment {ε h : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hh : 0 ≤ h) (offset a : ℝ) (xs : List ℝ) :
    0 ≤ truncatedLengthSum ε offset (xs ++ [a + h]) -
      truncatedLengthSum ε offset (xs ++ [a]) ∧
    truncatedLengthSum ε offset (xs ++ [a + h]) -
      truncatedLengthSum ε offset (xs ++ [a]) ≤ h := by
  let b := a - ε * (offset + xs.sum + a)
  let d := (1 - ε) * h
  have hd : 0 ≤ d := mul_nonneg (by linarith) hh
  have hdh : d ≤ h := by dsimp [d]; nlinarith
  have hp := positivePart_increment (x := b) hd
  have he : a + h - ε * (offset + xs.sum + (a + h)) = b + d := by
    dsimp [b, d]; ring
  rw [truncatedLengthSum_append, truncatedLengthSum_append]
  simp only [truncatedLengthSum, add_zero]
  rw [he]
  change 0 ≤ (_ + max 0 (b + d)) - (_ + max 0 b) ∧
    (_ + max 0 (b + d)) - (_ + max 0 b) ≤ h
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

theorem sqrt_increment_energy {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y * (Real.sqrt y - Real.sqrt x) ^ 2 ≤ (y - x) ^ 2 := by
  have hy := hx.trans hxy
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have hnx := Real.sqrt_nonneg x
  have hny := Real.sqrt_nonneg y
  have hfac : y ≤ (Real.sqrt y + Real.sqrt x) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hfac (sq_nonneg (Real.sqrt y - Real.sqrt x))
  have he : (Real.sqrt y + Real.sqrt x) ^ 2 * (Real.sqrt y - Real.sqrt x) ^ 2 =
      (y - x) ^ 2 := by
    rw [← mul_pow]
    congr 1
    nlinarith
  exact he ▸ hm

/-- A denominator-free square-root estimate for fixed segment length. -/
theorem sqrt_product_increment_energy {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t) :
    t * (Real.sqrt (a * t) - Real.sqrt (a * s)) ^ 2 ≤ a * (t - s) ^ 2 := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul ha, ← mul_sub, mul_pow, Real.sq_sqrt ha]
  have hm := mul_le_mul_of_nonneg_left (sqrt_increment_energy hs hst) ha
  nlinarith

/-- Each weighted harmonic term is bounded by a logarithmic increment. -/
theorem fraction_le_log_increment {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a / (b + a) ≤ Real.log (b + a) - Real.log b := by
  have hba : 0 < b + a := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hb hba)
  rw [Real.log_div hb.ne' hba.ne'] at hl
  have he : a / (b + a) + b / (b + a) = 1 := by
    rw [← add_div, add_comm a b, div_self hba.ne']
  linarith

noncomputable def tailHarmonicSum (base : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: xs => a / (base + (a + xs.sum)) + tailHarmonicSum base xs

/-- A finite weighted harmonic sum has a logarithmic bound with no integral. -/
theorem tailHarmonicSum_le_log {base : ℝ} (hb : 0 < base) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, 0 ≤ a) :
    tailHarmonicSum base xs ≤ Real.log (base + xs.sum) - Real.log base := by
  induction xs with
  | nil => simp [tailHarmonicSum]
  | cons a xs ih =>
    have ha : 0 ≤ a := hxs a (by simp)
    have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb' => hxs b (by simp [hb'])
    have hs := list_sum_nonneg_of_entries xs ht
    have hhead := fraction_le_log_increment ha (show 0 < base + xs.sum by linarith)
    have htail := ih ht
    have he : base + (a + xs.sum) = (base + xs.sum) + a := by ring
    change a / (base + (a + xs.sum)) + tailHarmonicSum base xs ≤
      Real.log (base + (a + xs.sum)) - Real.log base
    rw [he]
    linarith

end Thesis
