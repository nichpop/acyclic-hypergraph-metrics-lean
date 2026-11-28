import ThesisFormalization.FiniteHilbertPoincare
import ThesisFormalization.BoundedDegreeGrowth

/-! # Logarithmic distortion lower estimates from graph Poincare inequalities

Bounded degree supplies many far pairs; scalar Poincare supplies the Hilbert
energy upper bound. The graph-existence and scalar Poincare hypotheses here
must be proved for the witnesses in the next construction step. They do not
replace the original C5 lower proposition.
-/

namespace Thesis

variable {A : Type*} [Fintype A]
attribute [local instance] Classical.propDecidable

theorem half_far_hilbert_energy (f : A → HilbertTarget) (x : A) (S : Finset A)
    {t : ℝ} (ht : 0 ≤ t) (hcard : 2 * S.card ≤ Fintype.card A)
    (hfar : ∀ y, y ∉ S → t ≤ dist (f x) (f y)) :
    (Fintype.card A : ℝ) * t ^ 2 ≤ 2 * ∑ y, dist (f x) (f y) ^ 2 := by
  classical
  have hc := Finset.card_add_card_compl S
  have hcount : Fintype.card A ≤ 2 * (Sᶜ).card := by omega
  have hcount' : (Fintype.card A : ℝ) ≤ 2 * ((Sᶜ).card : ℝ) := by exact_mod_cast hcount
  have he : ((Sᶜ).card : ℝ) * t ^ 2 ≤ ∑ y, dist (f x) (f y) ^ 2 := by
    calc
      _ = ∑ _y ∈ Sᶜ, t ^ 2 := by simp
      _ ≤ ∑ y ∈ Sᶜ, dist (f x) (f y) ^ 2 := by
        apply Finset.sum_le_sum
        intro y hy
        exact (sq_le_sq₀ ht dist_nonneg).mpr (hfar y (by simpa using hy))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hcount' (sq_nonneg t)
  linarith

theorem graph_pair_energy_lower_of_degree (G : SimpleGraph A) (hG : G.Connected)
    (d : ℕ) (hd : ∀ x, G.degree x ≤ d) (r : ℕ)
    (hsize : 2 * (d + 1) ^ r ≤ Fintype.card A)
    (f : A → HilbertTarget) {a : ℝ} (ha : 0 ≤ a)
    (hsep : ∀ u v, a * (G.dist u v : ℝ) ≤ dist (f u) (f v)) :
    (Fintype.card A : ℝ) ^ 2 * (a * (r : ℝ)) ^ 2 ≤ 2 * graphPairEnergy f := by
  classical
  have hp (x : A) : (Fintype.card A : ℝ) * (a * (r : ℝ)) ^ 2 ≤
      2 * ∑ y, dist (f x) (f y) ^ 2 := by
    apply half_far_hilbert_energy f x (graphWalkBall G x r) (by positivity)
    · exact (Nat.mul_le_mul_left 2 (graphWalkBall_card_le G d hd r x)).trans hsize
    · intro y hy
      have hr : r ≤ G.dist x y := by
        by_contra h
        exact hy (dist_le_mem_graphWalkBall G hG r x y (by omega))
      have hr' : (r : ℝ) ≤ (G.dist x y : ℝ) := by exact_mod_cast hr
      exact (mul_le_mul_of_nonneg_left hr' ha).trans (hsep x y)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  simpa [graphPairEnergy, pow_two, mul_assoc, ← Finset.mul_sum] using h

theorem graph_edge_energy_le_of_degree (G : SimpleGraph A) (d : ℕ)
    (hd : ∀ x, G.degree x ≤ d) (f : A → HilbertTarget) {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ u v, G.Adj u v → dist (f u) (f v) ≤ L) :
    graphEdgeEnergy G f ≤ (Fintype.card A : ℝ) * (d : ℝ) * L ^ 2 := by
  classical
  have hp (u : A) : (∑ v, if G.Adj u v then dist (f u) (f v) ^ 2 else 0) ≤
      (d : ℝ) * L ^ 2 := by
    calc
      _ ≤ ∑ v, if G.Adj u v then L ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases h : G.Adj u v
        · simp only [h, if_true]
          exact (sq_le_sq₀ dist_nonneg hL).mpr (hedge u v h)
        · simp only [h, if_false, le_refl]
      _ = (G.degree u : ℝ) * L ^ 2 := by
        rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
        simp
      _ ≤ (d : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hd u) (sq_nonneg L)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hp u)
  simpa [graphEdgeEnergy, mul_assoc] using h

theorem graph_poincare_distortion_radius_lower (G : SimpleGraph A) (hG : G.Connected)
    (d : ℕ) (hdpos : 1 ≤ d) (hd : ∀ x, G.degree x ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hP : ScalarGraphPoincare G κ) (r : ℕ)
    (hsize : 2 * (d + 1) ^ r ≤ Fintype.card A) :
    (r : ℝ) / Real.sqrt (2 * κ * d) ≤ euclideanDistortion (GraphMetric G hG) := by
  have hn : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hG.nonempty)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : 0 < 2 * κ * (d : ℝ) := by positivity
  have hs : 0 < Real.sqrt (2 * κ * d) := Real.sqrt_pos.mpr hc
  apply le_csInf (feasibleDistortions_nonempty _)
  rintro D ⟨hD, f, a, ha, hf⟩
  let g : A → HilbertTarget := fun x => f (⟨x⟩ : GraphMetric G hG)
  have hD0 : 0 ≤ D := le_trans (by norm_num : (0 : ℝ) ≤ 1) hD
  have hsep (u v : A) : a * (G.dist u v : ℝ) ≤ dist (g u) (g v) := by
    simpa only [GraphMetric.dist_eq, g] using (hf (⟨u⟩ : GraphMetric G hG) ⟨v⟩).1
  have hedge (u v : A) (h : G.Adj u v) : dist (g u) (g v) ≤ D * a := by
    simpa only [GraphMetric.dist_eq, SimpleGraph.dist_eq_one_iff_adj.mpr h,
      Nat.cast_one, mul_one, g] using (hf (⟨u⟩ : GraphMetric G hG) ⟨v⟩).2
  have hl := graph_pair_energy_lower_of_degree G hG d hd r hsize g ha.le hsep
  have hp := scalarGraphPoincare_hilbert hP g
  have he := graph_edge_energy_le_of_degree G d hd g (mul_nonneg hD0 ha.le) hedge
  have hconstraint : ((Fintype.card A : ℝ) ^ 2 * a ^ 2) * (r : ℝ) ^ 2 ≤
      ((Fintype.card A : ℝ) ^ 2 * a ^ 2) * (2 * κ * d * D ^ 2) := by
    calc
      _ = (Fintype.card A : ℝ) ^ 2 * (a * (r : ℝ)) ^ 2 := by ring
      _ ≤ 2 * graphPairEnergy g := hl
      _ ≤ 2 * (κ * (Fintype.card A : ℝ) * graphEdgeEnergy G g) := by linarith
      _ ≤ 2 * (κ * (Fintype.card A : ℝ) *
          ((Fintype.card A : ℝ) * (d : ℝ) * (D * a) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)
      _ = _ := by ring
  have hr := (mul_le_mul_iff_of_pos_left
    (show 0 < (Fintype.card A : ℝ) ^ 2 * a ^ 2 by positivity)).mp hconstraint
  have hsq : (r : ℝ) ^ 2 ≤ (Real.sqrt (2 * κ * d) * D) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hr
  have hrd := (sq_le_sq₀ (Nat.cast_nonneg r) (mul_nonneg hs.le hD0)).mp hsq
  exact (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hrd)

theorem poincare_distortion_lower_constant_pos (d : ℕ) (hd : 1 ≤ d)
    (κ : ℝ) (hκ : 0 < κ) :
    0 < (1 / (4 * Real.log (d + 1 : ℝ) * Real.sqrt (2 * κ * d))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : (1 : ℝ) < (d + 1 : ℝ) := by linarith
  have hl := Real.log_pos hb
  have hs : 0 < Real.sqrt (2 * κ * d) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- An explicit logarithmic lower bound for every bounded-degree Poincare graph. -/
theorem graph_poincare_distortion_log_lower (G : SimpleGraph A) (hG : G.Connected)
    (d : ℕ) (hdpos : 1 ≤ d) (hd : ∀ x, G.degree x ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hP : ScalarGraphPoincare G κ) (hsize : (d + 1) ^ 4 ≤ Fintype.card A) :
    (1 / (4 * Real.log (d + 1 : ℝ) * Real.sqrt (2 * κ * d))) *
        Real.log (Fintype.card A : ℝ) ≤ euclideanDistortion (GraphMetric G hG) := by
  let n := Fintype.card A
  let b := d + 1
  let m := Nat.log b n
  let r := m / 2
  have hb : 1 < b := by dsimp [b]; omega
  have hn : 0 < n := (by positivity : 0 < b ^ 4).trans_le hsize
  have hm : 4 ≤ m := Nat.le_log_of_pow_le hb hsize
  have hrad : r + 1 ≤ m := by dsimp [r]; omega
  have hball : 2 * (d + 1) ^ r ≤ Fintype.card A := by
    change 2 * b ^ r ≤ n
    calc
      _ ≤ b * b ^ r := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ (r + 1) := by rw [pow_succ]; ring
      _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hrad
      _ ≤ n := Nat.pow_log_le_self b hn.ne'
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hbpos := Real.log_pos hbR
  have hlog : Real.log (n : ℝ) ≤ 4 * (r : ℝ) * Real.log (b : ℝ) := by
    have hpow := (Nat.lt_pow_succ_log_self hb n).le
    have hh := Real.log_le_log (by exact_mod_cast hn : (0 : ℝ) < n)
      (show (n : ℝ) ≤ (b : ℝ) ^ (m + 1) by exact_mod_cast hpow)
    rw [Real.log_pow] at hh
    have hmR : ((m + 1 : ℕ) : ℝ) ≤ 4 * (r : ℝ) := by
      exact_mod_cast (show m + 1 ≤ 4 * r by dsimp [r]; omega)
    exact hh.trans (mul_le_mul_of_nonneg_right hmR hbpos.le)
  have hl := graph_poincare_distortion_radius_lower G hG d hdpos hd hκ hP r hball
  rw [one_div_mul_eq_div]
  have hbcast : (b : ℝ) = (d : ℝ) + 1 := by simp [b]
  rw [← hbcast]
  change Real.log (n : ℝ) / (4 * Real.log (b : ℝ) * Real.sqrt (2 * κ * d)) ≤ _
  calc
    _ = (Real.log (n : ℝ) / (4 * Real.log (b : ℝ))) / Real.sqrt (2 * κ * d) := by
      rw [div_div]
    _ ≤ (r : ℝ) / Real.sqrt (2 * κ * d) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply (div_le_iff₀ (by positivity : 0 < 4 * Real.log (b : ℝ))).mpr
      nlinarith [hlog]
    _ ≤ _ := hl

end Thesis
