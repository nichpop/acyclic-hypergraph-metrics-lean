import ThesisFormalization.FiniteMetricQuantiles
import ThesisFormalization.BernoulliSeparationProbability
import ThesisFormalization.MultiscaleSubsetEmbeddings

/-! # Multiscale separation for the finite subset-distance embedding

Pair-dependent point-count radii certify the lower bound for a single,
pair-independent map. All regions, sampling probabilities, and scalar gaps
are constructed here; there is no assumed separation input.
-/

namespace Thesis

variable {X : Type*} [Fintype X] [MetricSpace X]

noncomputable def pairQuantileRadius (x y : X) (k : ℕ) : ℝ :=
  min (dist x y / 2) (max (quantileRadius x k) (quantileRadius y k))

theorem pairQuantileRadius_nonneg (x y : X) (k : ℕ) : 0 ≤ pairQuantileRadius x y k :=
  le_min (by positivity) (le_max_of_le_left (quantileRadius_nonneg x k))

theorem pairQuantileRadius_le_half (x y : X) (k : ℕ) :
    pairQuantileRadius x y k ≤ dist x y / 2 := min_le_left _ _

theorem pairQuantileRadius_mono (x y : X) : Monotone (pairQuantileRadius x y) := by
  intro k l hkl
  exact min_le_min_left _ (max_le_max (quantileRadius_mono x hkl) (quantileRadius_mono y hkl))

@[simp] theorem pairQuantileRadius_one (x y : X) : pairQuantileRadius x y 1 = 0 := by
  simp only [pairQuantileRadius, quantileRadius_one, max_self]
  exact min_eq_right (by positivity)

theorem pairQuantileRadius_terminal (x y : X) {k : ℕ} (hk : Fintype.card X ≤ k) :
    pairQuantileRadius x y k = dist x y / 2 := by
  apply min_eq_left
  have h := dist_le_quantileRadius_of_card_le x y hk
  have h' := le_max_left (quantileRadius x k) (quantileRadius y k)
  linarith [show (0 : ℝ) ≤ dist x y from dist_nonneg]

theorem pairQuantileRadius_eq_max (x y : X) {k : ℕ}
    (h : pairQuantileRadius x y k < dist x y / 2) :
    pairQuantileRadius x y k = max (quantileRadius x k) (quantileRadius y k) := by
  unfold pairQuantileRadius at *
  rcases le_total (max (quantileRadius x k) (quantileRadius y k)) (dist x y / 2) with hle | hle
  · exact min_eq_right hle
  · rw [min_eq_left hle] at h
    exact (lt_irrefl _ h).elim

theorem finite_ball_hit_avoid_energy {m : ℕ} (hm : 0 < m) (x y : X) {r R : ℝ}
    (hrR : r ≤ R) (hspan : r + R ≤ dist x y)
    (hsmall : (finiteOpenBall y R).card ≤ m)
    (hlarge : m ≤ 2 * (finiteClosedBall x r).card) :
    (1 / 10 : ℝ) * (R - r) ^ 2 ≤
      dist (bernoulliSubsetEmbedding (separationProbability m) x)
        (bernoulliSubsetEmbedding (separationProbability m) y) ^ 2 := by
  classical
  have hdis : Disjoint (finiteOpenBall y R) (finiteClosedBall x r) := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    have hA := (mem_finiteOpenBall _ _ _).mp hzA
    have hB := (mem_finiteClosedBall _ _ _).mp hzB
    have ht := dist_triangle x z y
    rw [dist_comm z y] at ht
    linarith
  have he := bernoulliSubsetEmbedding_hit_avoid_lower
    (le_of_lt (separationProbability_pos hm)) (separationProbability_le_one hm)
    x y (finiteOpenBall y R) (finiteClosedBall x r) hdis hrR
    (fun z hz => (mem_finiteClosedBall _ _ _).mp hz)
    (fun z hz => (mem_finiteOpenBall _ _ _).mpr hz)
  exact (mul_le_mul_of_nonneg_right (separationProbability_mass_lower hm hsmall hlarge)
    (sq_nonneg (R - r))).trans he

noncomputable def bourgainScaleProbability (i : ℕ) : ℝ :=
  separationProbability (2 ^ (i + 1))

theorem bourgainScaleProbability_pos (i : ℕ) : 0 < bourgainScaleProbability i :=
  separationProbability_pos (by positivity)

theorem bourgainScaleProbability_le_one (i : ℕ) : bourgainScaleProbability i ≤ 1 :=
  separationProbability_le_one (by positivity)

/-- Each successive pair-radius gap is detected at its fixed dyadic sampling scale. -/
theorem bourgainScale_gap_energy (x y : X) (i : ℕ) :
    (1 / 10 : ℝ) *
      (pairQuantileRadius x y (2 ^ (i + 1)) - pairQuantileRadius x y (2 ^ i)) ^ 2 ≤
      dist (bernoulliSubsetEmbedding (bourgainScaleProbability i) x)
        (bernoulliSubsetEmbedding (bourgainScaleProbability i) y) ^ 2 := by
  classical
  let r := pairQuantileRadius x y (2 ^ i)
  let R := pairQuantileRadius x y (2 ^ (i + 1))
  have hrR : r ≤ R := pairQuantileRadius_mono x y (Nat.pow_le_pow_right (by norm_num) (by omega))
  by_cases hzero : R = r
  · change (1 / 10 : ℝ) * (R - r) ^ 2 ≤ _
    rw [hzero, sub_self, zero_pow (by norm_num), mul_zero]
    exact sq_nonneg _
  have hlt : r < R := lt_of_le_of_ne hrR (Ne.symm hzero)
  have hrhalf : r < dist x y / 2 := hlt.trans_le (pairQuantileRadius_le_half x y _)
  have hrmax := pairQuantileRadius_eq_max x y hrhalf
  have hcount : 2 ^ i ≤ Fintype.card X := by
    by_contra h
    have ht := pairQuantileRadius_terminal x y (le_of_not_ge h)
    exact (ne_of_lt hrhalf) ht
  have hnear (z : X) (hz : z = x ∨ z = y) :
      2 ^ i ≤ (finiteClosedBall z r).card := by
    have hq : quantileRadius z (2 ^ i) ≤ r := by
      rw [show r = max (quantileRadius x (2 ^ i)) (quantileRadius y (2 ^ i)) from hrmax]
      rcases hz with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hc := quantileRadius_card z (2 ^ i)
    rw [min_eq_left hcount] at hc
    exact hc.trans (Finset.card_le_card (finiteClosedBall_mono z hq))
  have hspan : r + R ≤ dist x y := by
    have h₁ := pairQuantileRadius_le_half x y (2 ^ i)
    have h₂ := pairQuantileRadius_le_half x y (2 ^ (i + 1))
    change r ≤ _ at h₁
    change R ≤ _ at h₂
    linarith
  have hsmall (z : X) (hz : R ≤ quantileRadius z (2 ^ (i + 1))) :
      (finiteOpenBall z R).card ≤ 2 ^ (i + 1) := by
    have hsub : finiteOpenBall z R ⊆ finiteOpenBall z (quantileRadius z (2 ^ (i + 1))) := by
      intro w hw
      exact (mem_finiteOpenBall _ _ _).mpr (((mem_finiteOpenBall _ _ _).mp hw).trans_le hz)
    exact (Finset.card_le_card hsub).trans
      (Nat.le_of_lt (quantileRadius_open_card_lt z (by positivity)))
  have hlarge (z : X) (hz : z = x ∨ z = y) :
      2 ^ (i + 1) ≤ 2 * (finiteClosedBall z r).card := by
    rw [pow_succ]
    have h := hnear z hz
    omega
  have hRmax : R ≤ max (quantileRadius x (2 ^ (i + 1))) (quantileRadius y (2 ^ (i + 1))) :=
    min_le_right _ _
  rcases le_total (quantileRadius x (2 ^ (i + 1))) (quantileRadius y (2 ^ (i + 1))) with hxy | hyx
  · rw [max_eq_right hxy] at hRmax
    exact finite_ball_hit_avoid_energy (by positivity) x y hrR hspan
      (hsmall y hRmax) (hlarge x (Or.inl rfl))
  · rw [max_eq_left hyx] at hRmax
    have h := finite_ball_hit_avoid_energy (by positivity) y x hrR
      (by simpa [dist_comm] using hspan) (hsmall x hRmax) (hlarge y (Or.inr rfl))
    simpa only [r, R, bourgainScaleProbability, dist_comm] using h

noncomputable def bourgainEmbedding (K : ℕ) (x : X) : HilbertTarget :=
  multiscaleSubsetEmbedding (fun i : Fin K => bourgainScaleProbability i.val) x

theorem bourgainEmbedding_dist_le (K : ℕ) (x y : X) :
    dist (bourgainEmbedding K x) (bourgainEmbedding K y) ≤ Real.sqrt K * dist x y := by
  simpa only [bourgainEmbedding, Fintype.card_fin] using
    multiscaleSubsetEmbedding_dist_le (fun i : Fin K => bourgainScaleProbability i.val)
      (fun i => le_of_lt (bourgainScaleProbability_pos i.val))
      (fun i => bourgainScaleProbability_le_one i.val) x y

theorem pairQuantileRadius_gap_sum (K : ℕ) (x y : X) :
    (∑ i : Fin K, (pairQuantileRadius x y (2 ^ (i.val + 1)) -
      pairQuantileRadius x y (2 ^ i.val))) = pairQuantileRadius x y (2 ^ K) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    pairQuantileRadius x y (2 ^ (j + 1)) - pairQuantileRadius x y (2 ^ j)) K,
    Finset.sum_range_sub (fun j => pairQuantileRadius x y (2 ^ j)) K]
  simp

/-- The all-pairs lower energy bound, with no geometric separation hypothesis. -/
theorem bourgainEmbedding_dist_sq_lower (K : ℕ) (hsize : Fintype.card X ≤ 2 ^ K) (x y : X) :
    dist x y ^ 2 ≤ 40 * (K : ℝ) * dist (bourgainEmbedding K x) (bourgainEmbedding K y) ^ 2 := by
  have h := multiscaleSubsetEmbedding_gap_sum_lower
    (fun i : Fin K => bourgainScaleProbability i.val)
    (fun i => le_of_lt (bourgainScaleProbability_pos i.val))
    (fun i => bourgainScaleProbability_le_one i.val) x y
    (fun i : Fin K => pairQuantileRadius x y (2 ^ (i.val + 1)) -
      pairQuantileRadius x y (2 ^ i.val))
    (fun i => sub_nonneg.mpr (pairQuantileRadius_mono x y
      (Nat.pow_le_pow_right (by norm_num) (by omega))))
    (c := 1 / 10) (by norm_num)
    (by rw [pairQuantileRadius_gap_sum, pairQuantileRadius_terminal x y hsize])
    (fun i => bourgainScale_gap_energy x y i.val)
  change (1 / 10 : ℝ) * dist x y ^ 2 ≤
    4 * (Fintype.card (Fin K) : ℝ) * dist (bourgainEmbedding K x) (bourgainEmbedding K y) ^ 2 at h
  rw [Fintype.card_fin] at h
  nlinarith

end Thesis
