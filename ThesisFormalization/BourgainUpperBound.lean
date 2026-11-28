import ThesisFormalization.BourgainSeparation

/-! # The universal logarithmic Hilbert distortion upper bound

The finite subset map has distortion at most `8*K` when the space has at
most `2^K` points and `K` is positive. Taking one more than the binary
logarithm gives the universal bound `32*log n` for every `n ≥ 2`.
-/

namespace Thesis

theorem bourgainEmbedding_distortionBounds {X : Type*} [Fintype X] [MetricSpace X]
    (K : ℕ) (hK : 1 ≤ K) (hsize : Fintype.card X ≤ 2 ^ K) :
    DistortionBounds (bourgainEmbedding (X := X) K) (1 / (8 * Real.sqrt K)) (8 * K) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hs : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hk
  have hsq := Real.sq_sqrt hk.le
  have hcancel : (8 * (K : ℝ)) * (1 / (8 * Real.sqrt K)) = Real.sqrt K := by
    field_simp [hs.ne']
    nlinarith
  intro x y
  constructor
  · have h := bourgainEmbedding_dist_sq_lower K hsize x y
    have he : 0 ≤ (K : ℝ) * dist (bourgainEmbedding K x) (bourgainEmbedding K y) ^ 2 :=
      mul_nonneg hk.le (sq_nonneg _)
    have hbound : dist x y ^ 2 ≤
        (8 * Real.sqrt K * dist (bourgainEmbedding K x) (bourgainEmbedding K y)) ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
      nlinarith
    have hd := (sq_le_sq₀ dist_nonneg (show 0 ≤
      8 * Real.sqrt K * dist (bourgainEmbedding K x) (bourgainEmbedding K y) by positivity)).mp hbound
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (show 0 < 8 * Real.sqrt (K : ℝ) by positivity)).mpr
    nlinarith
  · rw [hcancel]
    exact bourgainEmbedding_dist_le K x y

theorem finite_metric_distortion_le_dyadic {X : Type*} [Fintype X] [MetricSpace X]
    (K : ℕ) (hK : 1 ≤ K) (hsize : Fintype.card X ≤ 2 ^ K) :
    euclideanDistortion X ≤ 8 * (K : ℝ) := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hkpos : (0 : ℝ) < K := by linarith
  apply euclideanDistortion_le
  refine ⟨by linarith, bourgainEmbedding K, 1 / (8 * Real.sqrt K), by positivity, ?_⟩
  exact bourgainEmbedding_distortionBounds K hK hsize

theorem bourgain_scale_count_log_le (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogpos : 0 < Real.log 2 := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    htwo.trans (Real.log_le_log (by norm_num) hn')
  have hk0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hk := Real.natLog_le_logb n 2
  rw [Real.logb] at hk
  have hm := (le_div_iff₀ hlogpos).mp hk
  have hl := mul_le_mul_of_nonneg_left htwo hk0
  push_cast
  nlinarith

/-- Bourgain's logarithmic upper bound, with explicit universal constant and threshold. -/
theorem finite_metric_distortion_log_upper (X : Type*) [Fintype X] [MetricSpace X]
    (hn : 2 ≤ Fintype.card X) :
    euclideanDistortion X ≤ 32 * Real.log (Fintype.card X : ℝ) := by
  have hsize : Fintype.card X ≤ 2 ^ (Nat.log 2 (Fintype.card X) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) _).le
  have hb := finite_metric_distortion_le_dyadic (X := X)
    (Nat.log 2 (Fintype.card X) + 1) (by omega) hsize
  have hk := bourgain_scale_count_log_le (Fintype.card X) hn
  linarith

theorem connected_graph_distortion_log_upper {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (hn : 2 ≤ Fintype.card A) :
    euclideanDistortion (GraphMetric G hG) ≤ 32 * Real.log (Fintype.card A : ℝ) := by
  simpa only [GraphMetric.card] using finite_metric_distortion_log_upper
    (GraphMetric G hG) (by simpa only [GraphMetric.card] using hn)

end Thesis
