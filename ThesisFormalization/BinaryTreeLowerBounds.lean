import ThesisFormalization.BinaryTreeHilbertLowerBound

/-!
# Exact-size lower bounds and bounded-rank realizations

C4 is supplied internally by the checked binary-tree depth lower bound.
The primary exact-size and bounded-rank results have no classical-input
hypotheses. General alternative-bound reductions remain available separately.
-/

namespace Thesis

/-- Convert the dyadic depth estimate to the genuine log-log rate. -/
theorem treeDistortionRate_le_depth_rate (n h : ℕ) (hn : 2 ≤ n) (hh : 2 ≤ h)
    (hpow : n < 2 ^ (h + 2)) :
    treeDistortionRate n ≤ 2 * Real.sqrt (Real.log (h : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hp : (n : ℝ) ≤ (2 : ℝ) ^ (h + 2) := by exact_mod_cast hpow.le
  have hl := Real.log_le_log hnpos hp
  rw [Real.log_pow] at hl
  push_cast at hl
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ (h : ℝ) + 2)
  have hlogn : Real.log (n : ℝ) ≤ 2 * (h : ℝ) := by nlinarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hll := Real.log_le_log (Real.log_pos hn1) hlogn
  rw [Real.log_mul (by norm_num) hhpos.ne'] at hll
  have hlogh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hh2
  have hll' : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log (h : ℝ) := by linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  calc
    treeDistortionRate n ≤ Real.sqrt (2 * Real.log (h : ℝ)) := Real.sqrt_le_sqrt hll'
    _ = Real.sqrt 2 * Real.sqrt (Real.log (h : ℝ)) := Real.sqrt_mul (by norm_num) _
    _ ≤ 2 * Real.sqrt (Real.log (h : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)

/-- Transfer any quantitative binary depth bound to the exact-size padded tree. -/
theorem paddedTree_distortion_lower_of_depthBound {b : ℝ} (hb : 0 < b) {h₀ : ℕ} (hh₀ : 2 ≤ h₀)
    (hBinary : ∀ h, h₀ ≤ h → b * Real.sqrt (Real.log (h : ℝ)) ≤
      euclideanDistortion (GraphMetric (binaryTree h) (binaryTree_isTree h).connected))
    (n : ℕ) (hsize : binaryTreeSize h₀ ≤ n) :
    (b / 2) * treeDistortionRate n ≤
      euclideanDistortion (GraphMetric (paddedTree n)
        (paddedTree_isTree n ((binaryTreeSize_pos h₀).trans_le hsize)).connected) := by
  have hn : 0 < n := (binaryTreeSize_pos h₀).trans_le hsize
  have hd := paddedDepth_ge_of_size_le h₀ n hsize
  have hn2 : 2 ≤ n := by have := binaryTreeSize_ge h₀; omega
  have hr := treeDistortionRate_le_depth_rate n (paddedDepth n) hn2 (by omega)
    (paddedDepth_pow_bound n)
  calc
    (b / 2) * treeDistortionRate n ≤ b * Real.sqrt (Real.log (paddedDepth n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ b / 2)
      nlinarith
    _ ≤ euclideanDistortion (GraphMetric (binaryTree (paddedDepth n))
        (binaryTree_isTree _).connected) := hBinary _ hd
    _ ≤ euclideanDistortion (GraphMetric (paddedTree n)
        (paddedTree_isTree n hn).connected) := binaryTree_distortion_le_padded n hn

/-- Retained reduction for alternative depth-form lower-bound inputs. -/
theorem paddedTree_distortion_uniform_lower_of_input (hBinary : BinaryTreeHilbertLowerBoundInput) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n (hn : 0 < n), N ≤ n →
      c * treeDistortionRate n ≤
        euclideanDistortion (GraphMetric (paddedTree n) (paddedTree_isTree n hn).connected) := by
  obtain ⟨b, hb, h₀, hh₀, hB⟩ := hBinary
  refine ⟨b / 2, by positivity, binaryTreeSize h₀, ?_, ?_⟩
  · have := binaryTreeSize_ge h₀
    omega
  · intro n hn hsize
    exact paddedTree_distortion_lower_of_depthBound hb hh₀ hB n hsize

/-- The padded tree has distortion at least sqrt(log(log n))/16 for n at least 31. -/
theorem paddedTree_distortion_lower (n : ℕ) (hsize : 31 ≤ n) :
    (1 / 16 : ℝ) * treeDistortionRate n ≤
      euclideanDistortion (GraphMetric (paddedTree n)
        (paddedTree_isTree n (by omega)).connected) := by
  have hn : binaryTreeSize 4 ≤ n := by simpa [binaryTreeSize] using hsize
  simpa only [show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] using
    paddedTree_distortion_lower_of_depthBound
      (b := 1 / 8) (by norm_num) (h₀ := 4) (by norm_num)
      (fun h hh => binaryTree_distortion_depth_lower h hh) n hn

/-- A uniform exact-size lower bound, with C4 supplied internally. -/
theorem paddedTree_distortion_uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n (hn : 0 < n), N ≤ n →
      c * treeDistortionRate n ≤
        euclideanDistortion (GraphMetric (paddedTree n) (paddedTree_isTree n hn).connected) := by
  refine ⟨1 / 16, by norm_num, 31, by norm_num, ?_⟩
  intro n hn hsize
  exact paddedTree_distortion_lower n hsize

/-- Realize Q_n at rank at most 3*s+1, retaining every cardinality and the
native isometry. This construction itself is unconditional. -/
theorem exists_paddedTree_realization (n : ℕ) (hn : 0 < n) (s : ℕ) (hs : 0 < s) :
    ∃ (H : FiniteHypergraph (RealizationVertex (Fin n) s))
      (C : (sLineGraph H s).ConnectedComponent),
      IsAlphaAcyclic H ∧ Nat.card H.edges = n ∧ Nat.card C = n ∧
      H.rank ≤ 3 * s + 1 ∧
      Nonempty (GraphMetric (paddedTree n) (paddedTree_isTree n hn).connected ≃ᵢ
        NativeMetric H s C) := by
  classical
  let Q := paddedTree n
  have hQ := paddedTree_isTree n hn
  let H := treeRealization Q s
  let C := (sLineGraph H s).connectedComponentMk (realizationEquiv Q s ⟨0, hn⟩)
  have hconn := (treeRealizationIso Q s hs).connected_iff.mp hQ.connected
  have φ := (treeRealizationIso Q s hs).trans (connectedComponentIso hconn C)
  refine ⟨H, C, treeRealization_alphaAcyclic Q hQ s hs, ?_, ?_, ?_,
    ⟨treeRealization_nativeIso Q hQ s hs C⟩⟩
  · change Nat.card (graphRealization Q s).edges = n
    simpa using (Nat.card_congr (realizationEquiv Q s)).symm
  · simpa using (Nat.card_congr φ.toEquiv).symm
  · have hdegree := paddedTree_maxDegree_le n
    have hr := treeRealization_rank_le Q s
    have hm := Nat.mul_le_mul_left s hdegree
    change (treeRealization Q s).rank ≤ 3 * s + 1
    change (treeRealization Q s).rank ≤ 1 + s * Q.maxDegree at hr
    change s * Q.maxDegree ≤ s * 3 at hm
    omega

/-- General bounded-rank transfer for an alternative depth-form lower input. -/
theorem exists_boundedRank_distortion_lower_of_input (hBinary : BinaryTreeHilbertLowerBoundInput) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n, N ≤ n → ∀ s, 0 < s →
      ∃ (H : FiniteHypergraph (RealizationVertex (Fin n) s))
        (C : (sLineGraph H s).ConnectedComponent),
        IsAlphaAcyclic H ∧ Nat.card H.edges = n ∧ Nat.card C = n ∧
        H.rank ≤ 3 * s + 1 ∧ c * treeDistortionRate n ≤
          euclideanDistortion (NativeMetric H s C) := by
  obtain ⟨c, hc, N, hN, hb⟩ := paddedTree_distortion_uniform_lower_of_input hBinary
  refine ⟨c, hc, N, hN, ?_⟩
  intro n hsize s hs
  have hn : 0 < n := by omega
  obtain ⟨H, C, hH, hcard, hCcard, hrank, ⟨φ⟩⟩ := exists_paddedTree_realization n hn s hs
  refine ⟨H, C, hH, hcard, hCcard, hrank, ?_⟩
  rw [← euclideanDistortion_isometryEquiv φ]
  exact hb n hn hsize

/-- Corollary 7.3's numerical family, with no classical-input hypotheses. -/
theorem exists_boundedRank_distortion_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n, N ≤ n → ∀ s, 0 < s →
      ∃ (H : FiniteHypergraph (RealizationVertex (Fin n) s))
        (C : (sLineGraph H s).ConnectedComponent),
        IsAlphaAcyclic H ∧ Nat.card H.edges = n ∧ Nat.card C = n ∧
        H.rank ≤ 3 * s + 1 ∧ c * treeDistortionRate n ≤
          euclideanDistortion (NativeMetric H s C) :=
  exists_boundedRank_distortion_lower_of_input binaryTreeHilbertLowerBoundInput

end Thesis
