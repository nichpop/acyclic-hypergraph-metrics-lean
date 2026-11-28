import ThesisFormalization.TreeEdgeEnergy

/-! # The all-pairs Lipschitz estimate for the globally colored tree embedding -/

namespace Thesis

/-- The logarithmic bound in the number of root-path segments, before converting to size. -/
noncomputable def treeEmbeddingLipschitzBound (m : ℕ) : ℝ :=
  16 * Real.sqrt (1 + 2 * Real.log (4 * ((m : ℝ) + 1)))

theorem treeEmbeddingLogEnergy_one_le (m : ℕ) :
    1 ≤ 1 + 2 * Real.log (4 * ((m : ℝ) + 1)) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ 4 * ((m : ℝ) + 1) by linarith)
  linarith

theorem treeEmbeddingLipschitzBound_one_le (m : ℕ) : 1 ≤ treeEmbeddingLipschitzBound m := by
  have hs := Real.sqrt_le_sqrt (treeEmbeddingLogEnergy_one_le m)
  rw [Real.sqrt_one] at hs
  unfold treeEmbeddingLipschitzBound
  linarith

namespace RankedRoot

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

theorem embeddingParameter_reciprocal :
    1 / D.embeddingParameter = 4 * ((D.segmentBudget : ℝ) + 1) := by
  simp [embeddingParameter, treeTruncationParameter]

theorem treeHilbertEmbedding_parent_dist {v : A} (hv : v ≠ D.root) :
    dist (D.treeHilbertEmbedding v) (D.treeHilbertEmbedding (D.parent v)) ≤
      treeEmbeddingLipschitzBound D.segmentBudget := by
  have hε := treeTruncationParameter_pos D.segmentBudget
  have hε₁ := treeTruncationParameter_le_one D.segmentBudget
  have hsmall : D.embeddingParameter * D.segmentBudget ≤ 1 / 2 :=
    (treeTruncationParameter_mul_card D.segmentBudget).trans (by norm_num)
  have h := D.coordinateEnergy_parent_le hε hε₁ hsmall hv
  change D.coordinateEnergy D.embeddingParameter v (D.parent v) ≤
    1 + 2 * Real.log (1 / D.embeddingParameter) at h
  rw [D.embeddingParameter_reciprocal] at h
  have hdist : dist (D.treeHilbertEmbedding v) (D.treeHilbertEmbedding (D.parent v)) ^ 2 =
      256 * D.coordinateEnergy D.embeddingParameter v (D.parent v) := by
    simp only [treeHilbertEmbedding, dist_smul₀, Real.norm_eq_abs,
      mul_pow, finiteHilbertVector_dist_sq, coordinateEnergy]
    norm_num
  have hK : treeEmbeddingLipschitzBound D.segmentBudget ^ 2 =
      256 * (1 + 2 * Real.log (4 * ((D.segmentBudget : ℝ) + 1))) := by
    rw [treeEmbeddingLipschitzBound, mul_pow,
      Real.sq_sqrt ((show (0 : ℝ) ≤ 1 by norm_num).trans
        (treeEmbeddingLogEnergy_one_le D.segmentBudget))]
    norm_num
  have hs : dist (D.treeHilbertEmbedding v) (D.treeHilbertEmbedding (D.parent v)) ^ 2 ≤
      treeEmbeddingLipschitzBound D.segmentBudget ^ 2 := by
    rw [hdist, hK]
    linarith
  exact (sq_le_sq₀ dist_nonneg ((show (0 : ℝ) ≤ 1 by norm_num).trans
    (treeEmbeddingLipschitzBound_one_le D.segmentBudget))).mp hs

theorem treeHilbertEmbedding_adj_dist {a b : A} (hab : D.graph.Adj a b) :
    dist (D.treeHilbertEmbedding a) (D.treeHilbertEmbedding b) ≤
      treeEmbeddingLipschitzBound D.segmentBudget := by
  rcases hab with ⟨ha, hp⟩ | ⟨hb, hp⟩
  · change D.parent a = b at hp
    subst b
    exact D.treeHilbertEmbedding_parent_dist ha
  · change D.parent b = a at hp
    subst a
    rw [dist_comm]
    exact D.treeHilbertEmbedding_parent_dist hb

theorem treeHilbertEmbedding_dist_le (a b : A) :
    dist (D.treeHilbertEmbedding a) (D.treeHilbertEmbedding b) ≤
      treeEmbeddingLipschitzBound D.segmentBudget * (D.graph.dist a b : ℝ) := by
  have hwalk {a b : A} (p : D.graph.Walk a b) :
      dist (D.treeHilbertEmbedding a) (D.treeHilbertEmbedding b) ≤
        treeEmbeddingLipschitzBound D.segmentBudget * (p.length : ℝ) := by
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
      have ht := dist_triangle (D.treeHilbertEmbedding a) (D.treeHilbertEmbedding b)
        (D.treeHilbertEmbedding c)
      have he := D.treeHilbertEmbedding_adj_dist hab
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
  obtain ⟨p, hp⟩ := D.connected.exists_walk_length_eq_dist a b
  simpa only [hp] using hwalk p

end RankedRoot

theorem finite_tree_hilbert_embedding_segment_bounds {A : Type*} [Fintype A]
    {T : SimpleGraph A} (hT : T.IsTree) (r : A) :
    ∃ f : A → HilbertTarget, ∀ a b,
      (T.dist a b : ℝ) ≤ dist (f a) (f b) ∧
      dist (f a) (f b) ≤ treeEmbeddingLipschitzBound (Nat.log 2 (Fintype.card A) + 1) *
        (T.dist a b : ℝ) := by
  let D := treeRootData hT r
  refine ⟨D.treeHilbertEmbedding, ?_⟩
  intro a b
  have hl := D.treeHilbertEmbedding_noncontractive a b
  have hu := D.treeHilbertEmbedding_dist_le a b
  constructor
  · simpa only [D, treeRootData_graph hT r] using hl
  · simpa only [RankedRoot.segmentBudget, D, treeRootData_graph hT r] using hu

theorem finite_tree_distortion_le_segment_bound {A : Type*} [Fintype A]
    {T : SimpleGraph A} (hT : T.IsTree) (r : A) :
    euclideanDistortion (GraphMetric T hT.connected) ≤
      treeEmbeddingLipschitzBound (Nat.log 2 (Fintype.card A) + 1) := by
  obtain ⟨f, hf⟩ := finite_tree_hilbert_embedding_segment_bounds hT r
  apply euclideanDistortion_le
  refine ⟨treeEmbeddingLipschitzBound_one_le _,
    (fun x : GraphMetric T hT.connected => f x.vertex), 1, by norm_num, ?_⟩
  intro x y
  simpa only [one_mul, mul_one, GraphMetric.dist_eq] using hf x.vertex y.vertex

end Thesis
