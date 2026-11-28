import ThesisFormalization.TreeColorPotentials

/-! # The global truncated tree embedding and its lower distance bound -/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

noncomputable def treeCoordinates (ε : ℝ) (v c : A) : ℝ :=
  Real.sqrt (D.colorLength c v * D.colorPotential ε c v)

theorem treeCoordinates_sq (ε : ℝ) (v c : A) :
    D.treeCoordinates ε v c ^ 2 = D.colorLength c v * D.colorPotential ε c v :=
  Real.sq_sqrt (mul_nonneg (D.colorLength_nonneg c v) (D.colorPotential_nonneg ε c v))

theorem treeCoordinates_eq_zero {ε : ℝ} {v c : A} (hc : c ∉ D.colorHeads v) :
    D.treeCoordinates ε v c = 0 := by
  have hz := D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using hc)
  simp [treeCoordinates, hz]

noncomputable def coordinateEnergy (ε : ℝ) (a b : A) : ℝ :=
  ∑ c, (D.treeCoordinates ε a c - D.treeCoordinates ε b c) ^ 2

theorem coordinateEnergy_comm (ε : ℝ) (a b : A) :
    D.coordinateEnergy ε a b = D.coordinateEnergy ε b a := by
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem shared_private_energy_le (ε : ℝ) (a b : A) :
    (D.treeCoordinates ε a (D.pathColor (D.commonAncestor a b)) -
      D.treeCoordinates ε b (D.pathColor (D.commonAncestor a b))) ^ 2 +
    (∑ c ∈ D.privateHeads a b, D.colorLength c a * D.colorPotential ε c a) +
    (∑ c ∈ D.privateHeads b a, D.colorLength c b * D.colorPotential ε c b) ≤
      D.coordinateEnergy ε a b := by
  let c₀ := D.pathColor (D.commonAncestor a b)
  let q := (D.treeCoordinates ε a c₀ - D.treeCoordinates ε b c₀) ^ 2
  have hpoint (c : A) :
      (if c = c₀ then q else 0) +
        (if c ∈ D.privateHeads a b then D.colorLength c a * D.colorPotential ε c a else 0) +
        (if c ∈ D.privateHeads b a then D.colorLength c b * D.colorPotential ε c b else 0) ≤
        (D.treeCoordinates ε a c - D.treeCoordinates ε b c) ^ 2 := by
    by_cases he : c = c₀
    · subst c
      have hca := (D.common_color_mem_heads a b).1
      have hcb := (D.common_color_mem_heads a b).2
      simp [privateHeads, c₀, hca, hcb, q]
    · rw [if_neg he]
      by_cases hca : c ∈ D.privateHeads a b
      · have hcb := (Finset.mem_sdiff.mp hca).2
        have hba : c ∉ D.privateHeads b a := fun h => hcb (Finset.mem_sdiff.mp h).1
        simp [hca, hba, D.treeCoordinates_eq_zero hcb, D.treeCoordinates_sq]
      · by_cases hcb : c ∈ D.privateHeads b a
        · have hba := (Finset.mem_sdiff.mp hcb).2
          simp [hca, hcb, D.treeCoordinates_eq_zero hba, D.treeCoordinates_sq]
        · simp only [if_neg hca, if_neg hcb, add_zero, zero_add]
          exact sq_nonneg _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpoint c)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_mem_eq, coordinateEnergy] using hsum

theorem fork_energy_le (ε : ℝ) (a b : A) (hε : 0 ≤ ε)
    (hsmall : ε * D.segmentBudget ≤ 1 / 2) :
    (D.treeCoordinates ε a (D.pathColor (D.commonAncestor a b)) -
      D.treeCoordinates ε b (D.pathColor (D.commonAncestor a b))) ^ 2 +
      D.privateLength a b ^ 2 / 4 + D.privateLength b a ^ 2 / 4 ≤
      D.coordinateEnergy ε a b := by
  have h := D.shared_private_energy_le ε a b
  have ha := D.privateLength_sq_le_energy hε hsmall a b
  have hb := D.privateLength_sq_le_energy hε hsmall b a
  linarith

theorem graph_dist_sq_le_coordinateEnergy {ε : ℝ} (hε : 0 ≤ ε)
    (hquarter : ε ≤ 1 / 4) (hsmall : ε * D.segmentBudget ≤ 1 / 2) (a b : A) :
    (D.graph.dist a b : ℝ) ^ 2 ≤ 256 * D.coordinateEnergy ε a b := by
  have horient (a b : A)
      (hab : D.colorLength (D.pathColor (D.commonAncestor a b)) b ≤
        D.colorLength (D.pathColor (D.commonAncestor a b)) a) :
      (D.graph.dist a b : ℝ) ^ 2 ≤ 256 * D.coordinateEnergy ε a b := by
    let c := D.pathColor (D.commonAncestor a b)
    have he := Thesis.fork_distance_sq_le_energy hquarter (D.colorLength_nonneg c b) hab
      (D.colorPotential_nonneg ε c a) (D.colorPotential_nonneg ε c b)
      (D.privateLength_nonneg a b) (D.privateLength_nonneg b a)
      (D.colorPotential_head_lower (show ε ≤ 1 by linarith) (D.common_color_mem_heads a b).1)
      (show D.colorPotential ε c b ≤ (1 - ε) * D.colorLength c b + D.privateLength b a by
        simpa only [D.commonAncestor_comm b a] using
          D.common_color_potential_upper hε (show ε ≤ 1 by linarith) b a)
      (D.fork_energy_le ε a b hε hsmall)
    have hd := D.dist_le_shared_private_lengths a b
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hd
    have hn : 0 ≤ (D.graph.dist a b : ℝ) := Nat.cast_nonneg _
    have hf : 0 ≤ D.colorLength c a - D.colorLength c b +
        D.privateLength a b + D.privateLength b a := by
      linarith [D.privateLength_nonneg a b, D.privateLength_nonneg b a]
    have hs := (sq_le_sq₀ hn hf).mpr hd
    exact hs.trans he
  by_cases hab : D.colorLength (D.pathColor (D.commonAncestor a b)) b ≤
      D.colorLength (D.pathColor (D.commonAncestor a b)) a
  · exact horient a b hab
  · have hba : D.colorLength (D.pathColor (D.commonAncestor b a)) a ≤
        D.colorLength (D.pathColor (D.commonAncestor b a)) b := by
      rw [D.commonAncestor_comm b a]
      exact le_of_lt (lt_of_not_ge hab)
    have h := horient b a hba
    rw [SimpleGraph.dist_comm, D.coordinateEnergy_comm ε b a] at h
    exact h

/-- A fixed rescaling makes the global truncated coordinates noncontractive. -/
noncomputable def treeHilbertEmbedding (v : A) : Thesis.HilbertTarget :=
  (16 : ℝ) • Thesis.finiteHilbertVector (D.treeCoordinates D.embeddingParameter v)

theorem treeHilbertEmbedding_noncontractive (a b : A) :
    (D.graph.dist a b : ℝ) ≤ dist (D.treeHilbertEmbedding a) (D.treeHilbertEmbedding b) := by
  have hε := (Thesis.treeTruncationParameter_pos D.segmentBudget).le
  have hquarter := Thesis.treeTruncationParameter_le_quarter D.segmentBudget
  have hsmall : D.embeddingParameter * D.segmentBudget ≤ 1 / 2 :=
    (Thesis.treeTruncationParameter_mul_card D.segmentBudget).trans (by norm_num)
  have h := D.graph_dist_sq_le_coordinateEnergy hε hquarter hsmall a b
  have hdist : dist (D.treeHilbertEmbedding a) (D.treeHilbertEmbedding b) ^ 2 =
      256 * D.coordinateEnergy D.embeddingParameter a b := by
    simp only [treeHilbertEmbedding, dist_smul₀, Real.norm_eq_abs,
      mul_pow, Thesis.finiteHilbertVector_dist_sq, coordinateEnergy]
    norm_num
  change (D.graph.dist a b : ℝ) ^ 2 ≤
    256 * D.coordinateEnergy D.embeddingParameter a b at h
  rw [← hdist] at h
  exact (sq_le_sq₀ (Nat.cast_nonneg _) dist_nonneg).mp h

end Thesis.RankedRoot

namespace Thesis

/-- Every rooted finite tree has the explicit globally colored noncontractive map. -/
theorem finite_tree_noncontractive_hilbert_embedding {A : Type*} [Fintype A]
    {T : SimpleGraph A} (hT : T.IsTree) (r : A) :
    ∃ f : A → HilbertTarget, ∀ a b, (T.dist a b : ℝ) ≤ dist (f a) (f b) := by
  let D := treeRootData hT r
  refine ⟨D.treeHilbertEmbedding, ?_⟩
  intro a b
  have h := D.treeHilbertEmbedding_noncontractive a b
  simpa only [D, treeRootData_graph hT r] using h

end Thesis
