import ThesisFormalization.EuclideanDistortion

/-! # Scalar-to-Hilbert transfer of finite graph Poincare inequalities

Both sums use ordered vertex pairs. The edge energy therefore counts each
undirected edge twice. A graph satisfying the scalar inequality also satisfies
the identical inequality for maps into the fixed Hilbert target.
-/

namespace Thesis

variable {A : Type*} [Fintype A]

noncomputable def graphPairEnergy {Y : Type*} [MetricSpace Y] (f : A → Y) : ℝ :=
  ∑ u, ∑ v, dist (f u) (f v) ^ 2

noncomputable def graphEdgeEnergy {Y : Type*} [MetricSpace Y]
    (G : SimpleGraph A) (f : A → Y) : ℝ := by
  classical
  exact ∑ u, ∑ v, if G.Adj u v then dist (f u) (f v) ^ 2 else 0

def ScalarGraphPoincare (G : SimpleGraph A) (κ : ℝ) : Prop :=
  ∀ f : A → ℝ, graphPairEnergy f ≤ κ * (Fintype.card A : ℝ) * graphEdgeEnergy G f

theorem hilbert_dist_sq_hasSum (x y : HilbertTarget) :
    HasSum (fun i : ℕ => (x i - y i) ^ 2) (dist x y ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (x - y)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    lp.coeFn_sub, Pi.sub_apply, dist_eq_norm] using h

theorem hilbert_graph_pair_hasSum (f : A → HilbertTarget) :
    HasSum (fun i : ℕ => graphPairEnergy (fun u => f u i)) (graphPairEnergy f) := by
  have h := hasSum_sum (s := Finset.univ) (fun u _ =>
    hasSum_sum (s := Finset.univ) (fun v _ => hilbert_dist_sq_hasSum (f u) (f v)))
  simpa only [graphPairEnergy, Real.dist_eq, sq_abs] using h

theorem hilbert_graph_edge_hasSum (G : SimpleGraph A) (f : A → HilbertTarget) :
    HasSum (fun i : ℕ => graphEdgeEnergy G (fun u => f u i)) (graphEdgeEnergy G f) := by
  classical
  have hp (u v : A) : HasSum (fun i : ℕ =>
      if G.Adj u v then (f u i - f v i) ^ 2 else 0)
      (if G.Adj u v then dist (f u) (f v) ^ 2 else 0) := by
    by_cases h : G.Adj u v
    · simpa only [h, if_true] using hilbert_dist_sq_hasSum (f u) (f v)
    · simp only [h, if_false]
      exact hasSum_zero
  have h := hasSum_sum (s := Finset.univ) (fun u _ =>
    hasSum_sum (s := Finset.univ) (fun v _ => hp u v))
  simpa only [graphEdgeEnergy, Real.dist_eq, sq_abs] using h

theorem scalarGraphPoincare_hilbert {G : SimpleGraph A} {κ : ℝ}
    (hP : ScalarGraphPoincare G κ) (f : A → HilbertTarget) :
    graphPairEnergy f ≤ κ * (Fintype.card A : ℝ) * graphEdgeEnergy G f := by
  exact hasSum_le (fun i => hP (fun u => f u i))
    (hilbert_graph_pair_hasSum f)
    ((hilbert_graph_edge_hasSum G f).mul_left (κ * (Fintype.card A : ℝ)))

end Thesis
