import ThesisFormalization.External.AKS.Graph.Regular
import ThesisFormalization.FiniteHilbertPoincare

/-! # From rotation-map spectral expanders to simple Poincare graphs

Loops are discarded and parallel edges are identified. The simple graph has
degree at most the number of ports. A spectral contraction at most 15/16
implies the project's scalar Poincare inequality with constant 512.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

def regularSimpleGraph {n d : ℕ} (G : RegularGraph n d) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i, G.neighbor u i = v
  symm.symm u v h := by
    refine ⟨h.1.symm, ?_⟩
    obtain ⟨i, hi⟩ := h.2
    refine ⟨G.reversePort u i, ?_⟩
    rw [← hi]
    exact G.neighbor_reversePort u i
  loopless.irrefl u h := h.1 rfl

theorem regularSimpleGraph_degree_le {n d : ℕ} (G : RegularGraph n d) (u : Fin n) :
    (regularSimpleGraph G).degree u ≤ d := by
  classical
  have hsub : (regularSimpleGraph G).neighborFinset u ⊆ Finset.univ.image (G.neighbor u) := by
    intro v hv
    obtain ⟨i, hi⟩ := ((regularSimpleGraph G).mem_neighborFinset u v).mp hv |>.2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem scalarGraphPoincare_connected {A : Type*} [Fintype A] {G : SimpleGraph A}
    {κ : ℝ} (hP : ScalarGraphPoincare G κ) (hA : Nonempty A) : G.Connected := by
  classical
  letI : Nonempty A := hA
  refine ⟨?_⟩
  intro x y
  by_contra hxy
  let f : A → ℝ := fun z => if G.Reachable x z then 0 else 1
  have hedge (u v : A) (h : G.Adj u v) : f u = f v := by
    have he : G.Reachable x u ↔ G.Reachable x v :=
      ⟨fun hu => hu.trans h.reachable, fun hv => hv.trans h.symm.reachable⟩
    simp only [f, he]
  have he : graphEdgeEnergy G f = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    by_cases h : G.Adj u v
    · simp [h, hedge u v h]
    · simp only [h, ite_false]
  have hpair : 1 ≤ graphPairEnergy f := by
    have h₁ := Finset.single_le_sum (s := Finset.univ)
      (fun v _ => sq_nonneg (dist (f x) (f v))) (Finset.mem_univ y)
    have h₂ := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : A => ∑ v : A, dist (f u) (f v) ^ 2)
      (fun u _ => Finset.sum_nonneg (s := Finset.univ) (fun v _ => sq_nonneg (dist (f u) (f v))))
      (Finset.mem_univ x)
    have hdist : dist (f x) (f y) ^ 2 = 1 := by
      simp [f, hxy, SimpleGraph.Reachable.rfl]
    rw [hdist] at h₁
    exact h₁.trans h₂
  have hp := hP f
  rw [he, mul_zero] at hp
  linarith

theorem scalar_pair_energy_of_sum_zero {n : ℕ} (f : Fin n → ℝ) (hf : ∑ v, f v = 0) :
    graphPairEnergy f = 2 * (n : ℝ) * ∑ v, f v ^ 2 := by
  simp only [graphPairEnergy, Real.dist_eq, sq_abs]
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hf, mul_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem scalar_pair_energy_centered {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n)) :
    graphPairEnergy (fun v => f v) = 2 * (n : ℝ) * ‖f - meanCLM n f‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let g := f - meanCLM n f
  have hz : ∑ v : Fin n, g v = 0 := by
    simp only [g, PiLp.sub_apply, meanCLM_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn', sub_self]
  have he : graphPairEnergy (fun v => f v) = graphPairEnergy (fun v => g v) := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    simp only [g, PiLp.sub_apply, meanCLM_apply, Real.dist_eq, sq_abs]
    congr 1
    ring
  rw [he, scalar_pair_energy_of_sum_zero _ hz, ← EuclideanSpace.real_norm_sq_eq g]

theorem regular_walk_deviation_energy {n d : ℕ} (G : RegularGraph n d) (hd : 0 < d)
    (f : EuclideanSpace ℝ (Fin n)) :
    ‖f - G.walkCLM f‖ ^ 2 ≤ graphEdgeEnergy (regularSimpleGraph G) (fun v => f v) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let R := fun u : Fin n => ∑ v : Fin n,
    if (regularSimpleGraph G).Adj u v then (f u - f v) ^ 2 else 0
  have hR (u : Fin n) : 0 ≤ R u :=
    Finset.sum_nonneg (fun v _ => by split_ifs <;> positivity)
  have hslot (u : Fin n) (i : Fin d) : (f u - f (G.neighbor u i)) ^ 2 ≤ R u := by
    by_cases h : G.neighbor u i = u
    · simpa [h] using hR u
    · have ha : (regularSimpleGraph G).Adj u (G.neighbor u i) := ⟨Ne.symm h, ⟨i, rfl⟩⟩
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun v => if (regularSimpleGraph G).Adj u v then (f u - f v) ^ 2 else 0)
        (fun v _ => by split_ifs <;> positivity) (Finset.mem_univ (G.neighbor u i))
      simpa only [ha, ite_true] using hs
  have hrow (u : Fin n) : (f u - G.walkCLM f u) ^ 2 ≤ R u := by
    have hc := @sq_sum_le_card_mul_sum_sq (Fin d) ℝ _ _ _ _
      Finset.univ (fun i : Fin d => f u - f (G.neighbor u i))
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hslot u i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hm := mul_le_mul_of_nonneg_left hb hd'.le
    have havg : f u - G.walkCLM f u = (∑ i : Fin d, (f u - f (G.neighbor u i))) / d := by
      simp only [RegularGraph.walkCLM_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [havg, div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hd')).mpr
    nlinarith
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [PiLp.sub_apply, graphEdgeEnergy, Real.dist_eq, sq_abs] using
    (Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u))

theorem regularSimpleGraph_poincare {n d : ℕ} (G : RegularGraph n d)
    (hn : 0 < n) (hd : 0 < d) (hgap : spectralGap G ≤ 15 / 16) :
    ScalarGraphPoincare (regularSimpleGraph G) 512 := by
  intro f
  let F : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  let g := F - meanCLM n F
  let T := G.walkCLM - meanCLM n
  have hPP : meanCLM n (meanCLM n F) = meanCLM n F :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L F)
      (meanCLM_idempotent n)
  have hTg : T g = G.walkCLM F - meanCLM n F := by
    simp only [T, g, ContinuousLinearMap.sub_apply, map_sub, walkCLM_comp_meanCLM G hd F,
      hPP, sub_self, sub_zero]
  have hdiff : g - T g = F - G.walkCLM F := by rw [hTg]; dsimp [g]; abel
  have hbound : ‖T g‖ ≤ (15 / 16 : ℝ) * ‖g‖ :=
    (T.le_opNorm g).trans (mul_le_mul_of_nonneg_right hgap (norm_nonneg g))
  have ht := norm_add_le (g - T g) (T g)
  rw [sub_add_cancel, hdiff] at ht
  have hg : ‖g‖ ≤ 16 * ‖F - G.walkCLM F‖ := by linarith
  have hgsq := (sq_le_sq₀ (norm_nonneg g) (show 0 ≤ 16 * ‖F - G.walkCLM F‖ by positivity)).mpr hg
  have he := regular_walk_deviation_energy G hd F
  have hp := scalar_pair_energy_centered hn F
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  change graphPairEnergy f ≤ 512 * (Fintype.card (Fin n) : ℝ) * graphEdgeEnergy (regularSimpleGraph G) f
  rw [Fintype.card_fin]
  have hcenter : ‖g‖ ^ 2 ≤ 256 * graphEdgeEnergy (regularSimpleGraph G) f := by
    change ‖F - G.walkCLM F‖ ^ 2 ≤ graphEdgeEnergy (regularSimpleGraph G) f at he
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hcenter (show 0 ≤ 2 * (n : ℝ) by positivity)
  change graphPairEnergy f = 2 * (n : ℝ) * ‖g‖ ^ 2 at hp
  nlinarith

end Thesis
