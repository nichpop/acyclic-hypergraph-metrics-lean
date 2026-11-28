import ThesisFormalization.FiniteMetricModels
import ThesisFormalization.BinaryTreeLowerBounds

/-!
# Worst-case native distortion and the main asymptotic theorem

The supremum uses a finite set of graphs on Fin n. Canonical finite ground
witnesses capture all native components, including those on larger universes.
Both estimates and the two-sided main result use the checked C1–C4 proofs
internally and have no classical-input hypotheses.
-/

namespace Thesis

universe u

/-- Connected realizable graphs on a fixed n-element vertex set. -/
abbrev FinLineMetricModel (s n : ℕ) :=
  {G : SimpleGraph (Fin n) // G.Connected ∧ IsLineRealizable.{0, 0} G s}

noncomputable def finLineModelDistortion {s n : ℕ} (M : FinLineMetricModel s n) : ℝ :=
  euclideanDistortion (GraphMetric M.val M.property.1)

def realizableDistortionValues (s n : ℕ) : Set ℝ := Set.range (@finLineModelDistortion s n)

/-- The paper's D_s(n), with the empty n=0 supremum equal to zero. -/
noncomputable def worstCaseDistortion (s n : ℕ) : ℝ := sSup (realizableDistortionValues s n)

theorem realizableDistortionValues_finite (s n : ℕ) :
    (realizableDistortionValues s n).Finite := Set.finite_range _

theorem realizableDistortionValues_bddAbove (s n : ℕ) :
    BddAbove (realizableDistortionValues s n) := (realizableDistortionValues_finite s n).bddAbove

/-- Every ambient universe and every native component contributes a canonical value. -/
theorem nativeDistortion_mem_values {V : Type u} [DecidableEq V] {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) (s n : ℕ) (C : (sLineGraph H s).ConnectedComponent)
    (hcard : Nat.card C = n) :
    euclideanDistortion (NativeMetric H s C) ∈ realizableDistortionValues s n := by
  obtain ⟨G, hG, hrep, ⟨φ⟩⟩ := exists_native_finLineMetricModel hH s n C hcard
  refine ⟨⟨G, hG, hrep⟩, ?_⟩
  exact (euclideanDistortion_isometryEquiv φ).symm

/-- A componentwise formulation using only canonical finite ground types. -/
def nativeDistortionValues (s n : ℕ) : Set ℝ :=
  {d | ∃ m : ℕ, ∃ (H : FiniteHypergraph (Fin m))
      (C : (sLineGraph H s).ConnectedComponent),
      IsAlphaAcyclic H ∧ Nat.card C = n ∧ d = euclideanDistortion (NativeMetric H s C)}

/-- Canonical graph models and componentwise hypergraph witnesses give exactly
the same distortion values. The preceding lemma covers all other universes. -/
theorem realizableDistortionValues_eq_native (s n : ℕ) :
    realizableDistortionValues s n = nativeDistortionValues s n := by
  ext d
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨m, H, C, hH, hcard, ⟨φ⟩⟩ :=
      exists_finNativeComponent M.val M.property.1 M.property.2
    exact ⟨m, H, C, hH, hcard, euclideanDistortion_isometryEquiv φ⟩
  · rintro ⟨m, H, C, hH, hcard, rfl⟩
    exact nativeDistortion_mem_values hH s n C hcard

theorem worstCaseDistortion_eq_componentSup (s n : ℕ) :
    worstCaseDistortion s n = sSup (nativeDistortionValues s n) :=
  congrArg sSup (realizableDistortionValues_eq_native s n)

/-- Exact-size tree realizations make the family nonempty at every positive size. -/
theorem realizableDistortionValues_nonempty (s : ℕ) (hs : 0 < s) (n : ℕ) (hn : 0 < n) :
    (realizableDistortionValues s n).Nonempty := by
  obtain ⟨H, C, hH, _, hcard, _, _⟩ := exists_paddedTree_realization n hn s hs
  exact ⟨_, nativeDistortion_mem_values hH s n C hcard⟩

theorem nativeMetric_distortion_le_worstCase {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (s n : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (hcard : Nat.card C = n) :
    euclideanDistortion (NativeMetric H s C) ≤ worstCaseDistortion s n :=
  le_csSup (realizableDistortionValues_bddAbove s n)
    (nativeDistortion_mem_values hH s n C hcard)

theorem worstCaseDistortion_nonneg (s n : ℕ) : 0 ≤ worstCaseDistortion s n := by
  classical
  by_cases hne : (realizableDistortionValues s n).Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hd0 : 0 ≤ d := by
      obtain ⟨M, rfl⟩ := hd
      exact (show (0 : ℝ) ≤ 1 by norm_num).trans (euclideanDistortion_one_le _)
    exact hd0.trans (le_csSup (realizableDistortionValues_bddAbove s n) hd)
  · have he := Set.not_nonempty_iff_eq_empty.mp hne
    simp [worstCaseDistortion, he]

theorem worstCaseDistortion_one_le (s : ℕ) (hs : 0 < s) (n : ℕ) (hn : 0 < n) :
    1 ≤ worstCaseDistortion s n := by
  obtain ⟨d, hd⟩ := realizableDistortionValues_nonempty s hs n hn
  obtain ⟨M, rfl⟩ := hd
  exact (euclideanDistortion_one_le _).trans
    (le_csSup (realizableDistortionValues_bddAbove s n) ⟨M, rfl⟩)

@[simp] theorem worstCaseDistortion_zero (s : ℕ) : worstCaseDistortion s 0 = 0 := by
  classical
  have he : realizableDistortionValues s 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro d ⟨M, _⟩
    exact Fin.elim0 (Classical.choice M.property.1.nonempty)
  simp [worstCaseDistortion, he]

theorem worstCaseDistortion_singleton (s : ℕ) (hs : 0 < s) : worstCaseDistortion s 1 = 1 := by
  apply le_antisymm _ (worstCaseDistortion_one_le s hs 1 (by omega))
  apply csSup_le (realizableDistortionValues_nonempty s hs 1 (by omega))
  rintro d ⟨M, rfl⟩
  letI : Subsingleton (GraphMetric M.val M.property.1) :=
    ⟨fun x y => GraphMetric.ext (Subsingleton.elim x.vertex y.vertex)⟩
  exact (euclideanDistortion_subsingleton _).le

/-- Universal upper bound for D_s(n), without classical-input hypotheses. -/
theorem worstCaseDistortion_uniform_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ s, 0 < s → ∀ n, N ≤ n →
      worstCaseDistortion s n ≤ C * treeDistortionRate n := by
  obtain ⟨C, hC, N, hN, hb⟩ := duallyChordal_distortion_uniform_upper.{0}
  refine ⟨C, hC, N, hN, ?_⟩
  intro s hs n hsize
  apply csSup_le (realizableDistortionValues_nonempty s hs n (by omega))
  rintro d ⟨M, rfl⟩
  have hDC := (sLineGraph_characterization_proved M.val s hs).mpr M.property.2
  have hu := hb (Fin n) M.val M.property.1 hDC (by simpa using hsize)
  change euclideanDistortion (GraphMetric M.val M.property.1) ≤ C * treeDistortionRate n
  simpa only [Nat.card_fin] using hu

/-- Universal lower bound for D_s(n), without classical-input hypotheses. -/
theorem worstCaseDistortion_uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ s, 0 < s → ∀ n, N ≤ n →
      c * treeDistortionRate n ≤ worstCaseDistortion s n := by
  obtain ⟨c, hc, N, hN, hb⟩ := exists_boundedRank_distortion_lower
  refine ⟨c, hc, N, hN, ?_⟩
  intro s hs n hsize
  obtain ⟨H, C, hH, _, hcard, _, hl⟩ := hb n hsize s hs
  exact hl.trans (nativeMetric_distortion_le_worstCase hH s n C hcard)

/-- The numerical main theorem: constants and threshold precede s and n. -/
theorem worstCaseDistortion_uniform_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ s, 0 < s → ∀ n, N ≤ n →
        c * treeDistortionRate n ≤ worstCaseDistortion s n ∧
        worstCaseDistortion s n ≤ C * treeDistortionRate n := by
  obtain ⟨c, hc, Nₗ, hNₗ, hl⟩ := worstCaseDistortion_uniform_lower
  obtain ⟨C, hC, Nᵤ, hNᵤ, hu⟩ := worstCaseDistortion_uniform_upper
  refine ⟨c, hc, C, hC, max Nₗ Nᵤ, by omega, ?_⟩
  intro s hs n hn
  exact ⟨hl s hs n (by omega), hu s hs n (by omega)⟩

/-- Convert a positive numerical lower bound to Mathlib's big-O in reverse. -/
theorem isBigO_of_eventual_positive_lower (f g : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hb : ∀ᶠ n in Filter.atTop, c * f n ≤ g n) :
    Asymptotics.IsBigO Filter.atTop f g := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨c⁻¹, ?_⟩
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (hf n), Real.norm_eq_abs, abs_of_nonneg (hg n)]
  have hm := mul_le_mul_of_nonneg_left hn (inv_pos.mpr hc).le
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hm

/-- Theorem 7.2, in genuine Mathlib Theta notation, without classical inputs. -/
theorem worstCaseDistortion_isTheta (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (worstCaseDistortion s) treeDistortionRate := by
  obtain ⟨c, hc, C, _, N, _, hb⟩ :=
    worstCaseDistortion_uniform_bounds
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (worstCaseDistortion_nonneg s n),
      abs_of_nonneg (treeDistortionRate_nonneg n)] using (hb s hs n hn).2
  · apply isBigO_of_eventual_positive_lower treeDistortionRate (worstCaseDistortion s)
      c hc treeDistortionRate_nonneg (worstCaseDistortion_nonneg s)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact (hb s hs n hn).1

/-- Introductory Theorem 1.2's asymptotic assertion aliases Theorem 7.2. -/
theorem acyclicLineDistortion_isTheta (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (worstCaseDistortion s) treeDistortionRate :=
  worstCaseDistortion_isTheta s hs

/-- Corollary 7.3 as an actual family with a Mathlib asymptotic lower bound.
Index k corresponds to size k+N, so all sufficiently large sizes occur. -/
theorem exists_boundedRank_nativeFamily_lower (s : ℕ) (hs : 0 < s) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∃ (H : ∀ k : ℕ, FiniteHypergraph (RealizationVertex (Fin (k + N)) s))
        (C : ∀ k, (sLineGraph (H k) s).ConnectedComponent),
        (∀ k, IsAlphaAcyclic (H k) ∧ Nat.card (H k).edges = k + N ∧
          Nat.card (C k) = k + N ∧ (H k).rank ≤ 3 * s + 1) ∧
        Asymptotics.IsBigO Filter.atTop (fun k => treeDistortionRate (k + N))
          (fun k => euclideanDistortion (NativeMetric (H k) s (C k))) := by
  classical
  obtain ⟨c, hc, N, hN, hb⟩ := exists_boundedRank_distortion_lower
  have hw (k : ℕ) := hb (k + N) (by omega) s hs
  choose H C hH hE hC hR hL using hw
  refine ⟨N, hN, H, C, fun k => ⟨hH k, hE k, hC k, hR k⟩, ?_⟩
  apply isBigO_of_eventual_positive_lower _ _ c hc
    (fun k => treeDistortionRate_nonneg (k + N))
    (fun k => (show (0 : ℝ) ≤ 1 by norm_num).trans (euclideanDistortion_one_le _))
  exact Filter.Eventually.of_forall hL

/-- Theorem 1.2's two assertions reuse Theorem 7.2 and Corollary 7.3. -/
theorem acyclicLineDistortion_main :
    (∀ s, 0 < s → Asymptotics.IsTheta Filter.atTop
      (worstCaseDistortion s) treeDistortionRate) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n, N ≤ n → ∀ s, 0 < s →
      ∃ (H : FiniteHypergraph (RealizationVertex (Fin n) s))
        (C : (sLineGraph H s).ConnectedComponent),
        IsAlphaAcyclic H ∧ Nat.card H.edges = n ∧ Nat.card C = n ∧
        H.rank ≤ 3 * s + 1 ∧ c * treeDistortionRate n ≤
          euclideanDistortion (NativeMetric H s C) :=
  ⟨fun s hs => worstCaseDistortion_isTheta s hs,
    exists_boundedRank_distortion_lower⟩

end Thesis
