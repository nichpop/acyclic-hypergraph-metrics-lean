import ThesisFormalization.FiniteSupport
import ThesisFormalization.EuclideanDistortion
import ThesisFormalization.OrdinaryLineCharacterization
import ThesisFormalization.FourSpanningTrees
import ThesisFormalization.TreeHilbertUpperBound

/-!
# Universal upper-bound reductions (Section 6)

C1, C2, and C3 are supplied by checked constructions. The quantitative
upper bounds have universal constants and no classical-input hypotheses.
The spanning tree is a subgraph of the original graph. It need not be a join
tree, and the resulting bound has no trace-diameter factor.
-/

namespace Thesis

universe u

/-- The former C1 interface, retained for compatibility with the reduction API. -/
def OrdinaryLineCharacterizationInput : Prop :=
  ∀ (A : Type u) [Fintype A] (G : SimpleGraph A), Nonempty A →
    OrdinaryLineCharacterization.{u, u} G

theorem ordinaryLineCharacterizationInput : OrdinaryLineCharacterizationInput.{u} :=
  fun _ _ G _ => ordinaryLineCharacterization G

theorem OrdinaryLineCharacterizationInput.all_graphs
    (h : OrdinaryLineCharacterizationInput.{u}) (A : Type u) [Fintype A]
    (G : SimpleGraph A) : OrdinaryLineCharacterization.{u, u} G :=
  ordinaryLineCharacterization_of_nonempty_case G (h A G)

/-- The full finite-graph characterization follows from the nonempty C1 core. -/
theorem sLineGraph_characterization_of_input (h : OrdinaryLineCharacterizationInput.{u})
    (A : Type u) [Fintype A] (G : SimpleGraph A) (s : ℕ) (hs : 0 < s) :
    IsDuallyChordal G ↔ IsLineRealizable.{u, u} G s :=
  sLineGraph_characterization G (h.all_graphs A G) s hs

/-- A multiplicative four-spanning tree is a tree on the same vertices using
only original graph edges, with the indicated all-pairs distance bound. -/
def HasFourSpanningTree {A : Type*} (G : SimpleGraph A) : Prop :=
  ∃ T : SimpleGraph A, T.IsTree ∧ T ≤ G ∧
    ∀ x y, T.dist x y ≤ 4 * G.dist x y

/-- The former C2 interface, now supplied by a checked construction. -/
def DuallyChordalSpannerInput : Prop :=
  ∀ (A : Type u) [Fintype A] (G : SimpleGraph A),
    G.Connected → IsDuallyChordal G → HasFourSpanningTree G

theorem duallyChordalSpannerInput : DuallyChordalSpannerInput.{u} :=
  fun _ _ _ hG hDC => hDC.exists_fourSpanningTree hG

/-- Every native component of an alpha-acyclic hypergraph is dually chordal. -/
theorem nativeComponent_isDuallyChordal {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph H s).ConnectedComponent) [Fintype C] :
    IsDuallyChordal C.toSimpleGraph :=
  (sLineGraph_characterization_proved C.toSimpleGraph s hs).mpr
    (nativeComponent_isLineRealizable hH s C)

/-- Theorem 6.1, including singleton components, without classical-input hypotheses. -/
theorem nativeComponent_exists_treeSpanner {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph H s).ConnectedComponent) [Fintype C] :
    ∃ T : SimpleGraph C, T.IsTree ∧ T ≤ C.toSimpleGraph ∧
      ∀ e f, C.toSimpleGraph.dist e f ≤ T.dist e f ∧
        T.dist e f ≤ 4 * C.toSimpleGraph.dist e f := by
  obtain ⟨T, hT, hle, hb⟩ := duallyChordalSpannerInput C C.toSimpleGraph C.connected_toSimpleGraph
    (nativeComponent_isDuallyChordal hH s hs C)
  exact ⟨T, hT, hle, fun e f => ⟨(hT.connected e f).dist_anti hle, hb e f⟩⟩

/-- The same comparison in the real-valued native and tree metrics. -/
theorem nativeComponent_exists_treeMetric {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph H s).ConnectedComponent) [Fintype C] :
    ∃ (T : SimpleGraph C) (hT : T.IsTree), T ≤ C.toSimpleGraph ∧
      ∀ x y : NativeMetric H s C,
        dist x y ≤ dist (⟨x.vertex⟩ : GraphMetric T hT.connected) ⟨y.vertex⟩ ∧
        dist (⟨x.vertex⟩ : GraphMetric T hT.connected) ⟨y.vertex⟩ ≤ 4 * dist x y := by
  obtain ⟨T, hT, hle, hb⟩ :=
    nativeComponent_exists_treeSpanner hH s hs C
  refine ⟨T, hT, hle, ?_⟩
  intro x y
  have h := hb x.vertex y.vertex
  change (C.toSimpleGraph.dist x.vertex y.vertex : ℝ) ≤
      (T.dist x.vertex y.vertex : ℝ) ∧
    (T.dist x.vertex y.vertex : ℝ) ≤ 4 * (C.toSimpleGraph.dist x.vertex y.vertex : ℝ)
  exact_mod_cast h

/-- Any multiplicative spanning-tree comparison transfers least distortion.
This uses infimum comparison, without assuming a minimizing tree embedding. -/
theorem graphMetric_distortion_le_of_spanner {A : Type*} [Finite A]
    {G T : SimpleGraph A} (hG : G.Connected) (hT : T.IsTree) (hle : T ≤ G)
    (k : ℕ) (hk : 1 ≤ k) (hb : ∀ x y, T.dist x y ≤ k * G.dist x y) :
    euclideanDistortion (GraphMetric G hG) ≤
      (k : ℝ) * euclideanDistortion (GraphMetric T hT.connected) := by
  apply euclideanDistortion_of_comparison
    (fun x : GraphMetric G hG => (⟨x.vertex⟩ : GraphMetric T hT.connected))
    (k : ℝ) (by exact_mod_cast hk)
  intro x y
  change (G.dist x.vertex y.vertex : ℝ) ≤ (T.dist x.vertex y.vertex : ℝ) ∧
    (T.dist x.vertex y.vertex : ℝ) ≤ (k : ℝ) * (G.dist x.vertex y.vertex : ℝ)
  exact_mod_cast (show G.dist x.vertex y.vertex ≤ T.dist x.vertex y.vertex ∧
      T.dist x.vertex y.vertex ≤ k * G.dist x.vertex y.vertex from
    ⟨(hT.connected x.vertex y.vertex).dist_anti hle, hb x.vertex y.vertex⟩)

/-- General spanning-tree reduction, retained for alternative quantitative tree bounds. -/
theorem duallyChordal_distortion_upper_of_treeBound {A : Type u} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (hDC : IsDuallyChordal G)
    {c : ℝ} {N : ℕ}
    (hTree : TreeHilbertBound.{u} c N) (hsize : N ≤ Nat.card A) :
    euclideanDistortion (GraphMetric G hG) ≤
      (4 * c) * treeDistortionRate (Nat.card A) := by
  obtain ⟨T, hT, hle, hb⟩ := duallyChordalSpannerInput A G hG hDC
  calc
    euclideanDistortion (GraphMetric G hG) ≤
        4 * euclideanDistortion (GraphMetric T hT.connected) :=
      graphMetric_distortion_le_of_spanner hG hT hle 4 (by norm_num) hb
    _ ≤ 4 * (c * treeDistortionRate (Nat.card A)) :=
      mul_le_mul_of_nonneg_left (hTree A T hT hsize) (by norm_num)
    _ = (4 * c) * treeDistortionRate (Nat.card A) := by ring

/-- General native reduction, retained for alternative quantitative tree bounds. -/
theorem nativeComponent_distortion_upper_of_treeBound {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph H s).ConnectedComponent) [Fintype C]
    {c : ℝ} {N : ℕ}
    (hTree : TreeHilbertBound.{u} c N) (hsize : N ≤ Nat.card C) :
    euclideanDistortion (NativeMetric H s C) ≤
      (4 * c) * treeDistortionRate (Nat.card C) :=
  duallyChordal_distortion_upper_of_treeBound C.toSimpleGraph C.connected_toSimpleGraph
    (nativeComponent_isDuallyChordal hH s hs C) hTree hsize

/-- Proposition 6.2 with explicit constant 256 and threshold 256, without C3. -/
theorem duallyChordal_distortion_upper {A : Type u} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) (hDC : IsDuallyChordal G)
    (hsize : 256 ≤ Nat.card A) :
    euclideanDistortion (GraphMetric G hG) ≤ 256 * treeDistortionRate (Nat.card A) := by
  simpa only [show (4 : ℝ) * 64 = 256 by norm_num] using
    duallyChordal_distortion_upper_of_treeBound G hG hDC treeHilbertBound hsize

/-- Theorem 6.3 with explicit universal constants and no classical-input hypotheses. -/
theorem nativeComponent_distortion_upper {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph H s).ConnectedComponent) [Fintype C]
    (hsize : 256 ≤ Nat.card C) :
    euclideanDistortion (NativeMetric H s C) ≤ 256 * treeDistortionRate (Nat.card C) :=
  duallyChordal_distortion_upper C.toSimpleGraph C.connected_toSimpleGraph
    (nativeComponent_isDuallyChordal hH s hs C) hsize

/-- Universal constants are chosen before the graph in Proposition 6.2. -/
theorem duallyChordal_distortion_uniform_upper :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ (A : Type u) [Fintype A] (G : SimpleGraph A) (hG : G.Connected),
        IsDuallyChordal G → N ≤ Nat.card A →
        euclideanDistortion (GraphMetric G hG) ≤ c * treeDistortionRate (Nat.card A) := by
  refine ⟨256, by norm_num, 256, by norm_num, ?_⟩
  intro A _ G hG hDC hsize
  exact duallyChordal_distortion_upper G hG hDC hsize

/-- The constant and threshold are independent of s, H and every join tree. -/
theorem nativeComponent_distortion_uniform_upper :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ (V : Type u) [DecidableEq V] (H : FiniteHypergraph V), IsAlphaAcyclic H →
        ∀ s : ℕ, 0 < s → ∀ C : (sLineGraph H s).ConnectedComponent,
          N ≤ Nat.card C → euclideanDistortion (NativeMetric H s C) ≤
            c * treeDistortionRate (Nat.card C) := by
  obtain ⟨c, hc, N, hN, hb⟩ := duallyChordal_distortion_uniform_upper.{u}
  refine ⟨c, hc, N, hN, ?_⟩
  intro V _ H hH s hs C hsize
  letI := Fintype.ofFinite C
  exact hb C C.toSimpleGraph C.connected_toSimpleGraph
    (nativeComponent_isDuallyChordal hH s hs C) hsize

/-- Package an explicit eventual numerical bound as genuine Mathlib big-O. -/
theorem euclideanDistortion_isBigO_of_eventual_upper
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, Finite (X n)]
    (c : ℝ) (hb : ∀ᶠ n in Filter.atTop,
      euclideanDistortion (X n) ≤ c * treeDistortionRate n) :
    Asymptotics.IsBigO Filter.atTop (fun n => euclideanDistortion (X n))
      treeDistortionRate := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨c, ?_⟩
  filter_upwards [hb] with n hn
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg ((show (0 : ℝ) ≤ 1 by norm_num).trans (euclideanDistortion_one_le (X n))),
    abs_of_nonneg (treeDistortionRate_nonneg n)] using hn

/-- Proposition 6.2 for any family whose size is eventually its index. -/
theorem duallyChordal_distortion_isBigO
    (A : ℕ → Type u) [∀ n, Fintype (A n)] (G : ∀ n, SimpleGraph (A n))
    (hG : ∀ n, (G n).Connected) (hDC : ∀ n, IsDuallyChordal (G n))
    (hcard : ∀ᶠ n in Filter.atTop, Nat.card (A n) = n) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => euclideanDistortion (GraphMetric (G n) (hG n))) treeDistortionRate := by
  obtain ⟨c, _, N, _, hb⟩ := duallyChordal_distortion_uniform_upper.{u}
  apply euclideanDistortion_isBigO_of_eventual_upper _ c
  filter_upwards [hcard, Filter.eventually_ge_atTop N] with n hn hsize
  simpa only [hn] using hb (A n) (G n) (hG n) (hDC n) (by omega)

/-- Theorem 6.3 in asymptotic notation, allowing the threshold to vary with n. -/
theorem nativeComponent_distortion_isBigO {V : Type u} [DecidableEq V]
    (H : ℕ → FiniteHypergraph V) (s : ℕ → ℕ)
    (C : ∀ n, (sLineGraph (H n) (s n)).ConnectedComponent)
    (hH : ∀ n, IsAlphaAcyclic (H n)) (hs : ∀ n, 0 < s n)
    (hcard : ∀ᶠ n in Filter.atTop, Nat.card (C n) = n) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => euclideanDistortion (NativeMetric (H n) (s n) (C n))) treeDistortionRate := by
  obtain ⟨c, _, N, _, hb⟩ :=
    nativeComponent_distortion_uniform_upper.{u}
  apply euclideanDistortion_isBigO_of_eventual_upper _ c
  filter_upwards [hcard, Filter.eventually_ge_atTop N] with n hn hsize
  simpa only [hn] using hb V (H n) (hH n) (s n) (hs n) (C n) (by omega)

end Thesis
