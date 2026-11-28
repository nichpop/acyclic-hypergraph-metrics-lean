import ThesisFormalization.GraphPadding
import ThesisFormalization.WorstCaseDistortion
import ThesisFormalization.BourgainUpperBound
import ThesisFormalization.MGGWitnesses

/-!
# The unrestricted Theta(log n) comparison

The C5 upper bound is supplied by the finite subset embedding and the lower
bound by the explicit Margulis-Gabber-Galil witnesses. Exact-size padding
and the transfer to unrestricted hypergraphs preserve both conclusions.
-/

namespace Thesis

universe u

abbrev ConnectedGraphModel (n : ℕ) := {G : SimpleGraph (Fin n) // G.Connected}

noncomputable def connectedModelDistortion {n : ℕ} (G : ConnectedGraphModel n) : ℝ :=
  euclideanDistortion (GraphMetric G.val G.property)

def generalGraphDistortionValues (n : ℕ) : Set ℝ := Set.range (@connectedModelDistortion n)

noncomputable def generalGraphWorstCase (n : ℕ) : ℝ := sSup (generalGraphDistortionValues n)

theorem generalGraphDistortionValues_finite (n : ℕ) :
    (generalGraphDistortionValues n).Finite := Set.finite_range _

theorem generalGraphDistortionValues_bddAbove (n : ℕ) :
    BddAbove (generalGraphDistortionValues n) := (generalGraphDistortionValues_finite n).bddAbove

theorem generalGraphDistortionValues_nonempty (n : ℕ) (hn : 0 < n) :
    (generalGraphDistortionValues n).Nonempty := by
  let hG := (SimpleGraph.isTree_pathGraph.mpr hn.ne').connected
  exact ⟨_, ⟨⟨SimpleGraph.pathGraph n, hG⟩, rfl⟩⟩

theorem generalGraphWorstCase_nonneg (n : ℕ) : 0 ≤ generalGraphWorstCase n := by
  classical
  by_cases h : (generalGraphDistortionValues n).Nonempty
  · obtain ⟨d, hd⟩ := h
    have hd0 : 0 ≤ d := by
      obtain ⟨G, rfl⟩ := hd
      exact (show (0 : ℝ) ≤ 1 by norm_num).trans (euclideanDistortion_one_le _)
    exact hd0.trans (le_csSup (generalGraphDistortionValues_bddAbove n) hd)
  · simp [generalGraphWorstCase, Set.not_nonempty_iff_eq_empty.mp h]

theorem unrestrictedNative_mem_generalValues {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (s n : ℕ) (C : (sLineGraph H s).ConnectedComponent)
    (hcard : Nat.card C = n) :
    euclideanDistortion (NativeMetric H s C) ∈ generalGraphDistortionValues n := by
  classical
  letI := Fintype.ofFinite C
  let q : C ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
  let G := C.toSimpleGraph.comap q.symm
  let φ : C.toSimpleGraph ≃g G := (SimpleGraph.Iso.comap q.symm C.toSimpleGraph).symm
  have hG := φ.connected_iff.mp C.connected_toSimpleGraph
  refine ⟨⟨G, hG⟩, ?_⟩
  exact (euclideanDistortion_isometryEquiv
    (graphIsoIsometry φ C.connected_toSimpleGraph hG)).symm

theorem exists_unrestricted_finNativeComponent {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (s : ℕ) (hs : 0 < s) :
    ∃ m : ℕ, ∃ (H : FiniteHypergraph (Fin m)) (C : (sLineGraph H s).ConnectedComponent),
      Nat.card C = n ∧ Nonempty (GraphMetric G hG ≃ᵢ NativeMetric H s C) := by
  classical
  let U := RealizationVertex (Fin n) s
  let q := Fintype.equivFin U
  let H := relabelHypergraph (graphRealization G s) q
  let φ : G ≃g sLineGraph H s :=
    (graphRealizationIso G s hs).trans (relabelLineGraphIso (graphRealization G s) q s)
  let C := (sLineGraph H s).connectedComponentMk (φ (Classical.choice hG.nonempty))
  have hc := φ.connected_iff.mp hG
  let ψ : G ≃g C.toSimpleGraph := φ.trans (connectedComponentIso hc C)
  refine ⟨Fintype.card U, H, C, ?_, ⟨graphIsoIsometry ψ hG C.connected_toSimpleGraph⟩⟩
  simpa using (Nat.card_congr ψ.toEquiv).symm

def unrestrictedNativeDistortionValues (s n : ℕ) : Set ℝ :=
  {d | ∃ m : ℕ, ∃ (H : FiniteHypergraph (Fin m)) (C : (sLineGraph H s).ConnectedComponent),
      Nat.card C = n ∧ d = euclideanDistortion (NativeMetric H s C)}

noncomputable def unrestrictedNativeWorstCase (s n : ℕ) : ℝ :=
  sSup (unrestrictedNativeDistortionValues s n)

/-- Corollary 2.3 at the level of exact-size distortion-value sets. -/
theorem unrestrictedValues_eq_graphValues (s : ℕ) (hs : 0 < s) (n : ℕ) :
    unrestrictedNativeDistortionValues s n = generalGraphDistortionValues n := by
  ext d
  constructor
  · rintro ⟨m, H, C, hc, rfl⟩
    exact unrestrictedNative_mem_generalValues H s n C hc
  · rintro ⟨G, rfl⟩
    obtain ⟨m, H, C, hc, ⟨φ⟩⟩ := exists_unrestricted_finNativeComponent G.val G.property s hs
    exact ⟨m, H, C, hc, euclideanDistortion_isometryEquiv φ⟩

theorem unrestrictedNativeWorstCase_eq (s : ℕ) (hs : 0 < s) (n : ℕ) :
    unrestrictedNativeWorstCase s n = generalGraphWorstCase n :=
  congrArg sSup (unrestrictedValues_eq_graphValues s hs n)

theorem unrestrictedValues_finite (s : ℕ) (hs : 0 < s) (n : ℕ) :
    (unrestrictedNativeDistortionValues s n).Finite := by
  rw [unrestrictedValues_eq_graphValues s hs n]
  exact generalGraphDistortionValues_finite n

/-- The former C5 upper interface, now supplied by a checked universal bound. -/
def GeneralGraphHilbertUpperInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (hG : G.Connected),
      euclideanDistortion (GraphMetric G hG) ≤ C * Real.log (n : ℝ)

/-- C5 upper with constant 32 and threshold 2. -/
theorem generalGraphHilbertUpperInput : GeneralGraphHilbertUpperInput := by
  refine ⟨32, by norm_num, 2, by norm_num, ?_⟩
  intro n hn G hG
  simpa only [Fintype.card_fin] using connected_graph_distortion_log_upper G hG
    (by simpa only [Fintype.card_fin] using hn)

/-- C5 lower input only on dyadic sizes; it does not assume the exact-n conclusion. -/
def DyadicGraphHilbertLowerInput : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (hG : G.Connected),
      c * (k : ℝ) ≤ euclideanDistortion (GraphMetric G hG)

/-- Explicit lower witnesses at every dyadic size, including odd exponents. -/
theorem dyadic_graph_lower_witness (k : ℕ) (hk : 8 ≤ k) :
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (hG : G.Connected),
      (1 / 4096 : ℝ) * (k : ℝ) ≤ euclideanDistortion (GraphMetric G hG) := by
  classical
  let h := k / 2
  have hh : 4 ≤ h := by dsimp [h]; omega
  let m := (2 ^ h) * (2 ^ h)
  let G := mggWitness (2 ^ h)
  have hG := mggWitness_connected (2 ^ h) (mggPower_parameter h hh)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmn : m ≤ 2 ^ k := by
    change 2 ^ h * 2 ^ h ≤ 2 ^ k
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by dsimp [h]; omega)
  let T := leafPaddedGraph G (2 ^ k) hm
  have hT := leafPaddedGraph_connected G hG (2 ^ k) hm hmn
  refine ⟨T, hT, ?_⟩
  have hb := mggPower_distortion_lower h hh
  have hr : (k : ℝ) ≤ 4 * (h : ℝ) := by
    exact_mod_cast (show k ≤ 4 * h by dsimp [h]; omega)
  calc
    (1 / 4096 : ℝ) * (k : ℝ) ≤ (1 / 1024 : ℝ) * (h : ℝ) := by linarith
    _ ≤ euclideanDistortion (GraphMetric G hG) := hb
    _ ≤ euclideanDistortion (GraphMetric T hT) :=
      euclideanDistortion_mono_isometry _ (leafPadding_isometry G hG (2 ^ k) hm hmn)

/-- C5 lower is proved with dyadic constant 1/4096 and exponent threshold 8. -/
theorem dyadicGraphHilbertLowerInput : DyadicGraphHilbertLowerInput :=
  ⟨1 / 4096, by norm_num, 8, by norm_num, dyadic_graph_lower_witness⟩

theorem log_le_twice_dyadicDepth (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k)
    (hpow : n < 2 ^ (k + 1)) : Real.log (n : ℝ) ≤ 2 * (k : ℝ) := by
  have h := Real.log_le_log (by exact_mod_cast hn) (show (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) by
    exact_mod_cast hpow.le)
  rw [Real.log_pow] at h
  push_cast at h
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (k : ℝ) + 1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem generalGraphWorstCase_uniform_upper_of_input (hUpper : GeneralGraphHilbertUpperInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      generalGraphWorstCase n ≤ C * Real.log (n : ℝ) := by
  obtain ⟨C, hC, N, hN, hb⟩ := hUpper
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn
  apply csSup_le (generalGraphDistortionValues_nonempty n (by omega))
  rintro d ⟨G, rfl⟩
  exact hb n hn G.val G.property

theorem generalGraphWorstCase_uniform_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      generalGraphWorstCase n ≤ C * Real.log (n : ℝ) :=
  generalGraphWorstCase_uniform_upper_of_input generalGraphHilbertUpperInput

theorem generalGraphWorstCase_log_upper (n : ℕ) (hn : 2 ≤ n) :
    generalGraphWorstCase n ≤ 32 * Real.log (n : ℝ) := by
  apply csSup_le (generalGraphDistortionValues_nonempty n (by omega))
  rintro d ⟨G, rfl⟩
  simpa only [connectedModelDistortion, Fintype.card_fin] using
    connected_graph_distortion_log_upper G.val G.property
      (by simpa only [Fintype.card_fin] using hn)

theorem unrestrictedNativeWorstCase_log_upper (s : ℕ) (hs : 0 < s)
    (n : ℕ) (hn : 2 ≤ n) :
    unrestrictedNativeWorstCase s n ≤ 32 * Real.log (n : ℝ) := by
  rw [unrestrictedNativeWorstCase_eq s hs]
  exact generalGraphWorstCase_log_upper n hn

/-- Padding gives a lower witness at every sufficiently large integer size. -/
theorem generalGraphWorstCase_uniform_lower_of_input (hLower : DyadicGraphHilbertLowerInput) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      c * Real.log (n : ℝ) ≤ generalGraphWorstCase n := by
  obtain ⟨c, hc, k₀, hk₀, hb⟩ := hLower
  have hN : 2 ≤ 2 ^ k₀ := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk₀
  refine ⟨c / 2, by positivity, 2 ^ k₀, hN, ?_⟩
  intro n hn
  have hnpos : 0 < n := (by positivity : 0 < 2 ^ k₀).trans_le hn
  let k := Nat.log 2 n
  have hk : k₀ ≤ k := Nat.le_log_of_pow_le (by norm_num) hn
  have hm : 0 < 2 ^ k := by positivity
  have hmn : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hnpos.ne'
  obtain ⟨G, hG, hlow⟩ := hb k hk
  let T := leafPaddedGraph G n hm
  have hT := leafPaddedGraph_connected G hG n hm hmn
  have hrate := log_le_twice_dyadicDepth n k hnpos (by omega)
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n)
  calc
    (c / 2) * Real.log (n : ℝ) ≤ c * (k : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ c / 2)
      nlinarith
    _ ≤ euclideanDistortion (GraphMetric G hG) := hlow
    _ ≤ euclideanDistortion (GraphMetric T hT) :=
      euclideanDistortion_mono_isometry _ (leafPadding_isometry G hG n hm hmn)
    _ ≤ generalGraphWorstCase n :=
      le_csSup (generalGraphDistortionValues_bddAbove n) ⟨⟨T, hT⟩, rfl⟩

theorem generalGraphWorstCase_uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      c * Real.log (n : ℝ) ≤ generalGraphWorstCase n :=
  generalGraphWorstCase_uniform_lower_of_input dyadicGraphHilbertLowerInput

/-- Alternative-input reduction for the unrestricted graph comparison. -/
theorem generalGraphWorstCase_isTheta_of_inputs (hUpper : GeneralGraphHilbertUpperInput)
    (hLower : DyadicGraphHilbertLowerInput) :
    Asymptotics.IsTheta Filter.atTop generalGraphWorstCase (fun n : ℕ => Real.log (n : ℝ)) := by
  obtain ⟨C, _, Nᵤ, _, hu⟩ := generalGraphWorstCase_uniform_upper_of_input hUpper
  obtain ⟨c, hc, Nₗ, _, hl⟩ := generalGraphWorstCase_uniform_lower_of_input hLower
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop Nᵤ] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (generalGraphWorstCase_nonneg n),
      abs_of_nonneg (Real.log_natCast_nonneg n)] using hu n hn
  · apply isBigO_of_eventual_positive_lower _ _ c hc Real.log_natCast_nonneg
      generalGraphWorstCase_nonneg
    filter_upwards [Filter.eventually_ge_atTop Nₗ] with n hn
    exact hl n hn

/-- Alternative lower-input reduction with the proved C5 upper supplied. -/
theorem generalGraphWorstCase_isTheta_of_lower_input (hLower : DyadicGraphHilbertLowerInput) :
    Asymptotics.IsTheta Filter.atTop generalGraphWorstCase (fun n : ℕ => Real.log (n : ℝ)) :=
  generalGraphWorstCase_isTheta_of_inputs generalGraphHilbertUpperInput hLower

/-- The unconditional exact-size unrestricted graph comparison. -/
theorem generalGraphWorstCase_isTheta :
    Asymptotics.IsTheta Filter.atTop generalGraphWorstCase (fun n : ℕ => Real.log (n : ℝ)) :=
  generalGraphWorstCase_isTheta_of_lower_input dyadicGraphHilbertLowerInput

/-- Section 2.4: the unrestricted native comparison transfers with no loss in n. -/
theorem unrestrictedNativeDistortion_isTheta_of_inputs (hUpper : GeneralGraphHilbertUpperInput)
    (hLower : DyadicGraphHilbertLowerInput) (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (unrestrictedNativeWorstCase s)
      (fun n : ℕ => Real.log (n : ℝ)) := by
  have he : unrestrictedNativeWorstCase s = generalGraphWorstCase :=
    funext (unrestrictedNativeWorstCase_eq s hs)
  rw [he]
  exact generalGraphWorstCase_isTheta_of_inputs hUpper hLower

/-- Alternative lower-input reduction with the proved C5 upper supplied. -/
theorem unrestrictedNativeDistortion_isTheta_of_lower_input (hLower : DyadicGraphHilbertLowerInput)
    (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (unrestrictedNativeWorstCase s)
      (fun n : ℕ => Real.log (n : ℝ)) :=
  unrestrictedNativeDistortion_isTheta_of_inputs generalGraphHilbertUpperInput hLower s hs

/-- Section 2.4 with both C5 witnesses supplied internally. -/
theorem unrestrictedNativeDistortion_isTheta (s : ℕ) (hs : 0 < s) :
    Asymptotics.IsTheta Filter.atTop (unrestrictedNativeWorstCase s)
      (fun n : ℕ => Real.log (n : ℝ)) :=
  unrestrictedNativeDistortion_isTheta_of_lower_input dyadicGraphHilbertLowerInput s hs

end Thesis
