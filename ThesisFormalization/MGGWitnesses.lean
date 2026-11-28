import ThesisFormalization.External.AKS.MGG.Spectral
import ThesisFormalization.RegularGraphBridge
import ThesisFormalization.PoincareDistortionLower

/-! # Explicit bounded-degree lower witnesses

The Margulis-Gabber-Galil graph on `q*q` vertices has at most eight simple
neighbors per vertex and scalar Poincare constant 512. At `q = 2^h`, its
distortion is at least `h/1024` for every `h ≥ 4`.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

def mggWitness (q : ℕ) : SimpleGraph (Fin (q * q)) := regularSimpleGraph (mgg q)

theorem mggWitness_degree (q : ℕ) (v : Fin (q * q)) : (mggWitness q).degree v ≤ 8 :=
  regularSimpleGraph_degree_le (mgg q) v

theorem mggWitness_poincare (q : ℕ) (hq : 3 ≤ q) : ScalarGraphPoincare (mggWitness q) 512 := by
  apply regularSimpleGraph_poincare (mgg q) (by nlinarith) (by norm_num)
  have hg := spectralGap_mgg q hq
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [sq_nonneg (Real.sqrt 2 - 3 / 2)]

theorem mggWitness_connected (q : ℕ) (hq : 3 ≤ q) : (mggWitness q).Connected :=
  scalarGraphPoincare_connected (mggWitness_poincare q hq) ⟨⟨0, by nlinarith⟩⟩

theorem exists_mggWitness (q : ℕ) (hq : 3 ≤ q) :
    ∃ G : SimpleGraph (Fin (q * q)), G.Connected ∧
      (∀ v, G.degree v ≤ 8) ∧ ScalarGraphPoincare G 512 :=
  ⟨mggWitness q, mggWitness_connected q hq, mggWitness_degree q, mggWitness_poincare q hq⟩

theorem mggPower_parameter (h : ℕ) (hh : 4 ≤ h) : 3 ≤ 2 ^ h := by
  have hp := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hh
  norm_num at hp
  omega

theorem mggPower_radius_size (h : ℕ) (hh : 4 ≤ h) :
    2 * (8 + 1) ^ (h / 4) ≤ (2 ^ h) * (2 ^ h) := by
  have hr : 4 * (h / 4) ≤ h := Nat.mul_div_le h 4
  calc
    _ ≤ 2 * 16 ^ (h / 4) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by norm_num) _)
    _ = 2 ^ (4 * (h / 4) + 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, pow_succ]
      ring
    _ ≤ 2 ^ (h + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = _ := by rw [pow_add]

/-- A closed, explicit lower-witness family, without an expansion or Poincare input. -/
theorem mggPower_distortion_lower (h : ℕ) (hh : 4 ≤ h) :
    (1 / 1024 : ℝ) * (h : ℝ) ≤ euclideanDistortion
      (GraphMetric (mggWitness (2 ^ h)) (mggWitness_connected _ (mggPower_parameter h hh))) := by
  have hq := mggPower_parameter h hh
  have hb := graph_poincare_distortion_radius_lower (mggWitness (2 ^ h))
    (mggWitness_connected _ hq) 8 (by norm_num) (mggWitness_degree _) (κ := 512)
    (by norm_num) (mggWitness_poincare _ hq) (h / 4)
    (by simpa only [Fintype.card_fin] using mggPower_radius_size h hh)
  have hs : Real.sqrt (2 * (512 : ℝ) * 8) ≤ 128 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 128)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hspos : 0 < Real.sqrt (2 * (512 : ℝ) * 8) := Real.sqrt_pos.mpr (by norm_num)
  have hr : (h : ℝ) ≤ 8 * ((h / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show h ≤ 8 * (h / 4) by omega)
  have hm := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ (h : ℝ) / 1024 by positivity)
  have hl : (h : ℝ) / 1024 ≤ ((h / 4 : ℕ) : ℝ) / Real.sqrt (2 * (512 : ℝ) * 8) := by
    apply (le_div_iff₀ hspos).mpr
    nlinarith
  calc
    (1 / 1024 : ℝ) * (h : ℝ) = (h : ℝ) / 1024 := by ring
    _ ≤ _ := hl
    _ ≤ _ := hb

end Thesis
