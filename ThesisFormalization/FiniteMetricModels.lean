import ThesisFormalization.FiniteSupport
import ThesisFormalization.EuclideanDistortion

/-!
# Canonical finite labels for realizable metrics

Finite ground sets can be relabeled by Fin m across universes. Connected
n-vertex graph metrics can then be labeled by Fin n without changing distances.
-/

namespace Thesis

universe u v w
attribute [local instance] Classical.propDecidable

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

noncomputable def relabelEdge (H : FiniteHypergraph V) (q : V ≃ W) (e : H.edges) :
    Finset W := e.val.map q.toEmbedding

@[simp] theorem mem_relabelEdge (H : FiniteHypergraph V) (q : V ≃ W)
    (e : H.edges) (x : W) : x ∈ relabelEdge H q e ↔ q.symm x ∈ e.val := by
  simp [relabelEdge]

theorem relabelEdge_injective (H : FiniteHypergraph V) (q : V ≃ W) :
    Function.Injective (relabelEdge H q) := by
  intro e f h
  exact Subtype.ext ((Finset.map_injective q.toEmbedding) h)

theorem relabelEdge_inter_card (H : FiniteHypergraph V) (q : V ≃ W) (e f : H.edges) :
    (relabelEdge H q e ∩ relabelEdge H q f).card = (e.val ∩ f.val).card := by
  simp only [relabelEdge, ← Finset.map_inter, Finset.card_map]

noncomputable def relabelHypergraph (H : FiniteHypergraph V) (q : V ≃ W) :
    FiniteHypergraph W := edgeImage H (relabelEdge H q)

noncomputable def relabelLineGraphIso (H : FiniteHypergraph V) (q : V ≃ W) (s : ℕ) :
    sLineGraph H s ≃g sLineGraph (relabelHypergraph H q) s :=
  edgeImageLineIso H (relabelEdge H q) (relabelEdge_injective H q) s s (by
    intro e f _
    rw [relabelEdge_inter_card])

theorem relabelHypergraph_alphaAcyclic {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) (q : V ≃ W) : IsAlphaAcyclic (relabelHypergraph H q) := by
  rcases hH with hEmpty | ⟨J, hJ⟩
  · exact Or.inl (edgeImage_edges_empty H (relabelEdge H q) hEmpty)
  · refine Or.inr ⟨_, edgeImage_isJoinTree hJ (relabelEdge H q) (relabelEdge_injective H q) ?_⟩
    intro x e f he hf p hp a ha
    exact (mem_relabelEdge H q a x).mpr
      ((isJoinTree_iff_paths H J).mp hJ |>.2 (q.symm x) e f
        ((mem_relabelEdge H q e x).mp he) ((mem_relabelEdge H q f x).mp hf) p hp a ha)

/-- Relabel the graph vertices while retaining a hypergraph representation. -/
theorem IsLineRealizable.of_iso {A : Type v} {B : Type w}
    {G : SimpleGraph A} {K : SimpleGraph B} {s : ℕ}
    (hK : IsLineRealizable.{u, w} K s) (φ : G ≃g K) : IsLineRealizable.{u, v} G s := by
  obtain ⟨U, hfin, d, H, hH, ⟨ψ⟩⟩ := hK
  exact ⟨U, hfin, d, H, hH, ⟨φ.trans ψ⟩⟩

/-- Canonical finite ground labels, independent of the witness's original universe. -/
theorem IsLineRealizable.finGround {A : Type v} {G : SimpleGraph A} {s : ℕ}
    (hG : IsLineRealizable.{u, v} G s) :
    ∃ m : ℕ, ∃ H : FiniteHypergraph (Fin m),
      IsAlphaAcyclic H ∧ Nonempty (G ≃g sLineGraph H s) := by
  classical
  obtain ⟨U, hfin, d, H, hH, ⟨φ⟩⟩ := hG
  letI := hfin
  letI := d
  letI := Fintype.ofFinite U
  let q := Fintype.equivFin U
  exact ⟨Fintype.card U, relabelHypergraph H q,
    relabelHypergraph_alphaAcyclic hH q, ⟨φ.trans (relabelLineGraphIso H q s)⟩⟩

theorem IsLineRealizable.lowerGround {A : Type v} {G : SimpleGraph A} {s : ℕ}
    (hG : IsLineRealizable.{u, v} G s) : IsLineRealizable.{0, v} G s := by
  obtain ⟨m, H, hH, hφ⟩ := hG.finGround
  exact ⟨Fin m, inferInstance, inferInstance, H, hH, hφ⟩

/-- Every finite connected realizable metric has a model on Fin n. -/
theorem exists_finLineMetricModel {A : Type v} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) {s n : ℕ}
    (hrep : IsLineRealizable.{u, v} G s) (hcard : Nat.card A = n) :
    ∃ (K : SimpleGraph (Fin n)) (hK : K.Connected),
      IsLineRealizable.{0, 0} K s ∧ Nonempty (GraphMetric G hG ≃ᵢ GraphMetric K hK) := by
  classical
  let q : A ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
  let K := G.comap q.symm
  let φ : G ≃g K := (SimpleGraph.Iso.comap q.symm G).symm
  have hK := φ.connected_iff.mp hG
  exact ⟨K, hK, hrep.lowerGround.of_iso φ.symm, ⟨graphIsoIsometry φ hG hK⟩⟩

/-- Native components on any ambient type are captured by the canonical models. -/
theorem exists_native_finLineMetricModel {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) (s n : ℕ) (C : (sLineGraph H s).ConnectedComponent)
    (hcard : Nat.card C = n) :
    ∃ (K : SimpleGraph (Fin n)) (hK : K.Connected),
      IsLineRealizable.{0, 0} K s ∧ Nonempty (NativeMetric H s C ≃ᵢ GraphMetric K hK) := by
  letI := Fintype.ofFinite C
  exact exists_finLineMetricModel C.toSimpleGraph C.connected_toSimpleGraph
    (nativeComponent_isLineRealizable hH s C) hcard

/-- Conversely, a connected canonical model occurs as an actual native component. -/
theorem exists_finNativeComponent {s n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hrep : IsLineRealizable.{0, 0} G s) :
    ∃ m : ℕ, ∃ (H : FiniteHypergraph (Fin m))
      (C : (sLineGraph H s).ConnectedComponent),
      IsAlphaAcyclic H ∧ Nat.card C = n ∧
      Nonempty (GraphMetric G hG ≃ᵢ NativeMetric H s C) := by
  classical
  obtain ⟨m, H, hH, ⟨φ⟩⟩ := hrep.finGround
  let a := Classical.choice hG.nonempty
  let C := (sLineGraph H s).connectedComponentMk (φ a)
  have hc := φ.connected_iff.mp hG
  let ψ := φ.trans (connectedComponentIso hc C)
  refine ⟨m, H, C, hH, ?_, ⟨graphIsoIsometry ψ hG C.connected_toSimpleGraph⟩⟩
  simpa using (Nat.card_congr ψ.toEquiv).symm

end Thesis
