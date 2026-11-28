import ThesisFormalization.ThresholdTransforms
import ThesisFormalization.TreeStretch

/-!
# Removing unused ground vertices

Every finite hypergraph has an equivalent representation on its finite support,
even when the original ambient type is infinite.
-/

namespace Thesis

universe u
attribute [local instance] Classical.propDecidable

variable {V : Type u} [DecidableEq V]

/-- Regard an edge as a finite subset of the union of all hyperedges. -/
noncomputable def supportEdge (H : FiniteHypergraph V) (e : H.edges) :
    Finset (hypergraphSupport H) := e.val.subtype (· ∈ hypergraphSupport H)

@[simp] theorem mem_supportEdge (H : FiniteHypergraph V) (e : H.edges)
    (x : hypergraphSupport H) : x ∈ supportEdge H e ↔ x.val ∈ e.val := by
  simp [supportEdge]

theorem supportEdge_map (H : FiniteHypergraph V) (e : H.edges) :
    (supportEdge H e).map (Function.Embedding.subtype _) = e.val := by
  apply Finset.subtype_map_of_mem
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨e.val, e.property, hx⟩

theorem supportEdge_injective (H : FiniteHypergraph V) :
    Function.Injective (supportEdge H) := by
  intro e f h
  apply Subtype.ext
  have hm := congrArg (Finset.map (Function.Embedding.subtype _)) h
  simpa only [supportEdge_map] using hm

theorem supportEdge_inter_card (H : FiniteHypergraph V) (e f : H.edges) :
    (supportEdge H e ∩ supportEdge H f).card = (e.val ∩ f.val).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _), Finset.map_inter,
    supportEdge_map, supportEdge_map]

/-- Remove all unused vertices without changing the edge indices. -/
noncomputable def supportHypergraph (H : FiniteHypergraph V) :
    FiniteHypergraph (hypergraphSupport H) := edgeImage H (supportEdge H)

noncomputable def supportLineGraphIso (H : FiniteHypergraph V) (s : ℕ) :
    sLineGraph H s ≃g sLineGraph (supportHypergraph H) s :=
  edgeImageLineIso H (supportEdge H) (supportEdge_injective H) s s (by
    intro e f _
    rw [supportEdge_inter_card])

theorem supportHypergraph_alphaAcyclic {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) : IsAlphaAcyclic (supportHypergraph H) := by
  rcases hH with hEmpty | ⟨J, hJ⟩
  · exact Or.inl (edgeImage_edges_empty H (supportEdge H) hEmpty)
  · refine Or.inr ⟨_, edgeImage_isJoinTree hJ (supportEdge H) (supportEdge_injective H) ?_⟩
    intro x e f he hf p hp w hw
    exact (mem_supportEdge H w x).mpr
      ((isJoinTree_iff_paths H J).mp hJ |>.2 x.val e f
        ((mem_supportEdge H e x).mp he) ((mem_supportEdge H f x).mp hf) p hp w hw)

/-- Finite support supplies the finite-ground witness required by C1. -/
theorem sLineGraph_isLineRealizable {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) (s : ℕ) : IsLineRealizable.{u, u} (sLineGraph H s) s :=
  ⟨hypergraphSupport H, inferInstance, inferInstance, supportHypergraph H,
    supportHypergraph_alphaAcyclic hH, ⟨supportLineGraphIso H s⟩⟩

/-- Component restriction and finite support yield a finite-ground representation. -/
theorem nativeComponent_isLineRealizable {H : FiniteHypergraph V}
    (hH : IsAlphaAcyclic H) (s : ℕ) (C : (sLineGraph H s).ConnectedComponent) :
    IsLineRealizable.{u, u} C.toSimpleGraph s := by
  obtain ⟨W, hfin, d, K, hK, ⟨φ⟩⟩ :=
    sLineGraph_isLineRealizable (componentHypergraph_alphaAcyclic hH s C) s
  exact ⟨W, hfin, d, K, hK, ⟨(componentLineGraphIso H s C).symm.trans φ⟩⟩

end Thesis
