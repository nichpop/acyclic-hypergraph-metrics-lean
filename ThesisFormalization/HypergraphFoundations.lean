import Mathlib

/-!
# Foundations for Euclidean Embeddings of Acyclic Hypergraph Line Metrics

This file formalizes Definition 2.1 and Lemma 2.5(ii) of Popescu's
"Euclidean Embeddings of Acyclic Hypergraph Line Metrics". The graph-realization
proof is developed in `ThesisFormalization.GraphRealization`.
-/

open Finset

namespace Thesis

universe u v

/-- A finite hypergraph whose hyperedges are *distinct* finite subsets.
    This matches the paper's convention `E ⊆ 2^V`. -/
structure FiniteHypergraph (V : Type u) [DecidableEq V] where
  edges : Finset (Finset V)

/-- The vertices of the `s`-line graph are the hyperedges themselves.
    This definition is particularly convenient when the hyperedges are distinct. -/

def sLineGraph {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (s : ℕ) : SimpleGraph H.edges where
  Adj e f := e.1 ≠ f.1 ∧ s ≤ (e.1 ∩ f.1).card
  symm := by
    constructor
    intro e f h
    exact ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩
  loopless := by
    constructor
    intro e h
    exact h.1 rfl


/-- The trace of a set `S`: all hyperedges containing `S` (Section 2.6). -/
def trace {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (S : Finset V) : Finset H.edges :=
  Finset.univ.filter (fun e => S ⊆ e.1)

@[simp] theorem mem_trace {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (S : Finset V) (e : H.edges) :
    e ∈ trace H S ↔ S ⊆ e.1 := by
  simp [trace]

/-- Every trace of cardinality `s` is a clique in the `s`-line graph
    (Lemma 2.5(ii)); no acyclicity assumption is needed. -/
theorem trace_is_clique {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (S : Finset V) (s : ℕ)
    (hS : S.card = s) :
    (sLineGraph H s).IsClique (↑(trace H S) : Set H.edges) := by
  intro e he f hf hne
  have heS : S ⊆ e.1 := (mem_trace H S e).mp (Finset.mem_coe.mp he)
  have hfS : S ⊆ f.1 := (mem_trace H S f).mp (Finset.mem_coe.mp hf)
  constructor
  · exact Subtype.val_injective.ne hne
  · rw [← hS]
    exact Finset.card_le_card (Finset.subset_inter heS hfS)

end Thesis
