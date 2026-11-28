import Mathlib
import ThesisFormalization.GraphRealization
import ThesisFormalization.JoinTrees

/-!
# Theorem 7.1: realization of finite trees as s-line graphs

The graph-realization construction already provides one private vertex per
vertex and an s-element block per graph edge. For a tree Q, Q itself should
be the join tree, because a block belongs to exactly its two endpoints and a
private vertex belongs to exactly one hyperedge.

This file proves alpha-acyclicity, exact hyperedge sizes, and the rank bound,
and bundles them with the graph isomorphism in `exists_treeRealization`.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The tree hypergraph uses exactly the same explicit construction as in
Proposition 2.2; this avoids maintaining two independent constructions. -/
noncomputable def treeRealization (Q : SimpleGraph U) (s : ℕ) :
    FiniteHypergraph (RealizationVertex U s) :=
  graphRealization Q s

/-- The graph-isomorphism assertion of Theorem 7.1 follows from Proposition 2.2. -/
noncomputable def treeRealizationIso (Q : SimpleGraph U) (s : ℕ) (hs : 0 < s) :
    Q ≃g sLineGraph (treeRealization Q s) s :=
  graphRealizationIso Q s hs

/-- The original tree, relabeled by the hyperedges, is the candidate join tree. -/
noncomputable def canonicalJoinGraph (Q : SimpleGraph U) (s : ℕ) (hs : 0 < s) :
    SimpleGraph (treeRealization Q s).edges :=
  Q.comap (realizationEquiv Q s).symm

/-- The α-acyclicity claim in Theorem 7.1.
Its proof uses the fact that an individual block vertex appears in exactly
the hyperedges at the two endpoints of its graph edge. -/
theorem treeRealization_alphaAcyclic
    (Q : SimpleGraph U) (hQ : Q.IsTree) (s : ℕ) (hs : 0 < s) :
    IsAlphaAcyclic (treeRealization Q s) := by
  classical
  right
  refine ⟨canonicalJoinGraph Q s hs, ?_, ?_⟩
  · exact (SimpleGraph.Iso.comap (realizationEquiv Q s).symm Q).isTree_iff.mpr hQ
  · intro x e f he hf
    obtain ⟨u, rfl⟩ := (realizationEquiv Q s).surjective e
    obtain ⟨v, rfl⟩ := (realizationEquiv Q s).surjective f
    change x ∈ realizationEdge Q s u at he
    change x ∈ realizationEdge Q s v at hf
    by_cases huv : u = v
    · subst v
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      change Q.Adj ((realizationEquiv Q s).symm (realizationEquiv Q s u))
        ((realizationEquiv Q s).symm (realizationEquiv Q s v))
      simp only [Equiv.symm_apply_apply]
      cases x with
      | inl w =>
          have hu := (private_mem_realizationEdge Q s u w).mp he
          have hv := (private_mem_realizationEdge Q s v w).mp hf
          exact False.elim (huv (hu.symm.trans hv))
      | inr pair =>
          exact ((block_mem_inter_iff Q s u v huv pair.1 pair.2).mp
            (Finset.mem_inter.mpr ⟨he, hf⟩)).2

/-- Rank is zero for the empty hyperedge family. -/
def FiniteHypergraph.rank {V : Type*} [DecidableEq V] (H : FiniteHypergraph V) : ℕ :=
  H.edges.sup Finset.card

/-- Count the private vertex and the disjoint blocks indexed by incident edges. -/
theorem realizationEdge_card (G : SimpleGraph U) (s : ℕ) (u : U) :
    (realizationEdge G s u).card = 1 + s * G.degree u := by
  classical
  have h : realizationEdge G s u =
      ({u} : Finset U).disjSum ((G.incidenceFinset u).product (Finset.univ : Finset (Fin s))) := by
    ext x
    cases x with
    | inl v => simp
    | inr p =>
        rcases p with ⟨e, i⟩
        simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [h, Finset.card_disjSum]
  have hp : ((G.incidenceFinset u).product (Finset.univ : Finset (Fin s))).card =
      (G.incidenceFinset u).card * (Finset.univ : Finset (Fin s)).card :=
    Finset.card_product _ _
  rw [hp, G.card_incidenceFinset_eq_degree]
  simp [Nat.mul_comm]

/-- The degree bound controls the rank, for arbitrary finite graphs as well as trees. -/
theorem treeRealization_rank_le (Q : SimpleGraph U) (s : ℕ) :
    (treeRealization Q s).rank ≤ 1 + s * Q.maxDegree := by
  classical
  apply Finset.sup_le
  intro e he
  change e ∈ Finset.univ.image (realizationEdge Q s) at he
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
  rw [realizationEdge_card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left s (Q.degree_le_maxDegree u)) 1

/-- The full combinatorial existence assertion of Theorem 7.1. -/
theorem exists_treeRealization (Q : SimpleGraph U) (hQ : Q.IsTree)
    (s : ℕ) (hs : 0 < s) :
    ∃ (H : FiniteHypergraph (RealizationVertex U s)) (E : U ≃ H.edges),
      IsAlphaAcyclic H ∧ Nonempty (Q ≃g sLineGraph H s) ∧
      (∀ u, (E u).val.card = 1 + s * Q.degree u) ∧
      H.rank ≤ 1 + s * Q.maxDegree := by
  classical
  refine ⟨treeRealization Q s, realizationEquiv Q s,
    treeRealization_alphaAcyclic Q hQ s hs, ⟨treeRealizationIso Q s hs⟩, ?_,
    treeRealization_rank_le Q s⟩
  intro u
  exact realizationEdge_card Q s u

end Thesis
