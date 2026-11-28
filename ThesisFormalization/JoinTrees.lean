import Mathlib
import ThesisFormalization.HypergraphFoundations

/-!
# Join trees and α-acyclicity (Definition 2.4)

This follows the *running intersection* condition in the thesis, rather than
using an unrelated graph-theoretic notion of acyclicity.

These definitions are checked by the default library build.
-/

namespace Thesis

universe u

/-- For a ground vertex `x`, the set of hyperedges containing `x`. -/
def edgesContaining {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (x : V) : Set H.edges :=
  {e | x ∈ e.1}

/-- A join tree is a tree on the hyperedges such that the hyperedges
containing any fixed ground vertex form a connected subgraph.

We formulate connectivity pairwise so an unused ground vertex does not
require an artificial nonemptiness assumption. -/
def IsJoinTree {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (J : SimpleGraph H.edges) : Prop :=
  J.IsTree ∧
    ∀ (x : V) (e f : H.edges)
      (he : x ∈ e.1) (hf : x ∈ f.1),
      (J.induce (edgesContaining H x)).Reachable
        (⟨e, he⟩ : edgesContaining H x)
        (⟨f, hf⟩ : edgesContaining H x)

/-- Alpha-acyclicity includes the empty edge family. For a nonempty family it
means existence of a join tree; ordinary join trees themselves stay nonempty. -/
def IsAlphaAcyclic {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) : Prop :=
  H.edges = ∅ ∨ ∃ J : SimpleGraph H.edges, IsJoinTree H J

theorem IsJoinTree.alphaAcyclic {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J) :
    IsAlphaAcyclic H := Or.inr ⟨J, hJ⟩

@[simp] theorem isAlphaAcyclic_empty (V : Type u) [DecidableEq V] :
    IsAlphaAcyclic (⟨∅⟩ : FiniteHypergraph V) := Or.inl rfl

theorem IsAlphaAcyclic.exists_joinTree {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H) (hne : H.edges.Nonempty) :
    ∃ J : SimpleGraph H.edges, IsJoinTree H J := by
  rcases hH with he | hJ
  · exact (hne.ne_empty he).elim
  · exact hJ

/-- The previous join-tree definition is recovered exactly on nonempty families. -/
theorem isAlphaAcyclic_iff_exists_joinTree {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (hne : H.edges.Nonempty) :
    IsAlphaAcyclic H ↔ ∃ J : SimpleGraph H.edges, IsJoinTree H J :=
  ⟨fun hH => hH.exists_joinTree hne, Or.inr⟩

theorem no_joinTree_of_edges_empty {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (he : H.edges = ∅) (J : SimpleGraph H.edges) :
    ¬ IsJoinTree H J := by
  intro hJ
  obtain ⟨e⟩ := hJ.1.connected.nonempty
  have hm := e.property
  simpa only [he, Finset.notMem_empty] using hm

/-- A connected induced subset of a tree contains every path between its nodes. -/
theorem tree_induce_reachable_iff {A : Type*} {J : SimpleGraph A}
    (hJ : J.IsTree) (T : Set A) {e f : A} (he : e ∈ T) (hf : f ∈ T) :
    (J.induce T).Reachable ⟨e, he⟩ ⟨f, hf⟩ ↔
      ∀ (p : J.Walk e f), p.IsPath → ∀ w ∈ p.support, w ∈ T := by
  constructor
  · intro hr p hp w hw
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have heq : p = q.map (SimpleGraph.Embedding.induce (G := J) T).toHom :=
      (hJ.existsUnique_path e f).unique hp
        (hq.map (SimpleGraph.Embedding.induce (G := J) T).injective)
    have hs : p.support = q.support.map (fun a : T => a.val) :=
      (congrArg (fun r : J.Walk e f => r.support) heq).trans
        (SimpleGraph.Walk.support_map _ _)
    rw [hs] at hw
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hw
    exact ha ▸ a.property
  · intro h
    obtain ⟨p, hp⟩ := hJ.connected.exists_isPath e f
    exact (p.induce T (h p hp)).reachable

/-- The running-intersection condition stated using the unique simple paths. -/
theorem isJoinTree_iff_paths {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (J : SimpleGraph H.edges) :
    IsJoinTree H J ↔ J.IsTree ∧
      ∀ (x : V) (e f : H.edges), x ∈ e.val → x ∈ f.val →
        ∀ (p : J.Walk e f), p.IsPath → ∀ w ∈ p.support, x ∈ w.val := by
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun x e f he hf =>
      (tree_induce_reachable_iff ht (edgesContaining H x) he hf).mp (h x e f he hf)⟩
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun x e f he hf =>
      (tree_induce_reachable_iff ht (edgesContaining H x) he hf).mpr (h x e f he hf)⟩

/-- Traces are path-convex for every finite set, not just sets of size s. -/
theorem trace_path_convex {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J)
    (S : Finset V) {e f : H.edges} (he : e ∈ trace H S) (hf : f ∈ trace H S)
    (p : J.Walk e f) (hp : p.IsPath) : ∀ w ∈ p.support, w ∈ trace H S := by
  intro w hw
  apply (mem_trace H S w).mpr
  intro x hx
  exact (isJoinTree_iff_paths H J).mp hJ |>.2 x e f
    ((mem_trace H S e).mp he hx) ((mem_trace H S f).mp hf hx) p hp w hw

/-- Lemma 2.5(i): every nonempty trace induces a tree in a join tree. -/
theorem trace_isJoinSubtree {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J)
    (S : Finset V) (hne : (trace H S).Nonempty) :
    (J.induce (↑(trace H S) : Set H.edges)).IsTree := by
  obtain ⟨e, he⟩ := hne
  letI : Nonempty (↑(trace H S) : Set H.edges) := ⟨⟨e, he⟩⟩
  refine ⟨⟨?_⟩, hJ.1.isAcyclic.induce _⟩
  intro f g
  apply (tree_induce_reachable_iff hJ.1 _ f.property g.property).mpr
  intro p hp
  exact trace_path_convex hJ S f.property g.property p hp

/-- Lemma 2.5(iii): a nonempty s-trace lies in exactly one native component. -/
theorem trace_unique_component {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (S : Finset V) (s : ℕ) (hS : S.card = s)
    (hne : (trace H S).Nonempty) :
    ∃! C : (sLineGraph H s).ConnectedComponent,
      ∀ e ∈ trace H S, (sLineGraph H s).connectedComponentMk e = C := by
  obtain ⟨e, he⟩ := hne
  refine ⟨(sLineGraph H s).connectedComponentMk e, ?_, ?_⟩
  · intro f hf
    apply SimpleGraph.ConnectedComponent.sound
    by_cases hfe : f = e
    · subst f; exact SimpleGraph.Reachable.refl _
    · exact (trace_is_clique H S s hS hf he hfe).reachable
  · intro C hC
    exact (hC e he).symm

/-- Transport a join tree along ground-vertex and hyperedge relabelings. -/
theorem IsJoinTree.transport {V W : Type*} [DecidableEq V] [DecidableEq W]
    {H : FiniteHypergraph V} {K : FiniteHypergraph W}
    {J : SimpleGraph H.edges} {L : SimpleGraph K.edges} (hJ : IsJoinTree H J)
    (ψ : V ≃ W) (φ : J ≃g L)
    (hm : ∀ x e, ψ x ∈ (φ e).val ↔ x ∈ e.val) : IsJoinTree K L := by
  apply (isJoinTree_iff_paths K L).mpr
  refine ⟨φ.isTree_iff.mp hJ.1, ?_⟩
  intro y a b ha hb p hp w hw
  have hm' (e : H.edges) : y ∈ (φ e).val ↔ ψ.symm y ∈ e.val := by
    simpa using hm (ψ.symm y) e
  have ha' : ψ.symm y ∈ (φ.symm a).val := (hm' _).mp (by simpa using ha)
  have hb' : ψ.symm y ∈ (φ.symm b).val := (hm' _).mp (by simpa using hb)
  have hw' : φ.symm w ∈ (p.map φ.symm.toHom).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  have hx := (isJoinTree_iff_paths H J).mp hJ |>.2 (ψ.symm y)
    (φ.symm a) (φ.symm b) ha' hb' (p.map φ.symm.toHom)
    (hp.map φ.symm.injective) (φ.symm w) hw'
  simpa using (hm' _).mpr hx

/-- Retain a specified subfamily of hyperedges. -/
def FiniteHypergraph.restrictEdges {V : Type u} [DecidableEq V]
    (_H : FiniteHypergraph V) (A : Finset (Finset V)) : FiniteHypergraph V := ⟨A⟩

/-- Inclusion of a retained hyperedge family into the original family. -/
def FiniteHypergraph.restrictionEmbedding {V : Type u} [DecidableEq V]
    (H : FiniteHypergraph V) (A : Finset (Finset V)) (hA : A ⊆ H.edges) :
    (H.restrictEdges A).edges ↪ H.edges where
  toFun e := ⟨e.val, hA e.property⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    exact congrArg (fun a : H.edges => a.val) h

/-- Restriction preserves a join tree when the retained induced graph is connected.
Arbitrary deletion of hyperedges need not preserve alpha-acyclicity. -/
theorem IsJoinTree.restrictEdges {V : Type u} [DecidableEq V]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J)
    (A : Finset (Finset V)) (hA : A ⊆ H.edges)
    (hc : (J.comap (H.restrictionEmbedding A hA)).Connected) :
    IsJoinTree (H.restrictEdges A) (J.comap (H.restrictionEmbedding A hA)) := by
  let r := H.restrictionEmbedding A hA
  let F := SimpleGraph.Embedding.comap r J
  apply (isJoinTree_iff_paths _ _).mpr
  refine ⟨⟨hc, hJ.1.isAcyclic.of_comap r⟩, ?_⟩
  intro x e f he hf p hp w hw
  have hw' : F w ∈ (p.map F.toHom).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  exact (isJoinTree_iff_paths H J).mp hJ |>.2 x (F e) (F f) he hf
    (p.map F.toHom) (hp.map F.injective) (F w) hw'

end Thesis
