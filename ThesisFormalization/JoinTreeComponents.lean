import Mathlib
import ThesisFormalization.NativeMetric

/-!
# Native components induce spanning join subtrees

Lemmas 3.1–3.2 and Proposition 3.3, including component hypergraph restriction.
-/

namespace Thesis

/-- In a tree, a subgraph connecting adjacent vertices must retain their edge. -/
theorem tree_adj_of_reachable_le {A : Type*} {J K : SimpleGraph A}
    (hJ : J.IsTree) (hle : K ≤ J) {e f : A} (h : J.Adj e f)
    (hr : K.Reachable e f) : K.Adj e f := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have heq : p.mapLe hle = h.toWalk :=
    (hJ.existsUnique_path e f).unique (hp.mapLe hle) h.isPath_toWalk
  have hlen : p.length = 1 := by
    have hn := congrArg (fun q : J.Walk e f => q.length) heq
    simpa [SimpleGraph.Walk.length_mapLe] using hn
  exact p.adj_of_length_eq_one hlen

variable {V : Type*} [DecidableEq V]
variable {H : FiniteHypergraph V} {J : SimpleGraph H.edges}

/-- Each native edge expands to a path using edges common to both graphs. -/
theorem native_adj_reachable_inf (hJ : IsJoinTree H J) (s : ℕ)
    {e f : H.edges} (h : (sLineGraph H s).Adj e f) :
    (J ⊓ sLineGraph H s).Reachable e f := by
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq h.2
  have he : e ∈ trace H S := (mem_trace H S e).mpr fun x hx =>
    (Finset.mem_inter.mp (hsub hx)).1
  have hf : f ∈ trace H S := (mem_trace H S f).mpr fun x hx =>
    (Finset.mem_inter.mp (hsub hx)).2
  let F : (J.induce (↑(trace H S) : Set H.edges)) →g (J ⊓ sLineGraph H s) :=
    { toFun := fun a => a.val
      map_rel' := fun {a b} hab =>
        ⟨hab, trace_is_clique H S s hcard a.property b.property (J.ne_of_adj hab)⟩ }
  exact ((trace_isJoinSubtree hJ S ⟨e, he⟩).connected
    (⟨e, he⟩ : (↑(trace H S) : Set H.edges)) ⟨f, hf⟩).map F

/-- Expand a native walk into the common-edge graph. -/
theorem native_reachable_inf (hJ : IsJoinTree H J) (s : ℕ)
    {e f : H.edges} (hr : (sLineGraph H s).Reachable e f) :
    (J ⊓ sLineGraph H s).Reachable e f := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (native_adj_reachable_inf hJ s h).trans ih

/-- Lemma 3.1: each native component is connected in the join tree. -/
theorem nativeComponent_join_connected (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : (J.induce C.supp).Connected := by
  letI : Nonempty C := C.connected_toSimpleGraph.nonempty
  refine ⟨?_⟩
  intro e f
  obtain ⟨p⟩ := native_reachable_inf hJ s
    (C.reachable_of_mem_supp e.property f.property)
  have hp : ∀ w ∈ (p.mapLe inf_le_left).support, w ∈ C.supp := by
    intro w hw
    have hw' : w ∈ p.support := by
      simpa only [SimpleGraph.Walk.support_mapLe_eq_support] using hw
    have hr := ((p.takeUntil w hw').mapLe inf_le_right).reachable
    exact (SimpleGraph.ConnectedComponent.sound hr).symm.trans e.property
  exact ((p.mapLe inf_le_left).induce C.supp hp).reachable

/-- Lemma 3.1: the connected induced join graph is a subtree. -/
theorem nativeComponent_isJoinSubtree (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : (J.induce C.supp).IsTree :=
  ⟨nativeComponent_join_connected hJ s C, hJ.1.isAcyclic.induce _⟩

/-- Unique join paths between component vertices remain in the component. -/
theorem nativeComponent_path_convex (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) {e f : H.edges}
    (he : e ∈ C.supp) (hf : f ∈ C.supp) (p : J.Walk e f) (hp : p.IsPath) :
    ∀ w ∈ p.support, w ∈ C.supp :=
  (tree_induce_reachable_iff hJ.1 C.supp he hf).mp
    (nativeComponent_join_connected hJ s C ⟨e, he⟩ ⟨f, hf⟩) p hp

/-- Lemma 3.2 in a stronger form: native reachability forces a join edge to be native. -/
theorem join_adj_of_native_reachable (hJ : IsJoinTree H J) (s : ℕ)
    {e f : H.edges} (he : J.Adj e f) (hr : (sLineGraph H s).Reachable e f) :
    (sLineGraph H s).Adj e f :=
  (tree_adj_of_reachable_le hJ.1 inf_le_left he (native_reachable_inf hJ s hr)).2

/-- Lemma 3.2: join-tree edges inside a component are native edges. -/
theorem joinComponent_le_nativeComponent (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : J.induce C.supp ≤ C.toSimpleGraph := by
  intro e f h
  exact join_adj_of_native_reachable hJ s h
    (C.reachable_of_mem_supp e.property f.property)

/-- Proposition 3.3: on the common vertex set C, the join graph is a spanning tree.
This also covers singleton components. -/
theorem joinComponent_isSpanningTree (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    (J.induce C.supp).IsTree ∧ J.induce C.supp ≤ C.toSimpleGraph :=
  ⟨nativeComponent_isJoinSubtree hJ s C, joinComponent_le_nativeComponent hJ s C⟩

/-- Restricting to a native component preserves distances in the join tree. -/
theorem nativeComponent_join_dist_eq (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (e f : C) :
    (J.induce C.supp).dist e f = J.dist e.val f.val :=
  tree_induce_dist_eq hJ.1 C.supp (nativeComponent_join_connected hJ s C) e f

/-- The hyperedge family belonging to one native component. -/
noncomputable def componentEdges (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : Finset (Finset V) := by
  classical
  exact (Finset.univ.filter (fun e : H.edges => e ∈ C.supp)).image Subtype.val

/-- Component edge families contain only original hyperedges. -/
theorem componentEdges_subset (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : componentEdges H s C ⊆ H.edges := by
  classical
  intro e he
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  exact a.property

/-- Membership in the component edge family is precisely component membership. -/
@[simp] theorem mem_componentEdges (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (e : H.edges) :
    e.val ∈ componentEdges H s C ↔ e ∈ C.supp := by
  classical
  simp only [componentEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, heq⟩
    have h : a = e := Subtype.ext heq
    simpa only [h] using ha
  · intro he
    exact ⟨e, he, rfl⟩

/-- Retain exactly the hyperedges belonging to a native component. -/
noncomputable def componentHypergraph (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : FiniteHypergraph V :=
  H.restrictEdges (componentEdges H s C)

/-- Identify the restricted hyperedges with the component's vertices. -/
noncomputable def componentEdgeEquiv (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : (componentHypergraph H s C).edges ≃ C where
  toFun e :=
    ⟨H.restrictionEmbedding (componentEdges H s C) (componentEdges_subset H s C) e,
      (mem_componentEdges H s C _).mp e.property⟩
  invFun e := ⟨e.val.val, (mem_componentEdges H s C e.val).mpr e.property⟩
  left_inv e := by apply Subtype.ext; rfl
  right_inv e := by apply Subtype.ext; apply Subtype.ext; rfl

/-- The restricted native graph is exactly the original induced component. -/
noncomputable def componentLineGraphIso (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    sLineGraph (componentHypergraph H s C) s ≃g C.toSimpleGraph where
  toEquiv := componentEdgeEquiv H s C
  map_rel_iff' := by intro e f; rfl

/-- The component hypergraph inherits the restricted join tree. -/
theorem componentHypergraph_isJoinTree (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    IsJoinTree (componentHypergraph H s C)
      (J.comap (H.restrictionEmbedding (componentEdges H s C)
        (componentEdges_subset H s C))) := by
  let φ : J.comap (H.restrictionEmbedding (componentEdges H s C)
      (componentEdges_subset H s C)) ≃g J.induce C.supp :=
    { toEquiv := componentEdgeEquiv H s C
      map_rel_iff' := by intro e f; rfl }
  exact hJ.restrictEdges (componentEdges H s C) (componentEdges_subset H s C)
    (φ.connected_iff.mpr (nativeComponent_join_connected hJ s C))

/-- Alpha-acyclicity is preserved when retaining a native component. -/
theorem componentHypergraph_alphaAcyclic (hH : IsAlphaAcyclic H) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    IsAlphaAcyclic (componentHypergraph H s C) := by
  have hne : H.edges.Nonempty := by
    obtain ⟨e⟩ := C.connected_toSimpleGraph.nonempty
    exact ⟨e.val.val, e.val.property⟩
  obtain ⟨J, hJ⟩ := hH.exists_joinTree hne
  exact Or.inr ⟨_, componentHypergraph_isJoinTree hJ s C⟩

end Thesis
