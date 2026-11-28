import Mathlib
import ThesisFormalization.TreeRealization

/-!
# Connected graph metrics and native hyperedge metrics

The wrapper records the graph and its connectedness proof, so distinct graphs
on the same vertices do not supply competing metric instances.
-/

namespace Thesis

/-- A vertex equipped with the metric of a specified connected graph. -/
@[ext] structure GraphMetric {A : Type*} (G : SimpleGraph A) (_hG : G.Connected) where
  vertex : A

/-- Forget the metric wrapper without changing the set of vertices. -/
def GraphMetric.vertexEquiv {A : Type*} (G : SimpleGraph A) (hG : G.Connected) :
    GraphMetric G hG ≃ A where
  toFun x := x.vertex
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {A : Type*} [Finite A] (G : SimpleGraph A) (hG : G.Connected) :
    Fintype (GraphMetric G hG) := by
  classical
  letI := Fintype.ofFinite A
  exact Fintype.ofEquiv A (GraphMetric.vertexEquiv G hG).symm

/-- Graph metric wrappers preserve the number of vertices. -/
@[simp] theorem GraphMetric.card {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.Connected) :
    Fintype.card (GraphMetric G hG) = Fintype.card A :=
  Fintype.card_congr (GraphMetric.vertexEquiv G hG)

noncomputable instance {A : Type*} (G : SimpleGraph A) (hG : G.Connected) :
    MetricSpace (GraphMetric G hG) where
  dist x y := (G.dist x.vertex y.vertex : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    exact_mod_cast hG.dist_triangle (u := x.vertex) (v := y.vertex) (w := z.vertex)
  eq_of_dist_eq_zero := by
    intro x y h
    apply GraphMetric.ext
    apply hG.dist_eq_zero_iff.mp
    exact_mod_cast h

/-- The wrapper distance is the real-valued shortest-path distance. -/
@[simp] theorem GraphMetric.dist_eq {A : Type*} (G : SimpleGraph A) (hG : G.Connected)
    (x y : GraphMetric G hG) : dist x y = (G.dist x.vertex y.vertex : ℝ) := rfl

/-- A connected component with its induced shortest-path metric. -/
abbrev ComponentMetric {A : Type*} (G : SimpleGraph A) (C : G.ConnectedComponent) :=
  GraphMetric C.toSimpleGraph C.connected_toSimpleGraph

/-- The paper's native s-line metric, defined componentwise. -/
abbrev NativeMetric {V : Type*} [DecidableEq V] (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) := ComponentMetric (sLineGraph H s) C

/-- Graph isomorphisms preserve connected shortest-path distances. -/
theorem graphIso_dist_eq {A B : Type*} {G : SimpleGraph A} {K : SimpleGraph B}
    (φ : G ≃g K) (hG : G.Connected) (u v : A) :
    K.dist (φ u) (φ v) = G.dist u v := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    have h := K.dist_le (p.map φ.toHom)
    simpa [SimpleGraph.Walk.length_map, hp] using h
  · obtain ⟨q, hq⟩ := (φ.connected_iff.mp hG).exists_walk_length_eq_dist (φ u) (φ v)
    have h := G.dist_le (q.map φ.symm.toHom)
    simpa [SimpleGraph.Walk.length_map, hq] using h

/-- Upgrade a graph isomorphism to an isometric equivalence of graph metrics. -/
noncomputable def graphIsoIsometry {A B : Type*} {G : SimpleGraph A} {K : SimpleGraph B}
    (φ : G ≃g K) (hG : G.Connected) (hK : K.Connected) :
    GraphMetric G hG ≃ᵢ GraphMetric K hK where
  toFun x := ⟨φ x.vertex⟩
  invFun y := ⟨φ.symm y.vertex⟩
  left_inv x := by cases x; simp
  right_inv y := by cases y; simp
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change (K.dist (φ x.vertex) (φ y.vertex) : ℝ) = (G.dist x.vertex y.vertex : ℝ)
    exact_mod_cast graphIso_dist_eq φ hG x.vertex y.vertex

/-- Every vertex of a connected graph lies in any of its components. -/
theorem connected_mem_component {A : Type*} {G : SimpleGraph A} (hG : G.Connected)
    (C : G.ConnectedComponent) (u : A) : u ∈ C.supp := by
  refine C.ind ?_
  intro v
  exact SimpleGraph.ConnectedComponent.sound (hG u v)

/-- A connected graph is isomorphic to the graph induced by its sole component. -/
noncomputable def connectedComponentIso {A : Type*} {G : SimpleGraph A}
    (hG : G.Connected) (C : G.ConnectedComponent) : G ≃g C.toSimpleGraph where
  toFun u := ⟨u, connected_mem_component hG C u⟩
  invFun u := u.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro u v; rfl

/-- Proposition 2.2's metric consequence, with an explicit native component. -/
noncomputable def graphRealization_nativeIso {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (hG : G.Connected) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph (graphRealization G s) s).ConnectedComponent) :
    GraphMetric G hG ≃ᵢ NativeMetric (graphRealization G s) s C :=
  graphIsoIsometry
    ((graphRealizationIso G s hs).trans
      (connectedComponentIso ((graphRealizationIso G s hs).connected_iff.mp hG) C))
    hG C.connected_toSimpleGraph

/-- Corollary 2.3: every finite connected graph metric occurs as a native metric. -/
theorem exists_nativeMetric_isometry {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (hG : G.Connected) (s : ℕ) (hs : 0 < s) :
    ∃ (H : FiniteHypergraph (RealizationVertex U s))
      (C : (sLineGraph H s).ConnectedComponent),
      Nonempty (GraphMetric G hG ≃ᵢ NativeMetric H s C) := by
  classical
  let u : U := Classical.choice hG.nonempty
  let C := (sLineGraph (graphRealization G s) s).connectedComponentMk
    (realizationEquiv G s u)
  exact ⟨graphRealization G s, C, ⟨graphRealization_nativeIso G hG s hs C⟩⟩

/-- The converse of Corollary 2.3 is the defining connected graph of a component. -/
theorem nativeMetric_is_graphMetric {V : Type*} [DecidableEq V]
    (H : FiniteHypergraph V) (s : ℕ) (C : (sLineGraph H s).ConnectedComponent) :
    ∃ (G : SimpleGraph C) (hG : G.Connected),
      Nonempty (NativeMetric H s C ≃ᵢ GraphMetric G hG) :=
  ⟨C.toSimpleGraph, C.connected_toSimpleGraph, ⟨IsometryEquiv.refl _⟩⟩

/-- Theorem 7.1's tree metric is realized isometrically by the native metric. -/
noncomputable def treeRealization_nativeIso {U : Type*} [Fintype U] [DecidableEq U]
    (Q : SimpleGraph U) (hQ : Q.IsTree) (s : ℕ) (hs : 0 < s)
    (C : (sLineGraph (treeRealization Q s) s).ConnectedComponent) :
    GraphMetric Q hQ.connected ≃ᵢ NativeMetric (treeRealization Q s) s C :=
  graphRealization_nativeIso Q hQ.connected s hs C

/-- Connected induced subtrees preserve ambient tree distances. -/
theorem tree_induce_dist_eq {A : Type*} {J : SimpleGraph A} (hJ : J.IsTree)
    (T : Set A) (hc : (J.induce T).Connected) (u v : T) :
    (J.induce T).dist u v = J.dist u.val v.val := by
  obtain ⟨p, hp, hplen⟩ := hJ.connected.exists_path_of_dist u.val v.val
  obtain ⟨q, hq, hqlen⟩ := hc.exists_path_of_dist u v
  let F := SimpleGraph.Embedding.induce (G := J) T
  have heq : p = q.map F.toHom :=
    (hJ.existsUnique_path u.val v.val).unique hp (hq.map F.injective)
  have hlen : p.length = q.length :=
    (congrArg (fun r : J.Walk u.val v.val => r.length) heq).trans
      (SimpleGraph.Walk.length_map _ _)
  omega

/-- The inclusion of a connected induced subtree is an isometry. -/
theorem tree_induce_isometry {A : Type*} {J : SimpleGraph A} (hJ : J.IsTree)
    (T : Set A) (hc : (J.induce T).Connected) :
    Isometry (fun x : GraphMetric (J.induce T) hc =>
      (⟨x.vertex.val⟩ : GraphMetric J hJ.connected)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  change (J.dist x.vertex.val y.vertex.val : ℝ) =
    ((J.induce T).dist x.vertex y.vertex : ℝ)
  exact_mod_cast (tree_induce_dist_eq hJ T hc x.vertex y.vertex).symm

end Thesis
