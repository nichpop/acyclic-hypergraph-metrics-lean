import ThesisFormalization.NeighborhoodBalls

/-!
# Shared parents for distance-layer clusters

At level `k`, delete lower vertices and edges between two level-`k` vertices.
The boundary vertices of each remaining component have a common predecessor.
-/

namespace Thesis

def layerBridgeGraph {A : Type*} (G : SimpleGraph A) (r : A) (k : ℕ) : SimpleGraph A where
  Adj a b := G.Adj a b ∧ k ≤ G.dist r a ∧ k ≤ G.dist r b ∧
    (k < G.dist r a ∨ k < G.dist r b)
  symm.symm _ _ h := ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

def layerHighSupport {A : Type*} (G : SimpleGraph A) (r : A) (k : ℕ)
    (C : (layerBridgeGraph G r k).ConnectedComponent) : Set A :=
  {z | ∃ a ∈ C.supp, k < G.dist r a ∧ ClosedAdjacent G a z}

theorem layer_component_mem_highSupport {A : Type*} (G : SimpleGraph A)
    (r : A) (k : ℕ) (C : (layerBridgeGraph G r k).ConnectedComponent)
    (hC : ∃ a ∈ C.supp, k < G.dist r a) {b : A} (hb : b ∈ C.supp) :
    b ∈ layerHighSupport G r k C := by
  by_cases hh : k < G.dist r b
  · exact ⟨b, hb, hh, Or.inl rfl⟩
  · obtain ⟨a, ha, hhigh⟩ := hC
    have hne : b ≠ a := by intro he; subst b; exact hh hhigh
    obtain ⟨q⟩ := C.reachable_of_mem_supp hb ha
    have hadj := q.adj_snd (q.not_nil_of_ne hne)
    have hsnd := C.mem_supp_of_adj_mem_supp hb hadj
    have hh' : k < G.dist r q.snd := hadj.2.2.2.resolve_left hh
    exact ⟨q.snd, hsnd, hh', Or.inr hadj.1.symm⟩

theorem layerHighSupport_connected {A : Type*} {G T : SimpleGraph A}
    (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected)
    (r : A) (k : ℕ) (C : (layerBridgeGraph G r k).ConnectedComponent)
    (hC : ∃ a ∈ C.supp, k < G.dist r a) :
    (T.induce (layerHighSupport G r k C)).Connected := by
  let S := layerHighSupport G r k C
  have hmem (a : A) (ha : a ∈ C.supp) : a ∈ S :=
    layer_component_mem_highSupport G r k C hC ha
  have hN (a : A) (ha : a ∈ C.supp) (hh : k < G.dist r a) :
      {b | ClosedAdjacent G a b} ⊆ S := fun b hb => ⟨a, ha, hh, hb⟩
  have hedge (a b : A) (ha : a ∈ C.supp) (hb : b ∈ C.supp)
      (hab : (layerBridgeGraph G r k).Adj a b) :
      (T.induce S).Reachable ⟨a, hmem a ha⟩ ⟨b, hmem b hb⟩ := by
    rcases hab.2.2.2 with hh | hh
    · exact ((hc a) ⟨a, Or.inl rfl⟩ ⟨b, Or.inr hab.1⟩).map
        (T.induceHomOfLE (hN a ha hh)).toHom
    · exact ((hc b) ⟨a, Or.inr hab.1.symm⟩ ⟨b, Or.inl rfl⟩).map
        (T.induceHomOfLE (hN b hb hh)).toHom
  have hwalk : ∀ {a b} (q : (layerBridgeGraph G r k).Walk a b)
      (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      (T.induce S).Reachable ⟨a, hmem a ha⟩ ⟨b, hmem b hb⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q ih =>
      intro ha hc
      have hb := C.mem_supp_of_adj_mem_supp ha hab
      exact (hedge a b ha hb hab).trans (ih hb hc)
  obtain ⟨a, ha, hh⟩ := hC
  have haS := hmem a ha
  have hr (z : A) (hz : z ∈ S) : (T.induce S).Reachable ⟨z, hz⟩ ⟨a, haS⟩ := by
    obtain ⟨b, hb, hhigh, hbz⟩ := hz
    have hzR := ((hc b) ⟨z, hbz⟩ ⟨b, Or.inl rfl⟩).map
      (T.induceHomOfLE (hN b hb hhigh)).toHom
    obtain ⟨q⟩ := C.reachable_of_mem_supp hb ha
    exact hzR.trans (hwalk q hb ha)
  letI : Nonempty S := ⟨⟨a, haS⟩⟩
  exact ⟨fun x y => (hr x.val x.property).trans (hr y.val y.property).symm⟩

theorem layerHighSupport_disjoint_ball {A : Type*} {G : SimpleGraph A}
    (hG : G.Connected) (r : A) {k : ℕ} (hk : 0 < k)
    (C : (layerBridgeGraph G r k).ConnectedComponent) :
    Disjoint (layerHighSupport G r k C) (graphBall G r (k - 1)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a, ha, hh, haz⟩ hz
  have h := closedAdjacent_dist_le hG r haz.symm
  change G.dist r z ≤ k - 1 at hz
  omega

/-- Every nonempty level boundary admits one predecessor for the whole cluster. -/
theorem layer_component_common_predecessor {A : Type*} [Finite A]
    {G T : SimpleGraph A} (hG : G.Connected) (hT : T.IsTree)
    (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected)
    (r : A) {k : ℕ} (hk : 0 < k)
    (C : (layerBridgeGraph G r k).ConnectedComponent)
    (hboundary : ∃ a ∈ C.supp, G.dist r a = k) :
    ∃ p, G.dist r p + 1 = k ∧ ∀ a ∈ C.supp, G.dist r a = k → G.Adj a p := by
  classical
  obtain ⟨a₀, ha₀, hd₀⟩ := hboundary
  have hne₀ : a₀ ≠ r := by intro he; subst a₀; simp only [SimpleGraph.dist_self] at hd₀; omega
  have hinter (a : A) (ha : G.dist r a = k) :
      ({b | ClosedAdjacent G a b} ∩ graphBall G r (k - 1)).Nonempty := by
    have hne : a ≠ r := by intro he; subst a; simp only [SimpleGraph.dist_self] at ha; omega
    obtain ⟨b, hab, hd⟩ := connected_exists_predecessor hG r a hne
    exact ⟨b, Or.inr hab, by change G.dist r b ≤ k - 1; omega⟩
  by_cases hhigh : ∃ a ∈ C.supp, k < G.dist r a
  · let D := treeRootData hT r
    have hDT : D.graph = T := treeRootData_graph hT r
    let B := graphBall G r (k - 1)
    let S := layerHighSupport G r k C
    have hB : (D.graph.induce B).Connected := by
      rw [hDT]; exact neighborhoodTree_ball_connected hG hT hc r (k - 1)
    have hS : (D.graph.induce S).Connected := by
      rw [hDT]; exact layerHighSupport_connected hc r k C hhigh
    have hN (a : A) : (D.graph.induce {b | ClosedAdjacent G a b}).Connected := by
      rw [hDT]; exact hc a
    have hr : D.root ∈ B := by simp [D, treeRootData, B, graphBall]
    let F : Set (Set A) := {R | ∃ a ∈ C.supp, G.dist r a = k ∧
      R = {b | ClosedAdjacent G a b}}
    have hF : ∀ R ∈ F, (D.graph.induce R).Connected := by
      rintro R ⟨a, ha, hd, rfl⟩; exact hN a
    have hFB : ∀ R ∈ F, (R ∩ B).Nonempty := by
      rintro R ⟨a, ha, hd, rfl⟩; exact hinter a hd
    have hcommon : ∀ R ∈ F, D.gate S hS ∈ R := by
      rintro R ⟨a, ha, hd, rfl⟩
      exact D.outside_gate_mem B S _ hB hS (hN a) hr
        (layerHighSupport_disjoint_ball hG r hk C) (hinter a hd)
        ⟨a, Or.inl rfl, layer_component_mem_highSupport G r k C hhigh ha⟩
    obtain ⟨p, hpB, hp⟩ := D.common_point_in_subtree B hB hr F hF hFB hcommon
    have hpa (a : A) (ha : a ∈ C.supp) (hd : G.dist r a = k) : G.Adj a p := by
      have hm : ClosedAdjacent G a p := hp _ ⟨a, ha, hd, rfl⟩
      apply hm.resolve_left
      intro he
      change G.dist r p ≤ k - 1 at hpB
      rw [he] at hd
      omega
    have hdist := closedAdjacent_dist_le hG r (Or.inr (hpa a₀ ha₀ hd₀).symm)
    have hpdist : G.dist r p ≤ k - 1 := hpB
    exact ⟨p, by omega, hpa⟩
  · obtain ⟨p, hap, hdp⟩ := connected_exists_predecessor hG r a₀ hne₀
    refine ⟨p, hdp.trans hd₀, ?_⟩
    intro a ha hd
    have he : a = a₀ := by
      by_contra hne
      obtain ⟨q⟩ := C.reachable_of_mem_supp ha ha₀
      have hadj := q.adj_snd (q.not_nil_of_ne hne)
      rcases hadj.2.2.2 with hh | hh
      · exact hhigh ⟨a, ha, hh⟩
      · exact hhigh ⟨q.snd, C.mem_supp_of_adj_mem_supp ha hadj, hh⟩
    exact he ▸ hap

end Thesis
