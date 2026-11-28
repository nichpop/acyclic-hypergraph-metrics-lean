import ThesisFormalization.LayerClusters

/-!
# Multiplicative four-spanning trees

Choose a common predecessor for each distance-layer cluster. Parent edges
decrease graph distance, and each original edge has tree distance at most four.
-/

namespace Thesis

noncomputable def layerParent {A : Type*} (G : SimpleGraph A) (r : A) (k : ℕ)
    (C : (layerBridgeGraph G r k).ConnectedComponent) : A := by
  classical
  exact if h : ∃ p, G.dist r p + 1 = k ∧
      ∀ a ∈ C.supp, G.dist r a = k → G.Adj a p
    then Classical.choose h else r

theorem layerParent_spec {A : Type*} [Finite A] {G T : SimpleGraph A}
    (hG : G.Connected) (hT : T.IsTree)
    (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected)
    (r : A) {k : ℕ} (hk : 0 < k)
    (C : (layerBridgeGraph G r k).ConnectedComponent)
    (hboundary : ∃ a ∈ C.supp, G.dist r a = k) :
    G.dist r (layerParent G r k C) + 1 = k ∧
      ∀ a ∈ C.supp, G.dist r a = k → G.Adj a (layerParent G r k C) := by
  classical
  have hex := layer_component_common_predecessor hG hT hc r hk C hboundary
  simpa only [layerParent, dif_pos hex] using Classical.choose_spec hex

noncomputable def spannerParent {A : Type*} (G : SimpleGraph A) (r a : A) : A :=
  layerParent G r (G.dist r a) ((layerBridgeGraph G r (G.dist r a)).connectedComponentMk a)

@[simp] theorem spannerParent_root {A : Type*} (G : SimpleGraph A) (r : A) :
    spannerParent G r r = r := by
  classical
  simp [spannerParent, layerParent]

theorem spannerParent_eq_of_reachable {A : Type*} (G : SimpleGraph A) (r : A)
    {k : ℕ} {a b : A} (ha : G.dist r a = k) (hb : G.dist r b = k)
    (hab : (layerBridgeGraph G r k).Reachable a b) :
    spannerParent G r a = spannerParent G r b := by
  unfold spannerParent
  rw [ha, hb, SimpleGraph.ConnectedComponent.eq.mpr hab]

theorem neighborhoodTree_exists_fourSpanningTree {A : Type*} [Finite A]
    {G T : SimpleGraph A} (hG : G.Connected) (hT : T.IsTree)
    (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected) (r : A) :
    ∃ E : SimpleGraph A, E.IsTree ∧ E ≤ G ∧ ∀ x y, E.dist x y ≤ 4 * G.dist x y := by
  let p := spannerParent G r
  have hp (a : A) (ha : a ≠ r) : G.Adj a (p a) ∧ G.dist r (p a) + 1 = G.dist r a := by
    have hk : 0 < G.dist r a := hG.pos_dist_of_ne ha.symm
    have hspec := layerParent_spec hG hT hc r hk
      ((layerBridgeGraph G r (G.dist r a)).connectedComponentMk a) ⟨a, rfl, rfl⟩
    exact ⟨hspec.2 a rfl rfl, hspec.1⟩
  let D : RankedRoot A := {
    root := r
    parent := p
    rank := G.dist r
    parent_lt := by intro a ha; have h := (hp a ha).2; omega }
  have hDT := D.isTree
  have hle : D.graph ≤ G := by
    intro a b hab
    rcases hab with ⟨ha, he⟩ | ⟨hb, he⟩
    · change p a = b at he
      exact he ▸ (hp a ha).1
    · change p b = a at he
      exact (he ▸ (hp b hb).1).symm
  have hstep (a : A) : D.graph.dist a (p a) ≤ 1 := by
    by_cases ha : a = r
    · subst a
      have he : p r = r := spannerParent_root G r
      rw [he, SimpleGraph.dist_self]
      omega
    · have hadj : D.graph.Adj a (p a) := Or.inl ⟨ha, rfl⟩
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  have hsame {k : ℕ} {a b : A} (ha : G.dist r a = k) (hb : G.dist r b = k)
      (hab : (layerBridgeGraph G r k).Reachable a b) : D.graph.dist a b ≤ 2 := by
    have he : p a = p b := spannerParent_eq_of_reachable G r ha hb hab
    have ht := D.connected.dist_triangle (u := a) (v := p a) (w := b)
    have hsa := hstep a
    have hsb := hstep b
    rw [he, SimpleGraph.dist_comm (u := p b) (v := b)] at ht
    rw [he] at hsa
    omega
  have horiented (x y : A) (hxy : G.Adj x y) (hlevels : G.dist r y ≤ G.dist r x) :
      D.graph.dist x y ≤ 4 := by
    have hx : x ≠ r := by
      intro he
      have hzero : G.dist r y = 0 := by
        rw [he, SimpleGraph.dist_self] at hlevels
        omega
      have hy : r = y := hG.dist_eq_zero_iff.mp hzero
      exact hxy.ne (he.trans hy)
    have hpx := hp x hx
    let k := G.dist r (p x)
    have hdx : G.dist r x = k + 1 := hpx.2.symm
    have hux : (layerBridgeGraph G r k).Adj (p x) x :=
      ⟨hpx.1.symm, le_refl _, by omega, Or.inr (by omega)⟩
    have hbound := closedAdjacent_dist_le hG r (Or.inr hxy.symm)
    by_cases heq : G.dist r x = G.dist r y
    · have hy : y ≠ r := by
        intro he
        rw [he, SimpleGraph.dist_self] at heq
        omega
      have hpy := hp y hy
      have hdy : G.dist r (p y) = k := by omega
      have huv : (layerBridgeGraph G r k).Reachable (p x) (p y) := by
        have hxy' : (layerBridgeGraph G r k).Adj x y :=
          ⟨hxy, by omega, by omega, Or.inl (by omega)⟩
        have hyv : (layerBridgeGraph G r k).Adj y (p y) :=
          ⟨hpy.1, by omega, by omega, Or.inl (by omega)⟩
        exact (hux.reachable.trans hxy'.reachable).trans hyv.reachable
      have hd := hsame (show G.dist r (p x) = k from rfl) hdy huv
      have ht₁ := D.connected.dist_triangle (u := x) (v := p x) (w := y)
      have ht₂ := D.connected.dist_triangle (u := p x) (v := p y) (w := y)
      have hsx := hstep x
      have hsy := hstep y
      rw [SimpleGraph.dist_comm (u := p y) (v := y)] at ht₂
      omega
    · have hdy : G.dist r y = k := by omega
      have hxy' : (layerBridgeGraph G r k).Adj x y :=
        ⟨hxy, by omega, by omega, Or.inl (by omega)⟩
      have hd := hsame (show G.dist r (p x) = k from rfl) hdy
        (hux.reachable.trans hxy'.reachable)
      have ht := D.connected.dist_triangle (u := x) (v := p x) (w := y)
      have hsx := hstep x
      omega
  have hedge (x y : A) (hxy : G.Adj x y) : D.graph.dist x y ≤ 4 := by
    rcases Nat.le_total (G.dist r y) (G.dist r x) with hh | hh
    · exact horiented x y hxy hh
    · rw [SimpleGraph.dist_comm]
      exact horiented y x hxy.symm hh
  refine ⟨D.graph, hDT, hle, ?_⟩
  intro x y
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x y
  have hw := walk_dist_le_mul_length D.connected 4 hedge q
  simpa only [hq] using hw

theorem IsDuallyChordal.exists_fourSpanningTree {A : Type*} [Fintype A]
    {G : SimpleGraph A} (h : IsDuallyChordal G) (hG : G.Connected) :
    ∃ E : SimpleGraph A, E.IsTree ∧ E ≤ G ∧ ∀ x y, E.dist x y ≤ 4 * G.dist x y := by
  letI : Nonempty A := hG.nonempty
  obtain ⟨T, hT, hc⟩ := h.neighborhoodTree
  obtain ⟨r⟩ := hG.nonempty
  exact neighborhoodTree_exists_fourSpanningTree hG hT hc r

end Thesis
