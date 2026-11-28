import ThesisFormalization.OrdinaryLineCharacterization

/-!
# Balls and intersections in a neighborhood-compatible tree

These lemmas supply the subtree geometry for the four-spanning-tree construction.
-/

namespace Thesis

theorem connected_exists_predecessor {A : Type*} {G : SimpleGraph A}
    (hG : G.Connected) (r a : A) (hne : a ≠ r) :
    ∃ b, G.Adj a b ∧ G.dist r b + 1 = G.dist r a := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist a r
  have hn := q.not_nil_of_ne hne
  have hadj := q.adj_snd hn
  have hd := G.dist_le q.tail
  have hl := q.length_tail_add_one hn
  have ht := hG.dist_triangle (u := a) (v := q.snd) (w := r)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
  refine ⟨q.snd, hadj, ?_⟩
  rw [SimpleGraph.dist_comm (u := r) (v := q.snd),
    SimpleGraph.dist_comm (u := r) (v := a)]
  omega

theorem closedAdjacent_dist_le {A : Type*} {G : SimpleGraph A}
    (hG : G.Connected) (r : A) {a b : A} (hab : ClosedAdjacent G a b) :
    G.dist r b ≤ G.dist r a + 1 := by
  rcases hab with he | hadj
  · subst b; omega
  · have h := hG.dist_triangle (u := r) (v := a) (w := b)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h
    exact h

def graphBall {A : Type*} (G : SimpleGraph A) (r : A) (k : ℕ) : Set A :=
  {a | G.dist r a ≤ k}

def neighborhoodExpansion {A : Type*} (G : SimpleGraph A) (S : Set A) : Set A :=
  {b | ∃ a ∈ S, ClosedAdjacent G a b}

theorem neighborhoodExpansion_connected {A : Type*} {G T : SimpleGraph A}
    (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected)
    (S : Set A) (hS : (T.induce S).Connected) :
    (T.induce (neighborhoodExpansion G S)).Connected := by
  obtain ⟨r⟩ := hS.nonempty
  have hsub : S ⊆ neighborhoodExpansion G S := fun a ha => ⟨a, ha, Or.inl rfl⟩
  apply T.induce_connected_of_patches r.val (hsub r.property)
  rintro b ⟨a, ha, hab⟩
  let N : Set A := {b | ClosedAdjacent G a b}
  have hu : S ∪ N ⊆ neighborhoodExpansion G S := by
    rintro z (hz | hz)
    · exact hsub hz
    · exact ⟨a, ha, hz⟩
  have hconn : (T.induce (S ∪ N)).Connected :=
    SimpleGraph.induce_union_connected hS.preconnected (hc a).preconnected
      ⟨a, ha, Or.inl rfl⟩
  exact ⟨S ∪ N, hu, Or.inl r.property, Or.inr hab,
    hconn ⟨r.val, Or.inl r.property⟩ ⟨b, Or.inr hab⟩⟩

theorem graphBall_succ {A : Type*} {G : SimpleGraph A} (hG : G.Connected)
    (r : A) (k : ℕ) :
    graphBall G r (k + 1) = neighborhoodExpansion G (graphBall G r k) := by
  ext a
  constructor
  · intro ha
    by_cases he : a = r
    · subst a; exact ⟨r, by simp [graphBall], Or.inl rfl⟩
    · obtain ⟨b, hab, hb⟩ := connected_exists_predecessor hG r a he
      exact ⟨b, by change G.dist r b ≤ k; change G.dist r a ≤ k + 1 at ha; omega,
        Or.inr hab.symm⟩
  · rintro ⟨b, hb, hab⟩
    exact (closedAdjacent_dist_le hG r hab).trans (Nat.add_le_add_right hb 1)

theorem neighborhoodTree_ball_connected {A : Type*} {G T : SimpleGraph A}
    (hG : G.Connected) (hT : T.IsTree)
    (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected)
    (r : A) (k : ℕ) : (T.induce (graphBall G r k)).Connected := by
  induction k with
  | zero =>
    let D := treeRootData hT r
    rw [← treeRootData_graph hT r]
    apply D.connected_of_parent_closed _ r (by simp [graphBall])
    · intro a ha; exact D.rank_root_le a
    · intro a ha hne
      have he : r = a := hG.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
      exact (hne he.symm).elim
  | succ k ih =>
    rw [graphBall_succ hG r k]
    exact neighborhoodExpansion_connected hc _ ih

namespace RankedRoot

/-- Project a shared point of subtrees into a root-containing subtree. -/
theorem common_point_in_subtree {A : Type*} [Finite A] (D : RankedRoot A)
    (B : Set A) (hB : (D.graph.induce B).Connected) (hr : D.root ∈ B)
    (F : Set (Set A)) (hF : ∀ S ∈ F, (D.graph.induce S).Connected)
    (hinter : ∀ S ∈ F, (S ∩ B).Nonempty)
    {z : A} (hz : ∀ S ∈ F, z ∈ S) : ∃ p ∈ B, ∀ S ∈ F, p ∈ S := by
  have h : ∀ n, ∀ z, D.rank z = n → (∀ S ∈ F, z ∈ S) →
      ∃ p ∈ B, ∀ S ∈ F, p ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hzn hz
      by_cases hzb : z ∈ B
      · exact ⟨z, hzb, hz⟩
      · have hzr : z ≠ D.root := fun he => hzb (he.symm ▸ hr)
        have hp := D.parent_lt z hzr
        apply ih _ (by omega) (D.parent z) rfl
        intro S hs
        obtain ⟨w, hwS, hwB⟩ := hinter S hs
        have hg : D.gate S (hF S hs) ∈ B := by
          apply D.gate_mem_of_inter S B (hF S hs) hB hwS hwB
          rw [D.gate_eq_root B hB hr]
          exact D.rank_root_le _
        exact D.gate_parent_mem S (hF S hs) (hz S hs) (fun he => hzb (he.symm ▸ hg))
  exact h _ z rfl hz

/-- A subtree outside a rooted subtree has one shared attachment in every
subtree that meets both sets. -/
theorem outside_gate_mem {A : Type*} [Finite A] (D : RankedRoot A)
    (B S R : Set A) (hB : (D.graph.induce B).Connected)
    (hS : (D.graph.induce S).Connected) (hR : (D.graph.induce R).Connected)
    (hr : D.root ∈ B) (hdis : Disjoint S B)
    (hRB : (R ∩ B).Nonempty) (hRS : (R ∩ S).Nonempty) : D.gate S hS ∈ R := by
  obtain ⟨b, hbR, hbB⟩ := hRB
  obtain ⟨s, hsR, hsS⟩ := hRS
  have hgR : D.gate R hR ∈ B := by
    apply D.gate_mem_of_inter R B hR hB hbR hbB
    rw [D.gate_eq_root B hB hr]
    exact D.rank_root_le _
  have hlt : D.rank (D.gate R hR) < D.rank (D.gate S hS) := by
    by_contra hnot
    have hm := D.gate_mem_of_inter R S hR hS hsR hsS (by omega)
    exact (Set.disjoint_left.mp hdis hm hgR)
  exact D.gate_mem_of_inter S R hS hR hsS hsR hlt.le

end RankedRoot

end Thesis
