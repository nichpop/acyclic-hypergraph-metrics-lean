import ThesisFormalization.RootedTreeMetrics

/-!
# Rooted finite trees and gates of connected subtrees

Ranks strictly decrease along parent edges. Gates are the unique minimum-rank
vertices of connected subtrees, with parent closure above that vertex.
-/

namespace Thesis

structure RankedRoot (A : Type*) where
  root : A
  parent : A → A
  rank : A → ℕ
  parent_lt : ∀ a, a ≠ root → rank (parent a) < rank a

namespace RankedRoot

variable {A : Type*} (D : RankedRoot A)

def graph : SimpleGraph A where
  Adj a b := (a ≠ D.root ∧ D.parent a = b) ∨ (b ≠ D.root ∧ D.parent b = a)
  symm.symm _ _ h := h.symm
  loopless.irrefl a := by
    rintro (⟨ha, he⟩ | ⟨ha, he⟩) <;> have h := D.parent_lt a ha <;> rw [he] at h <;> omega

theorem rank_root_le (a : A) : D.rank D.root ≤ D.rank a := by
  have h : ∀ k, ∀ a, D.rank a = k → D.rank D.root ≤ D.rank a := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha
      by_cases he : a = D.root
      · simp [he]
      · have hp := D.parent_lt a he
        exact (ih _ (by omega) (D.parent a) rfl).trans hp.le
  exact h _ a rfl

theorem rank_root_lt {a : A} (ha : a ≠ D.root) : D.rank D.root < D.rank a :=
  (D.rank_root_le (D.parent a)).trans_lt (D.parent_lt a ha)

theorem connected : D.graph.Connected := by
  have hr : ∀ k, ∀ a, D.rank a = k → D.graph.Reachable a D.root := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha
      by_cases he : a = D.root
      · subst a; exact SimpleGraph.Reachable.refl _
      · have hp := D.parent_lt a he
        exact (show D.graph.Adj a (D.parent a) from Or.inl ⟨he, rfl⟩).reachable.trans
          (ih _ (by omega) (D.parent a) rfl)
  letI : Nonempty A := ⟨D.root⟩
  exact ⟨fun a b => (hr _ a rfl).trans (hr _ b rfl).symm⟩

theorem isTree [Finite A] : D.graph.IsTree := by
  classical
  letI := Fintype.ofFinite A
  have he : D.graph.edgeFinset =
      (Finset.univ.erase D.root).image (fun a => s(a, D.parent a)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (⟨ha, hp⟩ | ⟨hb, hp⟩)
        · exact ⟨a, ha, by rw [hp]⟩
        · exact ⟨b, hb, by rw [hp]; exact Sym2.eq_swap⟩
      · rintro ⟨c, hc, hce⟩
        rcases Sym2.eq_iff.mp hce with ⟨hca, hpb⟩ | ⟨hcb, hpa⟩
        · exact Or.inl ⟨by simpa only [← hca] using hc,
            by simpa only [← hca] using hpb⟩
        · exact Or.inr ⟨by simpa only [← hcb] using hc,
            by simpa only [← hcb] using hpa⟩
  have hu : D.graph.edgeFinset.card ≤ Fintype.card A - 1 := by
    rw [he]
    exact Finset.card_image_le.trans (by simp)
  have hl := D.connected.card_vert_le_card_edgeSet_add_one
  have hcard : Nat.card D.graph.edgeSet = D.graph.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, D.graph.edgeFinset_card]
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨D.connected, ?_⟩
  rw [hcard, Nat.card_eq_fintype_card] at hl ⊢
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨D.root⟩
  omega

/-- A simple path toward a no-higher endpoint must use the starting parent. -/
theorem parent_mem_path {a b : A} (q : D.graph.Walk a b) (hq : q.IsPath)
    (hle : D.rank b ≤ D.rank a) (hne : a ≠ b) : D.parent a ∈ q.support := by
  revert hq hle hne
  induction q with
  | nil => simp
  | @cons a b c hab q ih =>
    intro hq hle hne
    have hpath := (SimpleGraph.Walk.cons_isPath_iff hab q).mp hq
    have hsupport : (SimpleGraph.Walk.cons hab q).support = a :: q.support := rfl
    change (a ≠ D.root ∧ D.parent a = b) ∨ (b ≠ D.root ∧ D.parent b = a) at hab
    rcases hab with ⟨ha, hp⟩ | ⟨hb, hp⟩
    · rw [hsupport, List.mem_cons]
      exact Or.inr (hp.symm ▸ q.start_mem_support)
    · have hd := D.parent_lt b hb
      rw [hp] at hd
      have hbc : b ≠ c := by intro he; subst c; omega
      have hm := ih hpath.1 (by omega) hbc
      rw [hp] at hm
      exact (hpath.2 hm).elim

/-- Parent closure, with any stopping vertex, gives connectedness of the subset. -/
theorem connected_of_parent_closed (S : Set A) (a : A) (ha : a ∈ S)
    (hmin : ∀ b ∈ S, D.rank a ≤ D.rank b)
    (hp : ∀ b ∈ S, b ≠ a → D.parent b ∈ S) : (D.graph.induce S).Connected := by
  have hr : ∀ k, ∀ b (hb : b ∈ S), D.rank b = k →
      (D.graph.induce S).Reachable ⟨b, hb⟩ ⟨a, ha⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro b hb hbk
      by_cases hba : b = a
      · subst b; exact SimpleGraph.Reachable.refl _
      · have hbr : b ≠ D.root := by
          intro he
          have hm := hmin b hb
          subst b
          exact hba (by
            by_contra hne
            have h := D.rank_root_lt (Ne.symm hne)
            omega)
        have hpb := hp b hb hba
        have hd := D.parent_lt b hbr
        exact (show (D.graph.induce S).Adj ⟨b, hb⟩ ⟨D.parent b, hpb⟩ from
          Or.inl ⟨hbr, rfl⟩).reachable.trans (ih _ (by omega) _ hpb rfl)
  letI : Nonempty S := ⟨⟨a, ha⟩⟩
  exact ⟨fun b c => (hr _ b.val b.property rfl).trans (hr _ c.val c.property rfl).symm⟩

theorem exists_gate [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected) :
    ∃ a ∈ S, (∀ b ∈ S, b ≠ a → D.rank a < D.rank b) ∧
      ∀ b ∈ S, b ≠ a → D.parent b ∈ S := by
  classical
  obtain ⟨b⟩ := hc.nonempty
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S D.rank (Set.toFinite S) ⟨b.val, b.property⟩
  have hbr (b : A) (hb : b ∈ S) (hne : b ≠ a) : b ≠ D.root := by
    intro he
    have har : a ≠ D.root := fun har => hne (he.trans har.symm)
    have hl := D.rank_root_lt har
    have hu := hmin b hb
    rw [he] at hu
    omega
  have hp (b : A) (hb : b ∈ S) (hne : b ≠ a) : D.parent b ∈ S := by
    obtain ⟨q, hq⟩ := (hc (⟨b, hb⟩ : S) ⟨a, ha⟩).exists_isPath
    let F := SimpleGraph.Embedding.induce (G := D.graph) S
    have hm := D.parent_mem_path (q.map F.toHom) (hq.map F.injective) (hmin b hb) hne
    rw [SimpleGraph.Walk.support_map] at hm
    obtain ⟨c, _, he⟩ := List.mem_map.mp hm
    exact he ▸ c.property
  refine ⟨a, ha, ?_, hp⟩
  intro b hb hne
  exact (hmin _ (hp b hb hne)).trans_lt (D.parent_lt b (hbr b hb hne))

noncomputable def gate [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected) : A :=
  Classical.choose (D.exists_gate S hc)

theorem gate_mem [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected) :
    D.gate S hc ∈ S := (Classical.choose_spec (D.exists_gate S hc)).1

theorem gate_rank_lt [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected)
    {b : A} (hb : b ∈ S) (hne : b ≠ D.gate S hc) : D.rank (D.gate S hc) < D.rank b :=
  (Classical.choose_spec (D.exists_gate S hc)).2.1 b hb hne

theorem gate_rank_le [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected)
    {b : A} (hb : b ∈ S) : D.rank (D.gate S hc) ≤ D.rank b := by
  by_cases h : b = D.gate S hc
  · simp [h]
  · exact (D.gate_rank_lt S hc hb h).le

theorem gate_parent_mem [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected)
    {b : A} (hb : b ∈ S) (hne : b ≠ D.gate S hc) : D.parent b ∈ S :=
  (Classical.choose_spec (D.exists_gate S hc)).2.2 b hb hne

theorem gate_eq_root [Finite A] (S : Set A) (hc : (D.graph.induce S).Connected)
    (hr : D.root ∈ S) : D.gate S hc = D.root := by
  by_contra hne
  have hl := D.rank_root_lt hne
  have hm := D.gate_rank_le S hc hr
  omega

theorem parent_mem_of_root_mem [Finite A] (S : Set A)
    (hc : (D.graph.induce S).Connected) (hr : D.root ∈ S)
    {a : A} (ha : a ∈ S) (hne : a ≠ D.root) : D.parent a ∈ S := by
  apply D.gate_parent_mem S hc ha
  simpa only [D.gate_eq_root S hc hr] using hne

/-- Intersecting rooted subtrees contain the deeper of their two gates. -/
theorem gate_mem_of_inter [Finite A] (S R : Set A)
    (hS : (D.graph.induce S).Connected) (hR : (D.graph.induce R).Connected)
    {z : A} (hzS : z ∈ S) (hzR : z ∈ R)
    (hle : D.rank (D.gate R hR) ≤ D.rank (D.gate S hS)) : D.gate S hS ∈ R := by
  have h : ∀ k, ∀ z, D.rank z = k → z ∈ S → z ∈ R → D.gate S hS ∈ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hzk hzS hzR
      by_cases he : z = D.gate S hS
      · exact he ▸ hzR
      · have hslt := D.gate_rank_lt S hS hzS he
        have hzr : z ≠ D.root := by
          intro her
          have hl := D.rank_root_le (D.gate S hS)
          rw [her] at hslt
          omega
        have hzgateR : z ≠ D.gate R hR := by intro her; rw [her] at hslt; omega
        have hp := D.parent_lt z hzr
        exact ih _ (by omega) (D.parent z) rfl
          (D.gate_parent_mem S hS hzS he) (D.gate_parent_mem R hR hzR hzgateR)
  exact h _ z rfl hzS hzR

end RankedRoot

theorem tree_exists_parent {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (r a : A) (hne : a ≠ r) : ∃ b, T.Adj a b ∧ T.dist r b + 1 = T.dist r a := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a r
  have hn := q.not_nil_of_ne hne
  have hadj := q.adj_snd hn
  have hd := T.dist_le q.tail
  have hl := q.length_tail_add_one hn
  have ht := hT.connected.dist_triangle (u := a) (v := q.snd) (w := r)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
  refine ⟨q.snd, hadj, ?_⟩
  rw [SimpleGraph.dist_comm (u := r) (v := q.snd),
    SimpleGraph.dist_comm (u := r) (v := a)]
  omega

noncomputable def treeParent {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (r a : A) : A := by
  classical
  exact if h : a = r then r else Classical.choose (tree_exists_parent hT r a h)

theorem treeParent_spec {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (r a : A) (hne : a ≠ r) :
    T.Adj a (treeParent hT r a) ∧ T.dist r (treeParent hT r a) + 1 = T.dist r a := by
  classical
  simpa only [treeParent, dif_neg hne] using Classical.choose_spec (tree_exists_parent hT r a hne)

noncomputable def treeRootData {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (r : A) : RankedRoot A where
  root := r
  parent := treeParent hT r
  rank := T.dist r
  parent_lt a ha := by have h := (treeParent_spec hT r a ha).2; omega

theorem treeRootData_graph {A : Type*} {T : SimpleGraph A} (hT : T.IsTree) (r : A) :
    (treeRootData hT r).graph = T := by
  have hle : (treeRootData hT r).graph ≤ T := by
    intro a b hab
    rcases hab with ⟨ha, hp⟩ | ⟨hb, hp⟩
    · change treeParent hT r a = b at hp
      exact hp ▸ (treeParent_spec hT r a ha).1
    · change treeParent hT r b = a at hp
      exact (hp ▸ (treeParent_spec hT r b hb).1).symm
  exact (SimpleGraph.isTree_iff_minimal_connected.mp hT).eq_of_le
    (treeRootData hT r).connected hle

end Thesis
