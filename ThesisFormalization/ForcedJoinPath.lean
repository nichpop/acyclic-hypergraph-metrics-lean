import Mathlib
import ThesisFormalization.EuclideanDistortion
import ThesisFormalization.TreeStretch

/-!
# Proposition 4.1: a forced join path with an equilateral native metric

The ground vertices are the s common vertices and n-1 connectors. No extra
private vertices are introduced in this construction.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

/-- A simple tree path between endpoints of an edge remains in that pair. -/
theorem tree_path_mem_adj_pair {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {a b e f : A} (hab : T.Adj a b) (he : e = a ∨ e = b) (hf : f = a ∨ f = b)
    (p : T.Walk e f) (hp : p.IsPath) {w : A} (hw : w ∈ p.support) : w = a ∨ w = b := by
  have he' : e ∈ ({a, b} : Set A) := by simpa using he
  have hf' : f ∈ ({a, b} : Set A) := by simpa using hf
  have hr := (SimpleGraph.induce_pair_connected_of_adj hab).preconnected
    (⟨e, he'⟩ : ({a, b} : Set A)) ⟨f, hf'⟩
  have hm := (tree_induce_reachable_iff hT {a, b} he' hf').mp hr p hp w hw
  simpa using hm

/-- Reachability in a membership set with only two possible vertices forces adjacency. -/
theorem adj_of_reachable_membership_pair {A : Type*} {K : SimpleGraph A} (P : Set A)
    {a b : A} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b)
    (hpair : ∀ w ∈ P, w = a ∨ w = b)
    (hr : (K.induce P).Reachable ⟨a, ha⟩ ⟨b, hb⟩) : K.Adj a b := by
  obtain ⟨p⟩ := hr
  have hne' : (⟨a, ha⟩ : P) ≠ ⟨b, hb⟩ := fun h => hne (congrArg Subtype.val h)
  have hadj : K.Adj a p.snd.val := p.adj_snd (p.not_nil_of_ne hne')
  rcases hpair p.snd.val p.snd.property with h | h
  · exact False.elim ((K.ne_of_adj hadj) h.symm)
  · exact h ▸ hadj

/-- The paper's edge: all common vertices and its adjacent connector indices. -/
noncomputable def forcedEdge (n s : ℕ) (u : Fin n) : Finset (Fin s ⊕ Fin (n - 1)) :=
  (Finset.univ : Finset (Fin s)).disjSum
    (Finset.univ.filter fun i : Fin (n - 1) => u.val = i.val ∨ u.val = i.val + 1)

@[simp] theorem forcedEdge_mem_core (n s : ℕ) (u : Fin n) (i : Fin s) :
    Sum.inl i ∈ forcedEdge n s u := by simp [forcedEdge]

@[simp] theorem forcedEdge_mem_connector (n s : ℕ) (u : Fin n) (i : Fin (n - 1)) :
    Sum.inr i ∈ forcedEdge n s u ↔ u.val = i.val ∨ u.val = i.val + 1 := by
  simp [forcedEdge]

/-- For n at least three, connector incidences distinguish every pair of edges. -/
theorem forcedEdge_injective (n s : ℕ) (hn : 3 ≤ n) :
    Function.Injective (forcedEdge n s) := by
  intro e f hef
  have hm (i : Fin (n - 1)) :
      (e.val = i.val ∨ e.val = i.val + 1) ↔ (f.val = i.val ∨ f.val = i.val + 1) := by
    have h : Sum.inr i ∈ forcedEdge n s e ↔ Sum.inr i ∈ forcedEdge n s f := by rw [hef]
    simpa only [forcedEdge_mem_connector] using h
  have not_lt (e f : Fin n)
      (hm : ∀ i : Fin (n - 1),
        (e.val = i.val ∨ e.val = i.val + 1) ↔ (f.val = i.val ∨ f.val = i.val + 1)) :
      ¬ e.val < f.val := by
    intro hlt
    let i : Fin (n - 1) := ⟨e.val, by omega⟩
    have hi := (hm i).mp (Or.inl rfl)
    have hf : f.val = e.val + 1 := by dsimp [i] at hi; omega
    by_cases he0 : e.val = 0
    · let j : Fin (n - 1) := ⟨1, by omega⟩
      have hj := (hm j).mpr (Or.inl (by simpa [j, he0] using hf))
      dsimp [j] at hj
      omega
    · let j : Fin (n - 1) := ⟨e.val - 1, by omega⟩
      have hj := (hm j).mp (Or.inr (by dsimp [j]; omega))
      dsimp [j] at hj
      omega
  have h₁ := not_lt e f hm
  have h₂ := not_lt f e (fun i => (hm i).symm)
  apply Fin.ext
  omega

/-- Exactly the n hyperedges in the displayed construction. -/
noncomputable def forcedHypergraph (n s : ℕ) : FiniteHypergraph (Fin s ⊕ Fin (n - 1)) :=
  ⟨Finset.univ.image (forcedEdge n s)⟩

noncomputable def forcedEquiv (n s : ℕ) (hn : 3 ≤ n) :
    Fin n ≃ (forcedHypergraph n s).edges := by
  refine Equiv.ofBijective (fun u => ⟨forcedEdge n s u, by simp [forcedHypergraph]⟩) ?_
  constructor
  · intro e f h
    exact forcedEdge_injective n s hn (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp he
    exact ⟨u, Subtype.ext hu⟩

theorem forcedEquiv_symm_edge (n s : ℕ) (hn : 3 ≤ n) (e : (forcedHypergraph n s).edges) :
    forcedEdge n s ((forcedEquiv n s hn).symm e) = e.val :=
  congrArg Subtype.val ((forcedEquiv n s hn).apply_symm_apply e)

noncomputable def forcedJoinGraph (n s : ℕ) (hn : 3 ≤ n) :
    SimpleGraph (forcedHypergraph n s).edges :=
  (SimpleGraph.pathGraph n).comap (forcedEquiv n s hn).symm

noncomputable def forcedJoinIso (n s : ℕ) (hn : 3 ≤ n) :
    SimpleGraph.pathGraph n ≃g forcedJoinGraph n s hn :=
  (SimpleGraph.Iso.comap (forcedEquiv n s hn).symm (SimpleGraph.pathGraph n)).symm

def connectorLeft (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩
def connectorRight (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩

/-- A connector occurs in exactly its two consecutive hyperedges. -/
theorem forced_connector_members (n s : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1))
    (e : (forcedHypergraph n s).edges) :
    Sum.inr i ∈ e.val ↔ e = forcedEquiv n s hn (connectorLeft n i) ∨
      e = forcedEquiv n s hn (connectorRight n i) := by
  constructor
  · intro h
    have hm := (forcedEdge_mem_connector n s ((forcedEquiv n s hn).symm e) i).mp
      ((forcedEquiv_symm_edge n s hn e).symm ▸ h)
    rcases hm with h | h
    · left
      apply (forcedEquiv n s hn).symm.injective
      simpa only [Equiv.symm_apply_apply] using
        (show (forcedEquiv n s hn).symm e = connectorLeft n i from Fin.ext h)
    · right
      apply (forcedEquiv n s hn).symm.injective
      simpa only [Equiv.symm_apply_apply] using
        (show (forcedEquiv n s hn).symm e = connectorRight n i from Fin.ext h)
  · rintro (rfl | rfl)
    · change Sum.inr i ∈ forcedEdge n s (connectorLeft n i)
      simp [connectorLeft]
    · change Sum.inr i ∈ forcedEdge n s (connectorRight n i)
      simp [connectorRight]

/-- The displayed path satisfies running intersection. -/
theorem forcedJoin_isJoinTree (n s : ℕ) (hn : 3 ≤ n) :
    IsJoinTree (forcedHypergraph n s) (forcedJoinGraph n s hn) := by
  have ht : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
  let φ := (forcedJoinIso n s hn).symm
  apply (isJoinTree_iff_paths _ _).mpr
  refine ⟨φ.isTree_iff.mpr ht, ?_⟩
  intro x a b ha hb p hp w hw
  cases x with
  | inl i =>
      rw [← forcedEquiv_symm_edge n s hn w]
      simp
  | inr i =>
      have ha' := (forcedEdge_mem_connector n s ((forcedEquiv n s hn).symm a) i).mp
        ((forcedEquiv_symm_edge n s hn a).symm ▸ ha)
      have hb' := (forcedEdge_mem_connector n s ((forcedEquiv n s hn).symm b) i).mp
        ((forcedEquiv_symm_edge n s hn b).symm ▸ hb)
      have he : φ a = connectorLeft n i ∨ φ a = connectorRight n i :=
        ha'.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      have hf : φ b = connectorLeft n i ∨ φ b = connectorRight n i :=
        hb'.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
      have hadj : (SimpleGraph.pathGraph n).Adj (connectorLeft n i) (connectorRight n i) := by
        rw [SimpleGraph.pathGraph_adj]; exact Or.inl rfl
      have hw' : φ w ∈ (p.map φ.toHom).support := by
        rw [SimpleGraph.Walk.support_map]
        exact List.mem_map.mpr ⟨w, hw, rfl⟩
      have hm := tree_path_mem_adj_pair ht hadj he hf (p.map φ.toHom)
        (hp.map φ.injective) hw'
      rw [← forcedEquiv_symm_edge n s hn w]
      apply (forcedEdge_mem_connector n s _ i).mpr
      exact hm.elim (fun h => Or.inl (congrArg Fin.val h))
        (fun h => Or.inr (congrArg Fin.val h))

/-- Every valid join tree must contain every consecutive path edge. -/
theorem forced_join_adj_of_succ (n s : ℕ) (hn : 3 ≤ n)
    {K : SimpleGraph (forcedHypergraph n s).edges} (hK : IsJoinTree (forcedHypergraph n s) K)
    (a b : (forcedHypergraph n s).edges)
    (hsucc : ((forcedEquiv n s hn).symm a).val + 1 = ((forcedEquiv n s hn).symm b).val) :
    K.Adj a b := by
  let i : Fin (n - 1) := ⟨((forcedEquiv n s hn).symm a).val, by
    have := ((forcedEquiv n s hn).symm b).isLt; omega⟩
  have ha : a = forcedEquiv n s hn (connectorLeft n i) := by
    apply (forcedEquiv n s hn).symm.injective
    apply Fin.ext
    simp only [Equiv.symm_apply_apply]; rfl
  have hb : b = forcedEquiv n s hn (connectorRight n i) := by
    apply (forcedEquiv n s hn).symm.injective
    apply Fin.ext
    simpa only [Equiv.symm_apply_apply, connectorRight, i] using hsucc.symm
  have ham := (forced_connector_members n s hn i a).mpr (Or.inl ha)
  have hbm := (forced_connector_members n s hn i b).mpr (Or.inr hb)
  have hne : a ≠ b := by
    intro h
    have he := congrArg (fun e => ((forcedEquiv n s hn).symm e).val) h
    omega
  apply adj_of_reachable_membership_pair (edgesContaining (forcedHypergraph n s) (Sum.inr i))
    ham hbm hne ?_ (hK.2 (Sum.inr i) a b ham hbm)
  intro w hw
  exact ((forced_connector_members n s hn i w).mp hw).elim
    (fun h => Or.inl (h.trans ha.symm)) (fun h => Or.inr (h.trans hb.symm))

/-- Proposition 4.1(ii): the displayed join path is unique. -/
theorem forcedJoin_unique (n s : ℕ) (hn : 3 ≤ n)
    (K : SimpleGraph (forcedHypergraph n s).edges) (hK : IsJoinTree (forcedHypergraph n s) K) :
    K = forcedJoinGraph n s hn := by
  have hle : forcedJoinGraph n s hn ≤ K := by
    intro a b h
    change (SimpleGraph.pathGraph n).Adj ((forcedEquiv n s hn).symm a)
      ((forcedEquiv n s hn).symm b) at h
    rcases SimpleGraph.pathGraph_adj.mp h with h | h
    · exact forced_join_adj_of_succ n s hn hK a b h
    · exact (forced_join_adj_of_succ n s hn hK b a h).symm
  exact ((SimpleGraph.isTree_iff_minimal_connected.mp hK.1).eq_of_le
    (forcedJoin_isJoinTree n s hn).1.connected hle).symm

/-- The s common ground vertices. -/
noncomputable def forcedCore (n s : ℕ) : Finset (Fin s ⊕ Fin (n - 1)) := Finset.univ.image Sum.inl

theorem forcedCore_card (n s : ℕ) : (forcedCore n s).card = s := by
  unfold forcedCore
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)]
  simp

theorem forcedCore_subset_edge (n s : ℕ) (u : Fin n) : forcedCore n s ⊆ forcedEdge n s u := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  simp

/-- Proposition 4.1(i): the native graph is complete, with n distinct vertices. -/
noncomputable def forcedLineGraphIso (n s : ℕ) (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)) ≃g sLineGraph (forcedHypergraph n s) s where
  toEquiv := forcedEquiv n s hn
  map_rel_iff' := by
    intro e f
    change (forcedEdge n s e ≠ forcedEdge n s f ∧
      s ≤ (forcedEdge n s e ∩ forcedEdge n s f).card) ↔ e ≠ f
    constructor
    · intro h hef; exact h.1 (congrArg (forcedEdge n s) hef)
    · intro hef
      refine ⟨(forcedEdge_injective n s hn).ne hef, ?_⟩
      have h := Finset.card_le_card (Finset.subset_inter
        (forcedCore_subset_edge n s e) (forcedCore_subset_edge n s f))
      simpa only [forcedCore_card] using h

theorem forced_native_eq_top (n s : ℕ) (hn : 3 ≤ n) :
    sLineGraph (forcedHypergraph n s) s = ⊤ := by
  ext a b
  change (sLineGraph (forcedHypergraph n s) s).Adj a b ↔ a ≠ b
  constructor
  · exact (sLineGraph (forcedHypergraph n s) s).ne_of_adj
  · intro h
    exact ((forcedLineGraphIso n s hn).symm.map_adj_iff).mp
      ((forcedLineGraphIso n s hn).symm.injective.ne h)

theorem forced_native_connected (n s : ℕ) (hn : 3 ≤ n) :
    (sLineGraph (forcedHypergraph n s) s).Connected := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (forcedLineGraphIso n s hn).connected_iff.mp SimpleGraph.connected_top

/-- Coordinate change along a path walk is bounded by its length. -/
theorem pathGraph_walk_coordinates {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) :
    u.val ≤ v.val + p.length ∧ v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
      have hv := SimpleGraph.pathGraph_adj.mp h
      simp only [SimpleGraph.Walk.length_cons]
      rcases hv with hv | hv <;> omega

theorem pathGraph_dist_le (n : ℕ) (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v ≤ n - 1 := by
  have ht := SimpleGraph.isTree_pathGraph.mpr (show n ≠ 0 by omega)
  obtain ⟨p, hp, hlen⟩ := ht.connected.exists_path_of_dist u v
  have hl : p.length < n := by simpa using hp.length_lt
  omega

theorem pathGraph_end_dist (n : ℕ) (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).dist ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = n - 1 := by
  apply Nat.le_antisymm (pathGraph_dist_le n hn _ _)
  have ht := SimpleGraph.isTree_pathGraph.mpr (show n ≠ 0 by omega)
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist
    (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩
  have hc := (pathGraph_walk_coordinates p).2
  change n - 1 ≤ 0 + p.length at hc
  omega

theorem forcedJoin_dist_le (n s : ℕ) (hn : 3 ≤ n)
    (a b : (forcedHypergraph n s).edges) : (forcedJoinGraph n s hn).dist a b ≤ n - 1 := by
  have h := graphIso_dist_eq (forcedJoinIso n s hn).symm
    (forcedJoin_isJoinTree n s hn).1.connected a b
  rw [← h]
  exact pathGraph_dist_le n hn _ _

theorem forcedJoin_end_dist (n s : ℕ) (hn : 3 ≤ n) :
    (forcedJoinGraph n s hn).dist (forcedEquiv n s hn ⟨0, by omega⟩)
      (forcedEquiv n s hn ⟨n - 1, by omega⟩) = n - 1 := by
  have ht := SimpleGraph.isTree_pathGraph.mpr (show n ≠ 0 by omega)
  have h := graphIso_dist_eq (forcedJoinIso n s hn) ht.connected
    (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩
  exact h.trans (pathGraph_end_dist n hn)

/-- The common core's trace consists of every hyperedge. -/
theorem forcedCore_trace (n s : ℕ) (hn : 3 ≤ n) :
    trace (forcedHypergraph n s) (forcedCore n s) = Finset.univ := by
  ext e
  simp only [Finset.mem_univ, iff_true]
  apply (mem_trace _ _ _).mpr
  rw [← forcedEquiv_symm_edge n s hn e]
  exact forcedCore_subset_edge n s _

/-- Proposition 4.1(iii): the exact stretch parameter is n-1. -/
theorem forced_traceDiameterMax (n s : ℕ) (hn : 3 ≤ n)
    (C : (sLineGraph (forcedHypergraph n s) s).ConnectedComponent) :
    traceDiameterMax (forcedJoinGraph n s hn) s C = n - 1 := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro S _
    exact traceDiameter_le _ S (n - 1) (fun a _ b _ => forcedJoin_dist_le n s hn a b)
  · have hcard : (trace (forcedHypergraph n s) (forcedCore n s)).card = n := by
      rw [forcedCore_trace n s hn, Finset.card_univ]
      simpa using (Fintype.card_congr (forcedEquiv n s hn)).symm
    have hS : forcedCore n s ∈ admissibleTraces (forcedHypergraph n s) s C :=
      (mem_admissibleTraces_iff _ _ _ _).mpr ⟨forcedCore_card n s, by omega,
        fun e _ => connected_mem_component (forced_native_connected n s hn) C e⟩
    have he : forcedEquiv n s hn ⟨0, by omega⟩ ∈ trace (forcedHypergraph n s) (forcedCore n s) := by
      rw [forcedCore_trace n s hn]; simp
    have hf : forcedEquiv n s hn ⟨n - 1, by omega⟩ ∈ trace (forcedHypergraph n s) (forcedCore n s) := by
      rw [forcedCore_trace n s hn]; simp
    have hpair := dist_le_traceDiameter (forcedJoinGraph n s hn) (forcedCore n s) he hf
    rw [forcedJoin_end_dist n s hn] at hpair
    exact hpair.trans (Finset.le_sup hS)

/-- Proposition 4.1(iv): the complete native metric has distortion one. -/
theorem forced_native_distortion (n s : ℕ) (hn : 3 ≤ n)
    (C : (sLineGraph (forcedHypergraph n s) s).ConnectedComponent) :
    euclideanDistortion (NativeMetric (forcedHypergraph n s) s C) = 1 := by
  apply euclideanDistortion_equilateral
  intro x y hxy
  have hv : x.vertex ≠ y.vertex := fun h => hxy (GraphMetric.ext h)
  have hadj : C.toSimpleGraph.Adj x.vertex y.vertex := by
    change (sLineGraph (forcedHypergraph n s) s).Adj x.vertex.val y.vertex.val
    exact (congrArg (fun G : SimpleGraph (forcedHypergraph n s).edges =>
      G.Adj x.vertex.val y.vertex.val) (forced_native_eq_top n s hn)).mpr
        (Subtype.val_injective.ne hv)
  change (C.toSimpleGraph.dist x.vertex y.vertex : ℝ) = 1
  exact_mod_cast SimpleGraph.dist_eq_one_iff_adj.mpr hadj

/-- All four clauses of Proposition 4.1, with explicit edge labels and join path. -/
theorem exists_forcedJoinPath (n s : ℕ) (hn : 3 ≤ n) (_hs : 0 < s) :
    ∃ (H : FiniteHypergraph (Fin s ⊕ Fin (n - 1))) (E : Fin n ≃ H.edges)
      (J : SimpleGraph H.edges), IsJoinTree H J ∧
      (∀ K, IsJoinTree H K → K = J) ∧ sLineGraph H s = ⊤ ∧
      (∀ u v, (SimpleGraph.pathGraph n).Adj u v ↔ J.Adj (E u) (E v)) ∧
      ∀ C : (sLineGraph H s).ConnectedComponent,
        traceDiameterMax J s C = n - 1 ∧ euclideanDistortion (NativeMetric H s C) = 1 := by
  refine ⟨forcedHypergraph n s, forcedEquiv n s hn, forcedJoinGraph n s hn,
    forcedJoin_isJoinTree n s hn, forcedJoin_unique n s hn, forced_native_eq_top n s hn, ?_, ?_⟩
  · intro u v
    exact (forcedJoinIso n s hn).map_adj_iff.symm
  · intro C
    exact ⟨forced_traceDiameterMax n s hn C, forced_native_distortion n s hn C⟩

end Thesis
