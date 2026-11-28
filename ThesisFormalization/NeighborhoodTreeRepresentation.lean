import ThesisFormalization.NeighborhoodTreeExtension

/-! Realize a neighborhood-compatible tree using maximal-clique labels. -/

namespace Thesis

universe u

theorem maximalClique_path_convex {A : Type*} {G T : SimpleGraph A}
    (ht : T.IsTree) (hc : ∀ a, (T.induce {b | ClosedAdjacent G a b}).Connected)
    {S : Set A} (hs : Maximal G.IsClique S) {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (p : T.Walk a b) (hp : p.IsPath) {w : A} (hw : w ∈ p.support) : w ∈ S := by
  have hz (z : A) (hz : z ∈ S) : ClosedAdjacent G z w := by
    have hza : ClosedAdjacent G z a := by
      by_cases he : z = a
      · exact Or.inl he
      · exact Or.inr (hs.1 hz ha he)
    have hzb : ClosedAdjacent G z b := by
      by_cases he : z = b
      · exact Or.inl he
      · exact Or.inr (hs.1 hz hb he)
    exact (tree_induce_reachable_iff ht _ hza hzb).mp
      (hc z ⟨a, hza⟩ ⟨b, hzb⟩) p hp w hw
  have hins : G.IsClique (insert w S) := hs.1.insert (by
    intro z hzs hwz
    exact (hz z hzs).symm.resolve_left hwz)
  exact hs.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)

noncomputable def cliqueEdge {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) (a : A) : Finset (A ⊕ Finset A) := by
  classical
  exact Finset.univ.filter (fun x => match x with
    | Sum.inl b => a = b
    | Sum.inr S => Maximal G.IsClique (S : Set A) ∧ a ∈ S)

@[simp] theorem cliqueEdge_private {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) (a b : A) : Sum.inl b ∈ cliqueEdge G a ↔ a = b := by
  classical
  simp [cliqueEdge]

@[simp] theorem cliqueEdge_shared {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) (a : A) (S : Finset A) : Sum.inr S ∈ cliqueEdge G a ↔
      Maximal G.IsClique (S : Set A) ∧ a ∈ S := by
  classical
  simp [cliqueEdge]

theorem cliqueEdge_injective {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) : Function.Injective (cliqueEdge G) := by
  intro a b he
  have hm : Sum.inl a ∈ cliqueEdge G b := he ▸ (cliqueEdge_private G a a).mpr rfl
  exact ((cliqueEdge_private G b a).mp hm).symm

theorem cliqueEdge_overlap {A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) {a b : A} (hne : a ≠ b) :
    (cliqueEdge G a ∩ cliqueEdge G b).Nonempty ↔ G.Adj a b := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
    cases x with
    | inl c => exact (hne (((cliqueEdge_private G a c).mp ha).trans
        ((cliqueEdge_private G b c).mp hb).symm)).elim
    | inr S =>
      obtain ⟨hs, has⟩ := (cliqueEdge_shared G a S).mp ha
      exact hs.1 has ((cliqueEdge_shared G b S).mp hb).2 hne
  · intro hab
    have hp : G.IsClique ({a, b} : Set A) := SimpleGraph.isClique_pair.mpr (fun _ => hab)
    obtain ⟨S, hsub, hs⟩ := Finite.exists_le_maximal hp
    refine ⟨Sum.inr S.toFinset, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · apply (cliqueEdge_shared G a _).mpr
      simpa only [Set.coe_toFinset, Set.mem_toFinset] using
        (show Maximal G.IsClique S ∧ a ∈ S from ⟨hs, hsub (by simp)⟩)
    · apply (cliqueEdge_shared G b _).mpr
      simpa only [Set.coe_toFinset, Set.mem_toFinset] using
        (show Maximal G.IsClique S ∧ b ∈ S from ⟨hs, hsub (by simp)⟩)

theorem HasNeighborhoodTree.lineRealizable {A : Type u} [Fintype A]
    {G : SimpleGraph A} (h : HasNeighborhoodTree G) : IsLineRealizable.{u, u} G 1 := by
  classical
  obtain ⟨T, ht, hc⟩ := h
  let E := cliqueEdge G
  let K : FiniteHypergraph (A ⊕ Finset A) := ⟨Finset.univ.image E⟩
  let q : A ≃ K.edges := Equiv.ofBijective
    (fun a => ⟨E a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩) (by
      constructor
      · intro a b he; exact cliqueEdge_injective G (congrArg Subtype.val he)
      · rintro ⟨e, he⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
        exact ⟨a, Subtype.ext ha⟩)
  have hq (a : K.edges) : E (q.symm a) = a.val := congrArg Subtype.val (q.apply_symm_apply a)
  have hpath : ∀ x a b, x ∈ E a → x ∈ E b → ∀ (p : T.Walk a b),
      p.IsPath → ∀ w ∈ p.support, x ∈ E w := by
    intro x a b ha hb p hp w hw
    cases x with
    | inl c =>
      have ha' := (cliqueEdge_private G a c).mp ha
      have hb' := (cliqueEdge_private G b c).mp hb
      subst a; subst b
      have heq : p = SimpleGraph.Walk.nil := (ht.existsUnique_path c c).unique hp
        SimpleGraph.Walk.IsPath.nil
      have hw' : w = c := by simpa only [heq, SimpleGraph.Walk.support_nil, List.mem_singleton] using hw
      exact (cliqueEdge_private G w c).mpr hw'
    | inr S =>
      obtain ⟨hs, ha'⟩ := (cliqueEdge_shared G a S).mp ha
      have hb' := ((cliqueEdge_shared G b S).mp hb).2
      exact (cliqueEdge_shared G w S).mpr ⟨hs,
        maximalClique_path_convex ht hc hs ha' hb' p hp hw⟩
  let ψ := SimpleGraph.Iso.comap q.symm T
  have hj : IsJoinTree K (T.comap q.symm) := by
    apply (isJoinTree_iff_paths _ _).mpr
    refine ⟨ψ.isTree_iff.mpr ht, ?_⟩
    intro x a b ha hb p hp w hw
    have hw' : ψ w ∈ (p.map ψ.toHom).support := by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    exact (hq w) ▸ hpath x (ψ a) (ψ b) ((hq a).symm ▸ ha) ((hq b).symm ▸ hb)
      (p.map ψ.toHom) (hp.map ψ.injective) (ψ w) hw'
  let φ : G ≃g sLineGraph K 1 := {
    toEquiv := q
    map_rel_iff' := by
      intro a b
      change (E a ≠ E b ∧ 1 ≤ (E a ∩ E b).card) ↔ G.Adj a b
      constructor
      · intro hh
        have hab : a ≠ b := fun he => hh.1 (congrArg E he)
        exact (cliqueEdge_overlap G hab).mp (Finset.card_pos.mp hh.2)
      · intro hab
        exact ⟨(cliqueEdge_injective G).ne hab.ne,
          Finset.card_pos.mpr ((cliqueEdge_overlap G hab.ne).mpr hab)⟩ }
  exact ⟨A ⊕ Finset A, inferInstance, inferInstance, K, hj.alphaAcyclic, ⟨φ⟩⟩

end Thesis
