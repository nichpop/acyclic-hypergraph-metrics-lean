import Mathlib
import ThesisFormalization.JoinTrees

/-!
# Threshold transformations for Theorem 5.1

The two constructions and their acyclicity proofs are unconditional. The
dually chordal characterization below explicitly takes its classical
ordinary-line characterization as a hypothesis; it introduces no axiom.
-/

namespace Thesis

universe u v
attribute [local instance] Classical.propDecidable

/-- A finite hyperedge image family, retaining the original edge indices. -/
noncomputable def edgeImage {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : FiniteHypergraph V) (E : H.edges → Finset W) : FiniteHypergraph W :=
  ⟨Finset.univ.image E⟩

theorem edgeImage_edges_empty {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : FiniteHypergraph V) (E : H.edges → Finset W) (he : H.edges = ∅) :
    (edgeImage H E).edges = ∅ := by
  classical
  letI : IsEmpty H.edges := ⟨fun e => by simpa only [he, Finset.notMem_empty] using e.property⟩
  simp [edgeImage]

/-- An injective edge family identifies its old and new hyperedges. -/
noncomputable def edgeImageEquiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : FiniteHypergraph V) (E : H.edges → Finset W) (hinj : Function.Injective E) :
    H.edges ≃ (edgeImage H E).edges := by
  classical
  refine Equiv.ofBijective (fun e => ⟨E e, by simp [edgeImage]⟩) ?_
  constructor
  · intro e f h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
    exact ⟨a, Subtype.ext ha⟩

/-- Transfer adjacency when an injective image family has the right overlaps. -/
noncomputable def edgeImageLineIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : FiniteHypergraph V) (E : H.edges → Finset W) (hinj : Function.Injective E)
    (s t : ℕ) (hover : ∀ e f, e ≠ f →
      (s ≤ (e.val ∩ f.val).card ↔ t ≤ (E e ∩ E f).card)) :
    sLineGraph H s ≃g sLineGraph (edgeImage H E) t where
  toEquiv := edgeImageEquiv H E hinj
  map_rel_iff' := by
    intro e f
    change (E e ≠ E f ∧ t ≤ (E e ∩ E f).card) ↔
      (e.val ≠ f.val ∧ s ≤ (e.val ∩ f.val).card)
    by_cases hef : e = f
    · subst f; simp
    · constructor
      · intro h
        exact ⟨Subtype.val_injective.ne hef, (hover e f hef).mpr h.2⟩
      · intro h
        exact ⟨hinj.ne hef, (hover e f hef).mp h.2⟩

/-- Transfer a join tree to any injective family with path-convex memberships. -/
theorem edgeImage_isJoinTree {V W : Type*} [DecidableEq V] [DecidableEq W]
    {H : FiniteHypergraph V} {J : SimpleGraph H.edges} (hJ : IsJoinTree H J)
    (E : H.edges → Finset W) (hinj : Function.Injective E)
    (hpath : ∀ x e f, x ∈ E e → x ∈ E f → ∀ (p : J.Walk e f),
      p.IsPath → ∀ w ∈ p.support, x ∈ E w) :
    IsJoinTree (edgeImage H E) (J.comap (edgeImageEquiv H E hinj).symm) := by
  let q := edgeImageEquiv H E hinj
  let φ := SimpleGraph.Iso.comap q.symm J
  have hv (a : (edgeImage H E).edges) : E (q.symm a) = a.val :=
    congrArg Subtype.val (q.apply_symm_apply a)
  apply (isJoinTree_iff_paths _ _).mpr
  refine ⟨φ.isTree_iff.mpr hJ.1, ?_⟩
  intro x a b ha hb p hp w hw
  have ha' : x ∈ E (q.symm a) := (hv a).symm ▸ ha
  have hb' : x ∈ E (q.symm b) := (hv b).symm ▸ hb
  have hw' : φ w ∈ (p.map φ.toHom).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  exact (hv w) ▸ hpath x (φ a) (φ b) ha' hb' (p.map φ.toHom)
    (hp.map φ.injective) (φ w) hw'

variable {V : Type u} [DecidableEq V]

/-- The s-subsets of an edge together with its private index vertex. -/
def subsetEdge (H : FiniteHypergraph V) (s : ℕ) (e : H.edges) :
    Finset (Finset V ⊕ H.edges) := (e.val.powersetCard s).disjSum {e}

@[simp] theorem subsetEdge_private (H : FiniteHypergraph V) (s : ℕ)
    (e a : H.edges) : Sum.inr a ∈ subsetEdge H s e ↔ a = e := by simp [subsetEdge]

@[simp] theorem subsetEdge_subset (H : FiniteHypergraph V) (s : ℕ)
    (e : H.edges) (S : Finset V) :
    Sum.inl S ∈ subsetEdge H s e ↔ S ⊆ e.val ∧ S.card = s := by
  simp [subsetEdge, Finset.mem_powersetCard]

/-- Private vertices distinguish even edges with fewer than s vertices. -/
theorem subsetEdge_injective (H : FiniteHypergraph V) (s : ℕ) :
    Function.Injective (subsetEdge H s) := by
  intro e f hef
  have he : Sum.inr e ∈ subsetEdge H s f := by rw [← hef]; simp
  exact (subsetEdge_private H s f e).mp he

/-- The forward transformation's fundamental overlap equivalence. -/
theorem subsetEdge_overlap (H : FiniteHypergraph V) (s : ℕ)
    (e f : H.edges) (hne : e ≠ f) :
    (subsetEdge H s e ∩ subsetEdge H s f).Nonempty ↔ s ≤ (e.val ∩ f.val).card := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨he, hf⟩ := Finset.mem_inter.mp hx
    cases x with
    | inl S =>
        obtain ⟨heS, hc⟩ := (subsetEdge_subset H s e S).mp he
        obtain ⟨hfS, _⟩ := (subsetEdge_subset H s f S).mp hf
        rw [← hc]
        exact Finset.card_le_card (Finset.subset_inter heS hfS)
    | inr a =>
        exact False.elim (hne (((subsetEdge_private H s e a).mp he).symm.trans
          ((subsetEdge_private H s f a).mp hf)))
  · intro h
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨Sum.inl S, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (subsetEdge_subset H s e S).mpr
        ⟨fun x hx => (Finset.mem_inter.mp (hS hx)).1, hc⟩
    · exact (subsetEdge_subset H s f S).mpr
        ⟨fun x hx => (Finset.mem_inter.mp (hS hx)).2, hc⟩

/-- Replace threshold s by ordinary intersection without losing edge indices. -/
noncomputable def subsetLift (H : FiniteHypergraph V) (s : ℕ) :
    FiniteHypergraph (Finset V ⊕ H.edges) := edgeImage H (subsetEdge H s)

/-- L_s(H) is the ordinary line graph of the subset lift. -/
noncomputable def subsetLift_lineIso (H : FiniteHypergraph V) (s : ℕ) :
    sLineGraph H s ≃g sLineGraph (subsetLift H s) 1 :=
  edgeImageLineIso H (subsetEdge H s) (subsetEdge_injective H s) s 1 (by
    intro e f hne
    change _ ↔ 0 < (subsetEdge H s e ∩ subsetEdge H s f).card
    rw [Finset.card_pos]
    exact (subsetEdge_overlap H s e f hne).symm)

/-- The forward lift preserves alpha-acyclicity. -/
theorem subsetLift_alphaAcyclic {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H)
    (s : ℕ) : IsAlphaAcyclic (subsetLift H s) := by
  rcases hH with hEmpty | ⟨J, hJ⟩
  · exact Or.inl (edgeImage_edges_empty H (subsetEdge H s) hEmpty)
  · refine Or.inr ⟨_, edgeImage_isJoinTree hJ (subsetEdge H s) (subsetEdge_injective H s) ?_⟩
    intro x e f he hf p hp w hw
    cases x with
    | inl S =>
        obtain ⟨heS, hc⟩ := (subsetEdge_subset H s e S).mp he
        obtain ⟨hfS, _⟩ := (subsetEdge_subset H s f S).mp hf
        exact (subsetEdge_subset H s w S).mpr ⟨(mem_trace H S w).mp
          (trace_path_convex hJ S ((mem_trace H S e).mpr heS)
            ((mem_trace H S f).mpr hfS) p hp w hw), hc⟩
    | inr a =>
        have hef : e = f := ((subsetEdge_private H s e a).mp he).symm.trans
          ((subsetEdge_private H s f a).mp hf)
        subst f
        have hn : p = SimpleGraph.Walk.nil :=
          (hJ.1.existsUnique_path e e).unique hp SimpleGraph.Walk.IsPath.nil
        have hwe : w = e := by
          simpa only [hn, SimpleGraph.Walk.support_nil, List.mem_singleton] using hw
        subst w
        exact he

/-- Replace each ground vertex by a disjoint block of s copies. -/
def blockEdge (s : ℕ) (A : Finset V) : Finset (V × Fin s) := A.product Finset.univ

@[simp] theorem mem_blockEdge (s : ℕ) (A : Finset V) (x : V) (i : Fin s) :
    (x, i) ∈ blockEdge s A ↔ x ∈ A := by simp [blockEdge]

/-- A nonempty block lets us recover its original ground vertex. -/
theorem blockEdge_injective (s : ℕ) (hs : 0 < s) : Function.Injective (blockEdge (V := V) s) := by
  intro A B h
  ext x
  have hm : (x, (⟨0, hs⟩ : Fin s)) ∈ blockEdge s A ↔
      (x, (⟨0, hs⟩ : Fin s)) ∈ blockEdge s B := by rw [h]
  simpa using hm

/-- Exact intersection formula for block expansion. -/
theorem blockEdge_inter (s : ℕ) (A B : Finset V) :
    blockEdge s A ∩ blockEdge s B = blockEdge s (A ∩ B) := by
  ext ⟨x, i⟩
  simp

/-- Disjoint blocks multiply intersection cardinalities by s. -/
theorem blockEdge_inter_card (s : ℕ) (A B : Finset V) :
    (blockEdge s A ∩ blockEdge s B).card = s * (A ∩ B).card := by
  rw [blockEdge_inter]
  have h : (blockEdge s (A ∩ B)).card =
      (A ∩ B).card * (Finset.univ : Finset (Fin s)).card := Finset.card_product _ _
  simpa [Nat.mul_comm] using h

/-- The reverse transformation, expanding all ground vertices in blocks. -/
noncomputable def blockLift (H : FiniteHypergraph V) (s : ℕ) :
    FiniteHypergraph (V × Fin s) := edgeImage H (fun e => blockEdge s e.val)

theorem blockFamily_injective (H : FiniteHypergraph V) (s : ℕ) (hs : 0 < s) :
    Function.Injective (fun e : H.edges => blockEdge s e.val) := by
  intro e f h
  exact Subtype.ext (blockEdge_injective s hs h)

/-- Ordinary intersection becomes intersection of at least s copied vertices. -/
noncomputable def blockLift_lineIso (H : FiniteHypergraph V) (s : ℕ) (hs : 0 < s) :
    sLineGraph H 1 ≃g sLineGraph (blockLift H s) s :=
  edgeImageLineIso H (fun e => blockEdge s e.val) (blockFamily_injective H s hs) 1 s (by
    intro e f _
    rw [blockEdge_inter_card]
    constructor
    · intro h
      simpa using Nat.mul_le_mul_left s h
    · intro h
      by_contra hn
      have hz : (e.val ∩ f.val).card = 0 := by omega
      simp only [hz, Nat.mul_zero] at h
      omega)

/-- Block expansion preserves alpha-acyclicity for positive thresholds. -/
theorem blockLift_alphaAcyclic {H : FiniteHypergraph V} (hH : IsAlphaAcyclic H)
    (s : ℕ) (hs : 0 < s) : IsAlphaAcyclic (blockLift H s) := by
  rcases hH with hEmpty | ⟨J, hJ⟩
  · exact Or.inl (edgeImage_edges_empty H (fun e => blockEdge s e.val) hEmpty)
  · refine Or.inr ⟨_, edgeImage_isJoinTree hJ (fun e => blockEdge s e.val)
      (blockFamily_injective H s hs) ?_⟩
    rintro ⟨x, i⟩ e f he hf p hp w hw
    apply (mem_blockEdge s w.val x i).mpr
    exact (isJoinTree_iff_paths H J).mp hJ |>.2 x e f
      ((mem_blockEdge s e.val x i).mp he) ((mem_blockEdge s f.val x i).mp hf) p hp w hw

/-- Closed-neighborhood membership, independent of hypergraph representations. -/
def ClosedAdjacent {A : Type*} (G : SimpleGraph A) (x y : A) : Prop := x = y ∨ G.Adj x y

/-- A maximum neighbor in a specified remaining vertex set. -/
def IsMaximumNeighborOn {A : Type*} (G : SimpleGraph A) (R : Set A) (x y : A) : Prop :=
  y ∈ R ∧ ClosedAdjacent G x y ∧
    ∀ z ∈ R, ClosedAdjacent G x z → ∀ w ∈ R,
      ClosedAdjacent G z w → ClosedAdjacent G y w

/-- A maximum-neighborhood ordering, in the standard induced-suffix formulation.
Source: Brandstädt–Dragan–Chepoi–Voloshin (1998), Section 2,
https://www.cs.kent.edu/~dragan/DualChGr.pdf . -/
def IsMaximumNeighborhoodOrdering {A : Type*} [Fintype A] (G : SimpleGraph A)
    (order : Fin (Fintype.card A) ≃ A) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ IsMaximumNeighborOn G
    {x | ∃ k, i ≤ k ∧ order k = x} (order i) (order j)

/-- Dually chordal means admitting a maximum-neighborhood ordering.
In particular, the empty graph satisfies this definition vacuously. -/
def IsDuallyChordal {A : Type*} [Fintype A] (G : SimpleGraph A) : Prop :=
  ∃ order : Fin (Fintype.card A) ≃ A, IsMaximumNeighborhoodOrdering G order

theorem isDuallyChordal_of_isEmpty {A : Type*} [Fintype A] [IsEmpty A]
    (G : SimpleGraph A) : IsDuallyChordal G := by
  refine ⟨(Fintype.equivFin A).symm, ?_⟩
  intro i
  have he : Fintype.card A = 0 := Fintype.card_eq_zero
  have hi := i.isLt
  omega

/-- Finite-ground alpha-acyclic hypergraph representation at a fixed threshold.
The ground universe can differ from the graph vertex universe. -/
def IsLineRealizable {A : Type v} (G : SimpleGraph A) (s : ℕ) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (d : DecidableEq W) (K : @FiniteHypergraph W d),
    @IsAlphaAcyclic W d K ∧ Nonempty (G ≃g @sLineGraph W d K s)

/-- The empty graph is represented by the empty alpha-acyclic edge family.
The lifted empty ground type allows any ground and graph universe levels. -/
theorem lineRealizable_of_isEmpty {A : Type v} [IsEmpty A]
    (G : SimpleGraph A) (s : ℕ) : IsLineRealizable.{u, v} G s := by
  classical
  let K : FiniteHypergraph (ULift.{u} (Fin 0)) := ⟨∅⟩
  letI : IsEmpty K.edges := ⟨fun e => by
    have hm := e.property
    simpa only [K, Finset.notMem_empty] using hm⟩
  let φ : G ≃g sLineGraph K s :=
    { toEquiv := Equiv.equivOfIsEmpty A K.edges
      map_rel_iff' := by intro a b; exact isEmptyElim a }
  exact ⟨ULift.{u} (Fin 0), inferInstance, inferInstance, K, Or.inl rfl, ⟨φ⟩⟩

/-- Nonempty represented graphs still have the original join-tree witnesses. -/
theorem IsLineRealizable.exists_joinTree {A : Type v} [Nonempty A]
    {G : SimpleGraph A} {s : ℕ} (h : IsLineRealizable.{u, v} G s) :
    ∃ (W : Type u) (_ : Finite W) (d : DecidableEq W) (K : @FiniteHypergraph W d)
      (J : SimpleGraph K.edges), @IsJoinTree W d K J ∧
        Nonempty (G ≃g @sLineGraph W d K s) := by
  obtain ⟨W, hfin, d, K, hK, ⟨φ⟩⟩ := h
  let a : A := Classical.choice inferInstance
  obtain ⟨J, hJ⟩ := hK.exists_joinTree ⟨(φ a).val, (φ a).property⟩
  exact ⟨W, hfin, d, K, J, hJ, ⟨φ⟩⟩

/-- Classical input C1, to be proved in step 13, not assumed as a global axiom.
The empty-graph instance is already proved below. -/
def OrdinaryLineCharacterization {A : Type v} [Fintype A] (G : SimpleGraph A) : Prop :=
  IsDuallyChordal G ↔ IsLineRealizable.{u, v} G 1

theorem ordinaryLineCharacterization_of_isEmpty {A : Type v} [Fintype A] [IsEmpty A]
    (G : SimpleGraph A) : OrdinaryLineCharacterization.{u, v} G :=
  ⟨fun _ => lineRealizable_of_isEmpty G 1, fun _ => isDuallyChordal_of_isEmpty G⟩

/-- Only the nonempty cases remain when proving the classical characterization. -/
theorem ordinaryLineCharacterization_of_nonempty_case {A : Type v} [Fintype A]
    (G : SimpleGraph A) (h : Nonempty A → OrdinaryLineCharacterization.{u, v} G) :
    OrdinaryLineCharacterization.{u, v} G := by
  rcases isEmpty_or_nonempty A with hEmpty | hNonempty
  · letI := hEmpty
    exact ordinaryLineCharacterization_of_isEmpty G
  · exact h hNonempty

/-- Both transformations show that representability is threshold-independent. -/
theorem lineRealizable_threshold_iff {A : Type v} (G : SimpleGraph A)
    (s : ℕ) (hs : 0 < s) : IsLineRealizable.{u, v} G s ↔ IsLineRealizable.{u, v} G 1 := by
  constructor
  · rintro ⟨W, hfin, d, K, hK, ⟨φ⟩⟩
    letI := hfin
    letI := d
    exact ⟨Finset W ⊕ K.edges, inferInstance, inferInstance, subsetLift K s,
      subsetLift_alphaAcyclic hK s, ⟨φ.trans (subsetLift_lineIso K s)⟩⟩
  · rintro ⟨W, hfin, d, K, hK, ⟨φ⟩⟩
    letI := hfin
    letI := d
    exact ⟨W × Fin s, inferInstance, inferInstance, blockLift K s,
      blockLift_alphaAcyclic hK s hs, ⟨φ.trans (blockLift_lineIso K s hs)⟩⟩

/-- Theorems 5.1/1.1, conditional only on the explicit classical input C1. -/
theorem sLineGraph_characterization {A : Type v} [Fintype A] (G : SimpleGraph A)
    (hOrdinary : OrdinaryLineCharacterization.{u, v} G) (s : ℕ) (hs : 0 < s) :
    IsDuallyChordal G ↔ IsLineRealizable.{u, v} G s :=
  hOrdinary.trans (lineRealizable_threshold_iff G s hs).symm

end Thesis
