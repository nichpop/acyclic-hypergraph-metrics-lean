import Mathlib
import ThesisFormalization.HypergraphFoundations

/-!
# Proposition 2.2: every finite simple graph is an s-line graph

The proof follows the *corrected* paper: a private vertex `Sum.inl u` is placed
in each hyperedge, while for every graph edge `e` we create a block of
`s` vertices `Sum.inr (e, i)` indexed by `i : Fin s`.

The construction, intersection formula, and graph isomorphism are checked by
the default library build. The metric-isometry consequence is proved in
`ThesisFormalization.NativeMetric`.
-/

open Finset

namespace Thesis
attribute [local instance] Classical.propDecidable

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Universe of private vertices and `s`-blocks for each unordered graph edge. -/
abbrev RealizationVertex (U : Type*) (s : ℕ) := U ⊕ (Sym2 U × Fin s)

/-- Whether an original vertex `u` lies on a graph edge `e`. -/
def Incident (u : U) (e : Sym2 U) : Prop := u ∈ e

/-- The corrected hyperedge E_u = {p_u} ∪ ⋃_{uv ∈ F} B_{uv}. -/
noncomputable def realizationEdge (G : SimpleGraph U) (s : ℕ) (u : U) :
    Finset (RealizationVertex U s) := by
  classical
  exact Finset.univ.filter fun x =>
    match x with
    | Sum.inl v => v = u
    | Sum.inr (e, _) => e ∈ G.edgeSet ∧ Incident u e

@[simp] theorem private_mem_realizationEdge
    (G : SimpleGraph U) (s : ℕ) (u v : U) :
    (Sum.inl v : RealizationVertex U s) ∈ realizationEdge G s u ↔ v = u := by
  classical
  simp [realizationEdge]

/-- The private vertices rule out duplicate hyperedges, including isolates. -/
theorem realizationEdge_injective (G : SimpleGraph U) (s : ℕ) :
    Function.Injective (realizationEdge G s) := by
  intro u v huv
  have hu : (Sum.inl u : RealizationVertex U s) ∈ realizationEdge G s v := by
    rw [← huv]
    simp
  exact (private_mem_realizationEdge G s v u).mp hu

/-- The hypergraph with one distinct hyperedge for every original graph vertex. -/
noncomputable def graphRealization (G : SimpleGraph U) (s : ℕ) :
    FiniteHypergraph (RealizationVertex U s) := by
  classical
  exact ⟨Finset.univ.image (realizationEdge G s)⟩

/-- Identify a graph vertex with its realized hyperedge. -/
noncomputable def realizationEquiv (G : SimpleGraph U) (s : ℕ) :
    U ≃ (graphRealization G s).edges := by
  classical
  refine Equiv.ofBijective
    (fun u => (⟨realizationEdge G s u, by simp [graphRealization]⟩ :
      (graphRealization G s).edges)) ?_
  constructor
  · intro u v huv
    apply realizationEdge_injective G s
    exact congrArg Subtype.val huv
  · rintro ⟨e, he⟩
    simp only [graphRealization, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu⟩ := he
    exact ⟨u, Subtype.ext hu⟩

/-- Membership in a realized hyperedge for a block vertex. -/
@[simp] theorem block_mem_realizationEdge (G : SimpleGraph U) (s : ℕ)
    (u : U) (e : Sym2 U) (i : Fin s) :
    (Sum.inr (e, i) : RealizationVertex U s) ∈ realizationEdge G s u ↔
      e ∈ G.edgeSet ∧ u ∈ e := by
  classical
  simp only [realizationEdge, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rfl

/-- A block lies in the intersection precisely when its edge joins the two
    original vertices. This is the critical endpoint calculation. -/
theorem block_mem_inter_iff (G : SimpleGraph U) (s : ℕ)
    (u v : U) (huv : u ≠ v) (e : Sym2 U) (i : Fin s) :
    (Sum.inr (e, i) : RealizationVertex U s) ∈
        realizationEdge G s u ∩ realizationEdge G s v ↔
      e = Sym2.mk u v ∧ G.Adj u v := by
  classical
  rw [Finset.mem_inter, block_mem_realizationEdge,
    block_mem_realizationEdge]
  constructor
  · rintro ⟨⟨he, hue⟩, ⟨_, hve⟩⟩
    have heq : e = Sym2.mk u v :=
      (Sym2.mem_and_mem_iff huv).mp ⟨hue, hve⟩
    refine ⟨heq, ?_⟩
    simpa [heq] using he
  · rintro ⟨rfl, hadj⟩
    have he : Sym2.mk u v ∈ G.edgeSet := by simpa using hadj
    exact ⟨⟨he, Sym2.mem_mk_left u v⟩,
      ⟨he, Sym2.mem_mk_right u v⟩⟩

/-- Exact intersection formula: for adjacent distinct vertices the shared
    vertices form a single block; otherwise their intersection is empty. -/
theorem realization_inter_eq (G : SimpleGraph U) (s : ℕ)
    (u v : U) (huv : u ≠ v) :
    realizationEdge G s u ∩ realizationEdge G s v =
      if G.Adj u v then
        Finset.univ.image (fun i : Fin s =>
          (Sum.inr (Sym2.mk u v, i) : RealizationVertex U s))
      else ∅ := by
  classical
  ext x

  cases x with
  | inl w =>
      by_cases hwu : w = u
      · subst w
        simp [Finset.mem_inter, private_mem_realizationEdge, huv]
        split_ifs <;> simp
      · simp [Finset.mem_inter, private_mem_realizationEdge, hwu]
        split_ifs <;> simp
  | inr pair =>
      rcases pair with ⟨e, i⟩
      rw [block_mem_inter_iff G s u v huv e i]
      split_ifs with hadj
      · simp only [hadj, true_and, Finset.mem_image,
          Finset.mem_univ, Sum.inr.injEq,
          Prod.mk.injEq, exists_eq_right]
        simp only [and_true]
        exact eq_comm
      · simp [hadj]



/-- The single common block of adjacent realized hyperedges has size `s`. -/
theorem realization_inter_card (G : SimpleGraph U) (s : ℕ)
    (u v : U) (huv : u ≠ v) :
    (realizationEdge G s u ∩ realizationEdge G s v).card =
      if G.Adj u v then s else 0 := by
  classical
  rw [realization_inter_eq G s u v huv]
  split_ifs
  · have hinj : Function.Injective (fun i : Fin s =>
        (Sum.inr (Sym2.mk u v, i) : RealizationVertex U s)) := by
      intro i j hij
      exact (Prod.mk.inj (Sum.inr.inj hij)).2
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · simp

/-- Proposition 2.2's adjacency calculation for strictly positive threshold. -/
theorem realization_overlap_iff (G : SimpleGraph U) (s : ℕ)
    (hs : 0 < s) (u v : U) (huv : u ≠ v) :
    s ≤ ((realizationEdge G s u) ∩ (realizationEdge G s v)).card ↔ G.Adj u v := by
  rw [realization_inter_card G s u v huv]
  split_ifs with hadj
  · simp [hadj]
  · simp [hadj, Nat.not_le.mpr hs]



/-- The graph isomorphism of Proposition 2.2. -/
noncomputable def graphRealizationIso (G : SimpleGraph U)
    (s : ℕ) (hs : 0 < s) :
    G ≃g sLineGraph (graphRealization G s) s := by
  classical
  refine {
    toEquiv := realizationEquiv G s
    map_rel_iff' := ?_
  }
  intro u v
  constructor
  · intro h
    -- Reverse direction: adjacency in the s-line graph implies adjacency in G.
    have huv : u ≠ v := by
      intro heq
      subst v
      exact h.1 rfl
    exact (realization_overlap_iff G s hs u v huv).mp h.2
  · intro h
    -- Forward direction: adjacency in G implies adjacency in the s-line graph.
    constructor

    · intro hEq
      have hSubtype : realizationEquiv G s u =
          realizationEquiv G s v := by
        exact Subtype.ext hEq
      have huv : u = v :=
        (realizationEquiv G s).injective hSubtype
      exact (G.ne_of_adj h) huv

    · exact (realization_overlap_iff G s hs u v
        (G.ne_of_adj h)).mpr h



end Thesis
