import ThesisFormalization.RootedSubtrees
import ThesisFormalization.ThresholdTransforms

/-!
# Neighborhood subtrees imply maximum-neighborhood orderings

The ordering refines gate rank by vertex rank. This tie-break keeps a gate
available when its vertex is processed, including universal-vertex examples.
-/

namespace Thesis

theorem ClosedAdjacent.symm {A : Type*} {G : SimpleGraph A} {a b : A}
    (h : ClosedAdjacent G a b) : ClosedAdjacent G b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem closedAdjacent_iso {A B : Type*} {G : SimpleGraph A} {K : SimpleGraph B}
    (φ : G ≃g K) (a b : A) : ClosedAdjacent K (φ a) (φ b) ↔ ClosedAdjacent G a b := by
  simp only [ClosedAdjacent, φ.injective.eq_iff, φ.map_adj_iff]

/-- The order property with an explicit index size, avoiding cardinality casts. -/
def IsMNOAt {A : Type*} {n : ℕ} (G : SimpleGraph A) (o : Fin n ≃ A) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ IsMaximumNeighborOn G
    {x | ∃ k, i ≤ k ∧ o k = x} (o i) (o j)

theorem isDuallyChordal_of_order {A : Type*} [Fintype A] {n : ℕ}
    (G : SimpleGraph A) (o : Fin n ≃ A) (ho : IsMNOAt G o) : IsDuallyChordal G := by
  have hn : n = Fintype.card A := by simpa using Fintype.card_congr o
  subst n
  exact ⟨o, ho⟩

theorem IsMaximumNeighborOn.map {A B : Type*} {G : SimpleGraph A} {K : SimpleGraph B}
    (φ : G ≃g K) (R : Set A) {x y : A} (h : IsMaximumNeighborOn G R x y) :
    IsMaximumNeighborOn K (φ '' R) (φ x) (φ y) := by
  refine ⟨⟨y, h.1, rfl⟩, (closedAdjacent_iso φ x y).mpr h.2.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hxz _ ⟨w, hw, rfl⟩ hzw
  exact (closedAdjacent_iso φ y w).mpr
    (h.2.2 z hz ((closedAdjacent_iso φ x z).mp hxz) w hw
      ((closedAdjacent_iso φ z w).mp hzw))

theorem IsMNOAt.map {A B : Type*} {n : ℕ} {G : SimpleGraph A} {K : SimpleGraph B}
    (o : Fin n ≃ A) (ho : IsMNOAt G o) (φ : G ≃g K) : IsMNOAt K (o.trans φ.toEquiv) := by
  intro i
  obtain ⟨j, hij, hm⟩ := ho i
  refine ⟨j, hij, ?_⟩
  have he : φ '' {x | ∃ k, i ≤ k ∧ o k = x} =
      {y | ∃ k, i ≤ k ∧ (o.trans φ.toEquiv) k = y} := by
    ext y
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨o k, ⟨k, hk, rfl⟩, rfl⟩
  change IsMaximumNeighborOn K
    {y | ∃ k, i ≤ k ∧ (o.trans φ.toEquiv) k = y} (φ (o i)) (φ (o j))
  rw [← he]
  exact hm.map φ _

theorem IsDuallyChordal.map {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {K : SimpleGraph B} (hG : IsDuallyChordal G) (φ : G ≃g K) :
    IsDuallyChordal K := by
  obtain ⟨o, ho⟩ := hG
  exact isDuallyChordal_of_order K (o.trans φ.toEquiv) ((show IsMNOAt G o from ho).map o φ)

/-- Enumerate a finite type in nonincreasing order of an arbitrary natural score. -/
theorem exists_antitone_enumeration (A : Type*) [Fintype A] (f : A → ℕ) :
    ∃ o : Fin (Fintype.card A) ≃ A, ∀ i j, i ≤ j → f (o j) ≤ f (o i) := by
  classical
  let n := Fintype.card A
  let q := Fintype.equivFin A
  let g : A → ℕ := fun a => f a * n + (q a).val
  have hinj : Function.Injective g := by
    intro a b h
    have hm := congrArg (fun k => k % n) h
    change (f a * n + (q a).val) % n = (f b * n + (q b).val) % n at hm
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (q a).isLt, Nat.mod_eq_of_lt (q b).isLt] at hm
    exact q.injective (Fin.ext hm)
  letI : LinearOrder A := LinearOrder.lift' g hinj
  let o : Fin (Fintype.card A) ≃o OrderDual A := Fintype.orderIsoFinOfCardEq _ rfl
  refine ⟨o.toEquiv, ?_⟩
  intro i j hij
  have h := o.monotone hij
  change g (o j) ≤ g (o i) at h
  have hn : 0 < n := by have := (q (o i)).isLt; omega
  have hdiv (a : A) : g a / n = f a := by
    dsimp [g]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (q a).isLt, zero_add]
  have hd := Nat.div_le_div_right (c := n) h
  change f (o j) ≤ f (o i)
  calc
    f (o j) = g (o j) / n := (hdiv (o j)).symm
    _ ≤ g (o i) / n := hd
    _ = f (o i) := hdiv (o i)

theorem blockScore_first_le {m a b c d : ℕ} (hd : d < m)
    (h : a * m + c ≤ b * m + d) : a ≤ b := by
  by_contra hab
  have hh : b + 1 ≤ a := by omega
  have hm := Nat.mul_le_mul_right m hh
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- The gate ordering theorem; no hypergraph characterization is assumed. -/
theorem isDuallyChordal_of_neighborhood_subtrees {A : Type*} [Fintype A]
    (G : SimpleGraph A) (D : RankedRoot A)
    (hc : ∀ a, (D.graph.induce {b | ClosedAdjacent G a b}).Connected) :
    IsDuallyChordal G := by
  classical
  let N : A → Set A := fun a => {b | ClosedAdjacent G a b}
  let g : A → A := fun a => D.gate (N a) (hc a)
  let M := (Finset.univ.sup D.rank) + 1
  have hM (a : A) : D.rank a < M := by
    have h := Finset.le_sup (f := D.rank) (Finset.mem_univ a)
    dsimp [M]
    omega
  let score : A → ℕ := fun a => D.rank (g a) * M + D.rank a
  have hgmem (a : A) : ClosedAdjacent G a (g a) := D.gate_mem (N a) (hc a)
  have hscore (a : A) (hne : g a ≠ a) : score (g a) < score a := by
    have hg := D.gate_rank_le (N (g a)) (hc (g a))
      (show g a ∈ N (g a) from Or.inl rfl)
    have ha := D.gate_rank_lt (N a) (hc a)
      (show a ∈ N a from Or.inl rfl) hne.symm
    change D.rank (g (g a)) ≤ D.rank (g a) at hg
    change D.rank (g a) < D.rank a at ha
    have hbound := hM (g a)
    dsimp [score]
    by_cases he : D.rank (g (g a)) = D.rank (g a)
    · rw [he]; omega
    · have hm := Nat.mul_le_mul_right M (show D.rank (g (g a)) + 1 ≤ D.rank (g a) by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hm
      omega
  obtain ⟨o, ho⟩ := exists_antitone_enumeration A score
  apply isDuallyChordal_of_order G o
  intro i
  let j := o.symm (g (o i))
  have hj : i ≤ j := by
    by_cases he : g (o i) = o i
    · simp [j, he]
    · by_contra hh
      have hji : j ≤ i := le_of_lt (lt_of_not_ge hh)
      have hm := ho j i hji
      have hl := hscore (o i) he
      simp only [j, Equiv.apply_symm_apply] at hm
      omega
  refine ⟨j, hj, ⟨⟨j, hj, rfl⟩, ?_, ?_⟩⟩
  · simpa only [j, Equiv.apply_symm_apply] using hgmem (o i)
  · rintro z ⟨k, hk, rfl⟩ hxz w ⟨l, hl, rfl⟩ hzw
    have hsc := ho i l hl
    have hdepth : D.rank (g (o l)) ≤ D.rank (g (o i)) :=
      blockScore_first_le (hM (o i)) hsc
    have hm := D.gate_mem_of_inter (N (o i)) (N (o l)) (hc (o i)) (hc (o l))
      hxz hzw.symm hdepth
    change ClosedAdjacent G (o l) (g (o i)) at hm
    simpa only [j, Equiv.apply_symm_apply] using hm.symm

end Thesis
