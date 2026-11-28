import ThesisFormalization.RootedSubtrees

/-! # Ancestors and descendant cardinalities of a finite rooted tree -/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable

variable {A : Type*} (D : Thesis.RankedRoot A)

def ParentStep (a b : A) : Prop := a ≠ D.root ∧ D.parent a = b

/-- Ancestors include the vertex itself; parent steps stop at the root. -/
def IsAncestor (a b : A) : Prop := Relation.ReflTransGen D.ParentStep b a

theorem ancestor_refl (a : A) : D.IsAncestor a a := .refl

theorem parent_ancestor {a : A} (ha : a ≠ D.root) : D.IsAncestor (D.parent a) a :=
  Relation.ReflTransGen.single ⟨ha, rfl⟩

theorem ancestor_trans {a b c : A} (hab : D.IsAncestor a b) (hbc : D.IsAncestor b c) :
    D.IsAncestor a c := hbc.trans hab

theorem ancestor_iff {a b : A} : D.IsAncestor a b ↔
    a = b ∨ (b ≠ D.root ∧ D.IsAncestor a (D.parent b)) := by
  constructor
  · intro h
    rcases h.cases_head with he | ⟨c, ⟨hb, hc⟩, hca⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨hb, hc.symm ▸ hca⟩
  · rintro (rfl | ⟨hb, h⟩)
    · exact .refl
    · exact Relation.ReflTransGen.head ⟨hb, rfl⟩ h

theorem ancestor_rank_le {a b : A} (h : D.IsAncestor a b) : D.rank a ≤ D.rank b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_refl _
  | @head b c hbc hca ih =>
    have hp := D.parent_lt b hbc.1
    rw [hbc.2] at hp
    exact ih.trans hp.le

theorem ancestor_rank_lt {a b : A} (h : D.IsAncestor a b) (hne : a ≠ b) :
    D.rank a < D.rank b := by
  rcases D.ancestor_iff.mp h with he | ⟨hb, hp⟩
  · exact (hne he).elim
  · exact (D.ancestor_rank_le hp).trans_lt (D.parent_lt b hb)

theorem ancestor_antisymm {a b : A} (hab : D.IsAncestor a b) (hba : D.IsAncestor b a) : a = b := by
  by_contra hne
  have hl := D.ancestor_rank_lt hab hne
  have hu := D.ancestor_rank_le hba
  omega

theorem ancestor_root_iff {a : A} : D.IsAncestor a D.root ↔ a = D.root := by
  rw [D.ancestor_iff]
  simp

theorem root_ancestor (a : A) : D.IsAncestor D.root a := by
  have h : ∀ n, ∀ a, D.rank a = n → D.IsAncestor D.root a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases he : a = D.root
      · subst a; exact .refl
      · exact D.ancestor_trans (ih _ (by have := D.parent_lt a he; omega) _ rfl)
          (D.parent_ancestor he)
  exact h _ a rfl

theorem ancestors_comparable {a b c : A} (ha : D.IsAncestor a c) (hb : D.IsAncestor b c) :
    D.IsAncestor a b ∨ D.IsAncestor b a := by
  have h : ∀ n, ∀ c, D.rank c = n → ∀ a b,
      D.IsAncestor a c → D.IsAncestor b c → D.IsAncestor a b ∨ D.IsAncestor b a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hcn a b ha hb
      rcases D.ancestor_iff.mp ha with rfl | ⟨hc, ha⟩
      · exact Or.inr hb
      rcases D.ancestor_iff.mp hb with rfl | ⟨_, hb⟩
      · exact Or.inl ((D.ancestor_iff).mpr (Or.inr ⟨hc, ha⟩))
      exact ih _ (by have := D.parent_lt c hc; omega) _ rfl a b ha hb
  exact h _ c rfl a b ha hb

def IsChild (a p : A) : Prop := a ≠ D.root ∧ D.parent a = p

variable [Fintype A]

noncomputable def descendants (a : A) : Finset A := by
  classical
  exact Finset.univ.filter (D.IsAncestor a)

@[simp] theorem mem_descendants (a b : A) : b ∈ D.descendants a ↔ D.IsAncestor a b := by
  classical
  simp [descendants]

theorem self_mem_descendants (a : A) : a ∈ D.descendants a :=
  (D.mem_descendants a a).mpr (.refl)

theorem descendants_card_pos (a : A) : 0 < (D.descendants a).card :=
  Finset.card_pos.mpr ⟨a, D.self_mem_descendants a⟩

@[simp] theorem descendants_root : D.descendants D.root = Finset.univ := by
  classical
  ext a
  simp [D.root_ancestor a]

theorem descendants_subset {a b : A} (hab : D.IsAncestor a b) :
    D.descendants b ⊆ D.descendants a := by
  intro c hc
  exact (D.mem_descendants a c).mpr (D.ancestor_trans hab ((D.mem_descendants b c).mp hc))

theorem parent_not_mem_descendants {a : A} (ha : a ≠ D.root) :
    D.parent a ∉ D.descendants a := by
  intro h
  have hl := D.parent_lt a ha
  have hu := D.ancestor_rank_le ((D.mem_descendants a _).mp h)
  omega

theorem descendants_child_subset_erase {a p : A} (ha : D.IsChild a p) :
    D.descendants a ⊆ (D.descendants p).erase p := by
  classical
  intro b hb
  have hap : D.IsAncestor p a := ha.2 ▸ D.parent_ancestor ha.1
  refine Finset.mem_erase.mpr ⟨?_, D.descendants_subset hap hb⟩
  intro he
  subst b
  exact D.parent_not_mem_descendants ha.1 (ha.2.symm ▸ hb)

theorem descendants_child_card_lt {a p : A} (ha : D.IsChild a p) :
    (D.descendants a).card < (D.descendants p).card := by
  classical
  have h := Finset.card_le_card (D.descendants_child_subset_erase ha)
  rw [Finset.card_erase_of_mem (D.self_mem_descendants p)] at h
  have hp := D.descendants_card_pos p
  omega

theorem descendants_siblings_disjoint {a b p : A} (ha : D.IsChild a p)
    (hb : D.IsChild b p) (hne : a ≠ b) : Disjoint (D.descendants a) (D.descendants b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro c hca hcb
  have hA := (D.mem_descendants a c).mp hca
  have hB := (D.mem_descendants b c).mp hcb
  rcases D.ancestors_comparable hA hB with hab | hba
  · rcases D.ancestor_iff.mp hab with he | ⟨_, hap⟩
    · exact hne he
    · rw [hb.2] at hap
      have hl := D.parent_lt a ha.1
      rw [ha.2] at hl
      have hu := D.ancestor_rank_le hap
      omega
  · rcases D.ancestor_iff.mp hba with he | ⟨_, hbp⟩
    · exact hne he.symm
    · rw [ha.2] at hbp
      have hl := D.parent_lt b hb.1
      rw [hb.2] at hl
      have hu := D.ancestor_rank_le hbp
      omega

theorem descendants_siblings_card {a b p : A} (ha : D.IsChild a p)
    (hb : D.IsChild b p) (hne : a ≠ b) :
    (D.descendants a).card + (D.descendants b).card + 1 ≤ (D.descendants p).card := by
  classical
  have hsub := Finset.union_subset (D.descendants_child_subset_erase ha)
    (D.descendants_child_subset_erase hb)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (D.descendants_siblings_disjoint ha hb hne),
    Finset.card_erase_of_mem (D.self_mem_descendants p)] at h
  have hp := D.descendants_card_pos p
  omega

end Thesis.RankedRoot
