import ThesisFormalization.HeavyPathBudget

/-!
# Consistent monotone colors and root-path segment lists

The color of a parent edge is the head of its heavy path. The root label is
retained as an initial segment head, possibly representing zero edges.
-/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

def HeavyStep (a b : A) : Prop := D.IsChild a b ∧ a = D.heavyChild b

def IsHeavyAncestor (a b : A) : Prop := Relation.ReflTransGen D.HeavyStep b a

theorem heavyAncestor_ancestor {a b : A} (h : D.IsHeavyAncestor a b) : D.IsAncestor a b := by
  induction h with
  | refl => exact .refl
  | tail h hs ih => exact ih.tail hs.1

theorem heavy_descendants_comparable {a b c : A}
    (ha : D.IsHeavyAncestor c a) (hb : D.IsHeavyAncestor c b) :
    D.IsAncestor a b ∨ D.IsAncestor b a := by
  induction ha generalizing b with
  | refl => exact Or.inl (D.heavyAncestor_ancestor hb)
  | @tail c d hac hcd ih =>
    rcases hb.cases_tail with he | ⟨e, hbe, hed⟩
    · subst b
      exact Or.inr (D.heavyAncestor_ancestor (hac.tail hcd))
    · have hec : e = c := hed.2.trans hcd.2.symm
      subst e
      exact ih hbe

theorem heavyAncestor_interval {a b c : A} (hac : D.IsHeavyAncestor a c)
    (hab : D.IsAncestor a b) (hbc : D.IsAncestor b c) : D.IsHeavyAncestor b c := by
  revert b
  induction hac using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro b hab hba
    have he := D.ancestor_antisymm hab hba
    subst b
    exact .refl
  | @head c d hcd hda ih =>
    intro b hab hbc
    rcases D.ancestor_iff.mp hbc with rfl | ⟨_, hbp⟩
    · exact .refl
    · rw [hcd.1.2] at hbp
      exact Relation.ReflTransGen.head hcd (ih hab hbp)

noncomputable def pathColor (D : Thesis.RankedRoot A) (a : A) : A :=
  if ha : a = D.root then D.root else
    if a = D.heavyChild (D.parent a) then D.pathColor (D.parent a) else a
termination_by D.rank a
decreasing_by exact D.parent_lt a ha

@[simp] theorem pathColor_root : D.pathColor D.root = D.root := by
  rw [pathColor]; simp

theorem pathColor_of_ne {a : A} (ha : a ≠ D.root) :
    D.pathColor a = if a = D.heavyChild (D.parent a) then D.pathColor (D.parent a) else a := by
  rw [pathColor, dif_neg ha]

theorem pathColor_heavy_step {a b : A} (h : D.HeavyStep a b) : D.pathColor a = D.pathColor b := by
  rw [D.pathColor_of_ne h.1.1]
  have hh : a = D.heavyChild (D.parent a) := by rw [h.1.2]; exact h.2
  rw [if_pos hh, h.1.2]

theorem pathColor_eq_of_heavyAncestor {a b : A} (h : D.IsHeavyAncestor a b) :
    D.pathColor b = D.pathColor a := by
  induction h with
  | refl => rfl
  | tail h hs ih => exact ih.trans (D.pathColor_heavy_step hs)

theorem pathColor_heavyAncestor (a : A) : D.IsHeavyAncestor (D.pathColor a) a := by
  have h : ∀ n, ∀ a, D.rank a = n → D.IsHeavyAncestor (D.pathColor a) a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases ha : a = D.root
      · subst a; rw [D.pathColor_root]; exact .refl
      · rw [D.pathColor_of_ne ha]
        split_ifs with hh
        · have hi := ih _ (by have := D.parent_lt a ha; omega) (D.parent a) rfl
          exact Relation.ReflTransGen.head ⟨⟨ha, rfl⟩, hh⟩ hi
        · exact .refl
  exact h _ a rfl

theorem pathColor_ancestor (a : A) : D.IsAncestor (D.pathColor a) a :=
  D.heavyAncestor_ancestor (D.pathColor_heavyAncestor a)

@[simp] theorem pathColor_idempotent (a : A) : D.pathColor (D.pathColor a) = D.pathColor a :=
  (D.pathColor_eq_of_heavyAncestor (D.pathColor_heavyAncestor a)).symm

/-- A color cannot branch into two incomparable descendant paths. -/
theorem sameColor_comparable {a b : A} (he : D.pathColor a = D.pathColor b) :
    D.IsAncestor a b ∨ D.IsAncestor b a := by
  have hb := D.pathColor_heavyAncestor b
  rw [← he] at hb
  exact D.heavy_descendants_comparable (D.pathColor_heavyAncestor a) hb

/-- Every vertex between two occurrences of a color has that color. -/
theorem pathColor_interval {a b c : A} (hab : D.IsAncestor a b) (hbc : D.IsAncestor b c)
    (he : D.pathColor a = D.pathColor c) : D.pathColor b = D.pathColor c := by
  have ht := D.ancestor_trans (D.pathColor_ancestor a) hab
  rw [he] at ht
  exact (D.pathColor_eq_of_heavyAncestor
    (D.heavyAncestor_interval (D.pathColor_heavyAncestor c) ht hbc)).symm

noncomputable def segmentHeads (D : Thesis.RankedRoot A) (a : A) : List A :=
  if ha : a = D.root then [D.root] else
    if a = D.heavyChild (D.parent a) then D.segmentHeads (D.parent a)
      else D.segmentHeads (D.parent a) ++ [a]
termination_by D.rank a
decreasing_by all_goals exact D.parent_lt a ha

@[simp] theorem segmentHeads_root : D.segmentHeads D.root = [D.root] := by
  rw [segmentHeads]; simp

theorem segmentHeads_of_ne {a : A} (ha : a ≠ D.root) : D.segmentHeads a =
    if a = D.heavyChild (D.parent a) then D.segmentHeads (D.parent a)
      else D.segmentHeads (D.parent a) ++ [a] := by
  rw [segmentHeads, dif_neg ha]

theorem segmentHeads_length (a : A) : (D.segmentHeads a).length = D.lightDepth a + 1 := by
  have h : ∀ n, ∀ a, D.rank a = n → (D.segmentHeads a).length = D.lightDepth a + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases ha : a = D.root
      · subst a; simp
      · have hi := ih _ (by have := D.parent_lt a ha; omega) (D.parent a) rfl
        rw [D.segmentHeads_of_ne ha, D.lightDepth_of_ne ha]
        split_ifs <;> (try simp only [List.length_append, List.length_singleton]) <;> omega
  exact h _ a rfl

theorem segmentHead_ancestor {a c : A} (hc : c ∈ D.segmentHeads a) : D.IsAncestor c a := by
  have h : ∀ n, ∀ a, D.rank a = n → ∀ c, c ∈ D.segmentHeads a → D.IsAncestor c a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han c hc
      by_cases ha : a = D.root
      · subst a
        apply D.ancestor_root_iff.mpr
        simpa only [D.segmentHeads_root, List.mem_singleton] using hc
      · rw [D.segmentHeads_of_ne ha] at hc
        split_ifs at hc with hh
        · exact D.ancestor_trans (ih _ (by have := D.parent_lt a ha; omega) _ rfl c hc)
            (D.parent_ancestor ha)
        · rcases List.mem_append.mp hc with hc | hc
          · exact D.ancestor_trans (ih _ (by have := D.parent_lt a ha; omega) _ rfl c hc)
              (D.parent_ancestor ha)
          · have he : c = a := List.mem_singleton.mp hc
            subst c; exact .refl
  exact h _ a rfl c hc

theorem segmentHeads_nodup (a : A) : (D.segmentHeads a).Nodup := by
  have h : ∀ n, ∀ a, D.rank a = n → (D.segmentHeads a).Nodup := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases ha : a = D.root
      · subst a; simp
      · have hi := ih _ (by have := D.parent_lt a ha; omega) (D.parent a) rfl
        rw [D.segmentHeads_of_ne ha]
        split_ifs with hh
        · exact hi
        · apply List.Nodup.append hi (by simp)
          intro c hc hc'
          have he : c = a := List.mem_singleton.mp hc'
          subst c
          have hu := D.ancestor_rank_le (D.segmentHead_ancestor hc)
          have hl := D.parent_lt a ha
          omega
  exact h _ a rfl

theorem pathColor_mem_segmentHeads (a : A) : D.pathColor a ∈ D.segmentHeads a := by
  have h : ∀ n, ∀ a, D.rank a = n → D.pathColor a ∈ D.segmentHeads a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases ha : a = D.root
      · subst a; simp
      · have hi := ih _ (by have := D.parent_lt a ha; omega) (D.parent a) rfl
        rw [D.pathColor_of_ne ha, D.segmentHeads_of_ne ha]
        split_ifs with hh
        · exact hi
        · exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
  exact h _ a rfl

theorem segmentHead_color_fixed {a c : A} (hc : c ∈ D.segmentHeads a) : D.pathColor c = c := by
  have h : ∀ n, ∀ a, D.rank a = n → ∀ c, c ∈ D.segmentHeads a → D.pathColor c = c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han c hc
      by_cases ha : a = D.root
      · subst a
        have he : c = D.root := by simpa only [D.segmentHeads_root, List.mem_singleton] using hc
        subst c; exact D.pathColor_root
      · rw [D.segmentHeads_of_ne ha] at hc
        split_ifs at hc with hh
        · exact ih _ (by have := D.parent_lt a ha; omega) _ rfl c hc
        · rcases List.mem_append.mp hc with hc | hc
          · exact ih _ (by have := D.parent_lt a ha; omega) _ rfl c hc
          · have he : c = a := List.mem_singleton.mp hc
            subst c
            rw [D.pathColor_of_ne ha, if_neg hh]
  exact h _ a rfl c hc

theorem segmentHeads_parent_prefix {a : A} (ha : a ≠ D.root) :
    D.segmentHeads (D.parent a) <+: D.segmentHeads a := by
  rw [D.segmentHeads_of_ne ha]
  split_ifs
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem segmentHeads_ancestor_prefix {a b : A} (hab : D.IsAncestor a b) :
    D.segmentHeads a <+: D.segmentHeads b := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact List.prefix_refl _
  | @head b d hbd hda ih =>
    have hp := D.segmentHeads_parent_prefix hbd.1
    rw [hbd.2] at hp
    exact ih.trans hp

theorem segmentHeads_parent_subset {a : A} (ha : a ≠ D.root) :
    ∀ c ∈ D.segmentHeads (D.parent a), c ∈ D.segmentHeads a := by
  intro c hc
  rw [D.segmentHeads_of_ne ha]
  split_ifs
  · exact hc
  · exact List.mem_append.mpr (Or.inl hc)

theorem segmentHeads_ancestor_subset {a b : A} (hab : D.IsAncestor a b) :
    ∀ c ∈ D.segmentHeads a, c ∈ D.segmentHeads b := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ h => h
  | @head b d hbd hda ih =>
    intro c hc
    have hp := D.segmentHeads_parent_subset hbd.1 c
    rw [hbd.2] at hp
    exact hp (ih c hc)

theorem ancestor_color_mem_segmentHeads {a b : A} (hab : D.IsAncestor a b) :
    D.pathColor a ∈ D.segmentHeads b :=
  D.segmentHeads_ancestor_subset hab _ (D.pathColor_mem_segmentHeads a)

theorem segmentHeads_log_bound (a : A) :
    (D.segmentHeads a).length ≤ Nat.log 2 (Fintype.card A) + 1 := by
  rw [D.segmentHeads_length]
  exact Nat.add_le_add_right (D.lightDepth_le_log a) 1

/-- A used color class is a connected subtree contained in one ancestor chain. -/
theorem pathColor_class_connected (a : A) :
    (D.graph.induce {b | D.pathColor b = D.pathColor a}).Connected := by
  apply D.connected_of_parent_closed {b | D.pathColor b = D.pathColor a}
    (D.pathColor a) (D.pathColor_idempotent a)
  · intro b hb
    change D.pathColor b = D.pathColor a at hb
    simpa only [hb] using D.ancestor_rank_le (D.pathColor_ancestor b)
  · intro b hb hne
    change D.pathColor b = D.pathColor a at hb
    have hbr : b ≠ D.root := by
      intro he
      subst b
      rw [D.pathColor_root] at hb
      exact hne hb
    have hh : b = D.heavyChild (D.parent b) := by
      by_contra hh
      have he : D.pathColor b = b := by rw [D.pathColor_of_ne hbr, if_neg hh]
      exact hne (he.symm.trans hb)
    exact (D.pathColor_heavy_step ⟨⟨hbr, rfl⟩, hh⟩).symm.trans hb

theorem exists_ancestor_root_path (a : A) :
    ∃ p : D.graph.Walk D.root a, p.IsPath ∧ ∀ b ∈ p.support, D.IsAncestor b a := by
  have h : ∀ n, ∀ a, D.rank a = n →
      ∃ p : D.graph.Walk D.root a, p.IsPath ∧ ∀ b ∈ p.support, D.IsAncestor b a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases ha : a = D.root
      · subst a
        refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, ?_⟩
        intro b hb
        have he : b = D.root := by simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton] using hb
        subst b
        exact .refl
      · obtain ⟨p, hp, hpa⟩ := ih _ (by have := D.parent_lt a ha; omega) (D.parent a) rfl
        have hn : a ∉ p.support := by
          intro hmem
          have hu := D.ancestor_rank_le (hpa a hmem)
          have hl := D.parent_lt a ha
          omega
        have hadj : D.graph.Adj (D.parent a) a := Or.inr ⟨ha, rfl⟩
        refine ⟨p.concat hadj, hp.concat hn hadj, ?_⟩
        intro b hb
        rw [SimpleGraph.Walk.support_concat, List.mem_append] at hb
        rcases hb with hb | hb
        · exact D.ancestor_trans (hpa b hb) (D.parent_ancestor ha)
        · have he : b = a := List.mem_singleton.mp hb
          subst b; exact .refl
  exact h _ a rfl

theorem root_path_support_ancestor {a : A} (p : D.graph.Walk D.root a) (hp : p.IsPath)
    {b : A} (hb : b ∈ p.support) : D.IsAncestor b a := by
  obtain ⟨q, hq, hqa⟩ := D.exists_ancestor_root_path a
  have he : p = q := (D.isTree.existsUnique_path D.root a).unique hp hq
  exact hqa b (he ▸ hb)

theorem root_path_color_card_le {a : A} (p : D.graph.Walk D.root a) (hp : p.IsPath) :
    (p.support.toFinset.image D.pathColor).card ≤ Nat.log 2 (Fintype.card A) + 1 := by
  have hsub : p.support.toFinset.image D.pathColor ⊆ (D.segmentHeads a).toFinset := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (D.ancestor_color_mem_segmentHeads
      (D.root_path_support_ancestor p hp (List.mem_toFinset.mp hb)))
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le (D.segmentHeads a)).trans (D.segmentHeads_log_bound a))

end Thesis.RankedRoot

namespace Thesis

attribute [local instance] Classical.propDecidable

/-- Finite trees admit globally consistent monotone colors with a logarithmic
root-path budget. The segment list may retain an initial zero-length root color. -/
theorem finite_tree_monotone_decomposition {A : Type*} [Fintype A]
    {T : SimpleGraph A} (hT : T.IsTree) (r : A) :
    ∃ D : RankedRoot A, D.root = r ∧ D.graph = T ∧
      (∀ a, (D.segmentHeads a).Nodup ∧
        (D.segmentHeads a).length ≤ Nat.log 2 (Fintype.card A) + 1) ∧
      (∀ a b, D.pathColor a = D.pathColor b → D.IsAncestor a b ∨ D.IsAncestor b a) ∧
      (∀ a b c, D.IsAncestor a b → D.IsAncestor b c → D.pathColor a = D.pathColor c →
        D.pathColor b = D.pathColor c) ∧
      ∀ a (p : D.graph.Walk D.root a), p.IsPath →
        (p.support.toFinset.image D.pathColor).card ≤ Nat.log 2 (Fintype.card A) + 1 := by
  classical
  let D := treeRootData hT r
  exact ⟨D, rfl, treeRootData_graph hT r,
    fun a => ⟨D.segmentHeads_nodup a, D.segmentHeads_log_bound a⟩,
    fun _ _ he => D.sameColor_comparable he,
    fun _ _ _ hab hbc he => D.pathColor_interval hab hbc he,
    fun _ p hp => D.root_path_color_card_le p hp⟩

end Thesis
