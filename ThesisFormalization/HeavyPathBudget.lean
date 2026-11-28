import ThesisFormalization.RootedDescendants

/-! # Heavy children and the logarithmic light-edge budget -/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

noncomputable def children (p : A) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => D.IsChild a p)

@[simp] theorem mem_children (a p : A) : a ∈ D.children p ↔ D.IsChild a p := by
  classical
  simp [children]

/-- A largest child subtree; at a leaf the unused default is the leaf itself. -/
noncomputable def heavyChild (p : A) : A := by
  classical
  exact if h : (D.children p).Nonempty then
    Classical.choose ((D.children p).exists_max_image (fun a => (D.descendants a).card) h)
    else p

theorem heavyChild_spec {a p : A} (ha : D.IsChild a p) :
    D.IsChild (D.heavyChild p) p ∧
      ∀ b, D.IsChild b p → (D.descendants b).card ≤ (D.descendants (D.heavyChild p)).card := by
  classical
  have hn : (D.children p).Nonempty := ⟨a, (D.mem_children a p).mpr ha⟩
  have hs := Classical.choose_spec
    ((D.children p).exists_max_image (fun a => (D.descendants a).card) hn)
  simp only [heavyChild, dif_pos hn]
  exact ⟨(D.mem_children _ p).mp hs.1, fun b hb => hs.2 b ((D.mem_children b p).mpr hb)⟩

theorem light_child_half {a p : A} (ha : D.IsChild a p) (hne : a ≠ D.heavyChild p) :
    2 * (D.descendants a).card < (D.descendants p).card := by
  have hs := D.heavyChild_spec ha
  have hc := D.descendants_siblings_card ha hs.1 hne
  have hm := hs.2 a ha
  omega

noncomputable def lightDepth (D : Thesis.RankedRoot A) (a : A) : ℕ := by
  classical
  exact if ha : a = D.root then 0 else D.lightDepth (D.parent a) +
    if a = D.heavyChild (D.parent a) then 0 else 1
termination_by D.rank a
decreasing_by exact D.parent_lt a ha

@[simp] theorem lightDepth_root : D.lightDepth D.root = 0 := by
  rw [lightDepth]
  simp

theorem lightDepth_of_ne {a : A} (ha : a ≠ D.root) :
    D.lightDepth a = D.lightDepth (D.parent a) +
      if a = D.heavyChild (D.parent a) then 0 else 1 := by
  classical
  rw [lightDepth, dif_neg ha]

/-- Every light edge consumes a factor of two in the remaining subtree size. -/
theorem lightDepth_weight_bound (a : A) :
    2 ^ D.lightDepth a * (D.descendants a).card ≤ (D.descendants D.root).card := by
  classical
  have h : ∀ n, ∀ a, D.rank a = n →
      2 ^ D.lightDepth a * (D.descendants a).card ≤ (D.descendants D.root).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases ha : a = D.root
      · subst a; simp
      · have hp := D.parent_lt a ha
        have hi := ih _ (by omega) (D.parent a) rfl
        have hchild : D.IsChild a (D.parent a) := ⟨ha, rfl⟩
        rw [D.lightDepth_of_ne ha]
        split_ifs with hh
        · simp only [Nat.add_zero]
          exact (Nat.mul_le_mul_left _ (D.descendants_child_card_lt hchild).le).trans hi
        · have hl := D.light_child_half hchild hh
          calc
            2 ^ (D.lightDepth (D.parent a) + 1) * (D.descendants a).card =
                2 ^ D.lightDepth (D.parent a) * (2 * (D.descendants a).card) := by
                  rw [pow_succ, Nat.mul_assoc]
            _ ≤ 2 ^ D.lightDepth (D.parent a) * (D.descendants (D.parent a)).card :=
              Nat.mul_le_mul_left _ hl.le
            _ ≤ _ := hi
  exact h _ a rfl

theorem lightDepth_pow_le_card (a : A) : 2 ^ D.lightDepth a ≤ Fintype.card A := by
  have h := D.lightDepth_weight_bound a
  have hp := D.descendants_card_pos a
  have hm : 2 ^ D.lightDepth a ≤ 2 ^ D.lightDepth a * (D.descendants a).card := by
    exact Nat.le_mul_of_pos_right _ hp
  simpa only [D.descendants_root, Finset.card_univ] using hm.trans h

theorem lightDepth_le_log (a : A) : D.lightDepth a ≤ Nat.log 2 (Fintype.card A) := by
  have hn : Fintype.card A ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨D.root⟩)
  exact (Nat.le_log_iff_pow_le (by decide) hn).mpr (D.lightDepth_pow_le_card a)

end Thesis.RankedRoot
