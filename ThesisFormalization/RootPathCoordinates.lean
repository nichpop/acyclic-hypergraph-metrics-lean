import ThesisFormalization.MonotonePathColors

/-! # Root-path edge sets and globally indexed color lengths -/

namespace Thesis.RankedRoot

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] (D : Thesis.RankedRoot A)

/-- Nonroot vertices represent their incoming parent edges. -/
noncomputable def rootEdges (a : A) : Finset A :=
  Finset.univ.filter (fun b => b ≠ D.root ∧ D.IsAncestor b a)

@[simp] theorem mem_rootEdges (a b : A) : b ∈ D.rootEdges a ↔ b ≠ D.root ∧ D.IsAncestor b a := by
  simp [rootEdges]

@[simp] theorem rootEdges_root : D.rootEdges D.root = ∅ := by
  ext b
  simp [D.ancestor_root_iff]

theorem rootEdges_mono {a b : A} (h : D.IsAncestor a b) : D.rootEdges a ⊆ D.rootEdges b := by
  intro c hc
  obtain ⟨hcr, hca⟩ := (D.mem_rootEdges a c).mp hc
  exact (D.mem_rootEdges b c).mpr ⟨hcr, D.ancestor_trans hca h⟩

theorem rootEdges_parent {a : A} (ha : a ≠ D.root) :
    D.rootEdges a = insert a (D.rootEdges (D.parent a)) := by
  ext b
  simp only [D.mem_rootEdges, Finset.mem_insert]
  constructor
  · rintro ⟨hbr, hba⟩
    rcases D.ancestor_iff.mp hba with he | ⟨_, hp⟩
    · exact Or.inl he
    · exact Or.inr ⟨hbr, hp⟩
  · rintro (rfl | ⟨hbr, hp⟩)
    · exact ⟨ha, .refl⟩
    · exact ⟨hbr, D.ancestor_trans hp (D.parent_ancestor ha)⟩

theorem not_mem_rootEdges_parent {a : A} (ha : a ≠ D.root) : a ∉ D.rootEdges (D.parent a) := by
  intro hm
  have hu := D.ancestor_rank_le ((D.mem_rootEdges _ _).mp hm).2
  have hl := D.parent_lt a ha
  omega

noncomputable def rootDifference (a b : A) : Finset A :=
  (D.rootEdges a \ D.rootEdges b) ∪ (D.rootEdges b \ D.rootEdges a)

@[simp] theorem rootDifference_self (a : A) : D.rootDifference a a = ∅ := by
  simp [rootDifference]

theorem rootDifference_comm (a b : A) : D.rootDifference a b = D.rootDifference b a := by
  exact Finset.union_comm _ _

theorem rootDifference_triangle (a b c : A) :
    (D.rootDifference a c).card ≤ (D.rootDifference a b).card + (D.rootDifference b c).card := by
  have hsub : D.rootDifference a c ⊆ D.rootDifference a b ∪ D.rootDifference b c := by
    intro x hx
    simp only [rootDifference, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem rootDifference_parent {a b : A} (ha : a ≠ D.root) (hab : a ∉ D.rootEdges b) :
    D.rootDifference a b = insert a (D.rootDifference (D.parent a) b) := by
  have hpa := D.not_mem_rootEdges_parent ha
  rw [rootDifference, D.rootEdges_parent ha]
  ext c
  by_cases he : c = a
  · subst c
    simp [hab, hpa]
  · simp [rootDifference, he]

theorem rootDifference_parent_card {a b : A} (ha : a ≠ D.root) (hab : a ∉ D.rootEdges b) :
    (D.rootDifference a b).card = (D.rootDifference (D.parent a) b).card + 1 := by
  have hp := D.not_mem_rootEdges_parent ha
  rw [D.rootDifference_parent ha hab, Finset.card_insert_of_notMem]
  simp [rootDifference, hp, hab]

theorem rootDifference_adj {a b : A} (hab : D.graph.Adj a b) :
    (D.rootDifference a b).card = 1 := by
  rcases hab with ⟨ha, hp⟩ | ⟨hb, hp⟩
  · change D.parent a = b at hp
    subst b
    rw [D.rootDifference_parent_card ha (D.not_mem_rootEdges_parent ha)]
    simp
  · change D.parent b = a at hp
    subst a
    rw [D.rootDifference_comm]
    rw [D.rootDifference_parent_card hb (D.not_mem_rootEdges_parent hb)]
    simp

theorem rootDifference_card_le_walk {a b : A} (p : D.graph.Walk a b) :
    (D.rootDifference a b).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have ht := D.rootDifference_triangle a b c
    rw [D.rootDifference_adj hab] at ht
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_comm] using
      ht.trans (Nat.add_le_add_left ih 1)

theorem dist_le_rootDifference_card (a b : A) :
    D.graph.dist a b ≤ (D.rootDifference a b).card := by
  have h : ∀ n, ∀ a b, D.rank a + D.rank b = n →
      D.graph.dist a b ≤ (D.rootDifference a b).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b habn
      by_cases he : a = b
      · subst b; simp
      have horient (a b : A) (hne : a ≠ b) (hba : D.rank b ≤ D.rank a)
          (hn : D.rank a + D.rank b = n) : D.graph.dist a b ≤ (D.rootDifference a b).card := by
        have har : a ≠ D.root := by
          intro he
          have hbr : b ≠ D.root := fun hb => hne (he.trans hb.symm)
          have hl := D.rank_root_lt hbr
          rw [he] at hba
          omega
        have han : a ∉ D.rootEdges b := by
          intro hm
          have hl := D.ancestor_rank_lt ((D.mem_rootEdges _ _).mp hm).2 hne
          omega
        have hp := D.parent_lt a har
        have hi := ih _ (by omega) (D.parent a) b rfl
        have hadj : D.graph.Adj a (D.parent a) := Or.inl ⟨har, rfl⟩
        have ht := D.connected.dist_triangle (u := a) (v := D.parent a) (w := b)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht
        rw [D.rootDifference_parent_card har han]
        omega
      rcases le_total (D.rank b) (D.rank a) with hh | hh
      · exact horient a b he hh habn
      · rw [SimpleGraph.dist_comm, D.rootDifference_comm]
        exact horient b a (Ne.symm he) hh (by omega)
  exact h _ a b rfl

theorem dist_eq_rootDifference_card (a b : A) :
    D.graph.dist a b = (D.rootDifference a b).card := by
  apply le_antisymm (D.dist_le_rootDifference_card a b)
  obtain ⟨p, hp⟩ := D.connected.exists_walk_length_eq_dist a b
  simpa only [hp] using D.rootDifference_card_le_walk p

noncomputable def commonAncestors (a b : A) : Finset A :=
  Finset.univ.filter (fun c => D.IsAncestor c a ∧ D.IsAncestor c b)

@[simp] theorem mem_commonAncestors (a b c : A) : c ∈ D.commonAncestors a b ↔
    D.IsAncestor c a ∧ D.IsAncestor c b := by simp [commonAncestors]

theorem commonAncestors_nonempty (a b : A) : (D.commonAncestors a b).Nonempty :=
  ⟨D.root, (D.mem_commonAncestors _ _ _).mpr ⟨D.root_ancestor _, D.root_ancestor _⟩⟩

noncomputable def commonAncestor (a b : A) : A :=
  Classical.choose ((D.commonAncestors a b).exists_max_image D.rank (D.commonAncestors_nonempty a b))

theorem commonAncestor_spec (a b : A) : D.IsAncestor (D.commonAncestor a b) a ∧
    D.IsAncestor (D.commonAncestor a b) b ∧
    ∀ c, D.IsAncestor c a → D.IsAncestor c b → D.IsAncestor c (D.commonAncestor a b) := by
  have hs := Classical.choose_spec
    ((D.commonAncestors a b).exists_max_image D.rank (D.commonAncestors_nonempty a b))
  have hm := (D.mem_commonAncestors _ _ _).mp hs.1
  refine ⟨hm.1, hm.2, ?_⟩
  intro c hca hcb
  have hr := hs.2 c ((D.mem_commonAncestors _ _ _).mpr ⟨hca, hcb⟩)
  rcases D.ancestors_comparable hca hm.1 with hc | hc
  · exact hc
  · by_cases he : c = D.commonAncestor a b
    · subst c; exact .refl
    · have hl := D.ancestor_rank_lt hc (Ne.symm he)
      omega

noncomputable def colorEdges (c a : A) : Finset A :=
  (D.rootEdges a).filter (fun b => D.pathColor b = c)

theorem commonAncestor_comm (a b : A) : D.commonAncestor a b = D.commonAncestor b a := by
  have hab := D.commonAncestor_spec a b
  have hba := D.commonAncestor_spec b a
  exact D.ancestor_antisymm (hba.2.2 _ hab.2.1 hab.1) (hab.2.2 _ hba.2.1 hba.1)

noncomputable def colorLength (c a : A) : ℝ := (D.colorEdges c a).card

theorem colorLength_nonneg (c a : A) : 0 ≤ D.colorLength c a := Nat.cast_nonneg _

theorem colorLength_eq_zero_of_not_head {c a : A} (hc : c ∉ D.segmentHeads a) :
    D.colorLength c a = 0 := by
  have he : D.colorEdges c a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb, hbc⟩ := Finset.mem_filter.mp hb
    have hm := D.ancestor_color_mem_segmentHeads ((D.mem_rootEdges _ _).mp hb).2
    exact hc (hbc ▸ hm)
  simp [colorLength, he]

theorem colorEdges_nested (c a b : A) : D.colorEdges c a ⊆ D.colorEdges c b ∨
    D.colorEdges c b ⊆ D.colorEdges c a := by
  by_cases hab : D.colorEdges c a ⊆ D.colorEdges c b
  · exact Or.inl hab
  · right
    obtain ⟨x, hx, hxb⟩ := Finset.not_subset.mp hab
    intro y hy
    obtain ⟨hxa, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyb, hyc⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxr, hxanc⟩ := (D.mem_rootEdges _ _).mp hxa
    obtain ⟨hyr, hyanc⟩ := (D.mem_rootEdges _ _).mp hyb
    rcases D.sameColor_comparable (hxc.trans hyc.symm) with hxy | hyx
    · exact (hxb (Finset.mem_filter.mpr
        ⟨(D.mem_rootEdges _ _).mpr ⟨hxr, D.ancestor_trans hxy hyanc⟩, hxc⟩)).elim
    · exact Finset.mem_filter.mpr
        ⟨(D.mem_rootEdges _ _).mpr ⟨hyr, D.ancestor_trans hyx hxanc⟩, hyc⟩

theorem colorDifference_card (c a b : A) :
    |D.colorLength c a - D.colorLength c b| =
      (((D.rootDifference a b).filter (fun x => D.pathColor x = c)).card : ℝ) := by
  have hf : (D.rootDifference a b).filter (fun x => D.pathColor x = c) =
      (D.colorEdges c a \ D.colorEdges c b) ∪ (D.colorEdges c b \ D.colorEdges c a) := by
    ext x
    simp only [rootDifference, colorEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hf]
  have horient (s t : Finset A) (hst : s ⊆ t) :
      |(s.card : ℝ) - t.card| = (((s \ t) ∪ (t \ s)).card : ℝ) := by
    have hc := Finset.card_le_card hst
    have hsd : s \ t = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hst
    rw [hsd, Finset.empty_union, Finset.card_sdiff_of_subset hst, Nat.cast_sub hc,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hc))]
    ring
  rcases D.colorEdges_nested c a b with hab | hba
  · exact horient _ _ hab
  · rw [abs_sub_comm, Finset.union_comm]
    exact horient _ _ hba

theorem dist_eq_colorLength_sum (a b : A) :
    (D.graph.dist a b : ℝ) = ∑ c, |D.colorLength c a - D.colorLength c b| := by
  have hf : (∑ c, ((D.rootDifference a b).filter (fun x => D.pathColor x = c)).card) =
      (D.rootDifference a b).card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (D.rootDifference a b) Finset.univ D.pathColor
  rw [D.dist_eq_rootDifference_card]
  calc
    ((D.rootDifference a b).card : ℝ) =
        ∑ c, (((D.rootDifference a b).filter (fun x => D.pathColor x = c)).card : ℝ) := by
          exact_mod_cast hf.symm
    _ = _ := Finset.sum_congr rfl (fun c _ => (D.colorDifference_card c a b).symm)

noncomputable def colorHeads (a : A) : Finset A := (D.segmentHeads a).toFinset

@[simp] theorem mem_colorHeads (a c : A) : c ∈ D.colorHeads a ↔ c ∈ D.segmentHeads a := by
  simp [colorHeads]

theorem head_rank_injective {a c d : A} (hc : c ∈ D.colorHeads a)
    (hd : d ∈ D.colorHeads a) (he : D.rank c = D.rank d) : c = d := by
  have hca := D.segmentHead_ancestor ((D.mem_colorHeads a c).mp hc)
  have hda := D.segmentHead_ancestor ((D.mem_colorHeads a d).mp hd)
  by_contra hne
  rcases D.ancestors_comparable hca hda with hcd | hdc
  · have hlt := D.ancestor_rank_lt hcd hne; omega
  · have hlt := D.ancestor_rank_lt hdc (Ne.symm hne); omega

theorem fixed_ancestor_rank_le_top {c a : A} (hc : D.IsAncestor c a) (hfix : D.pathColor c = c) :
    D.rank c ≤ D.rank (D.pathColor a) := by
  rcases D.ancestors_comparable hc (D.pathColor_ancestor a) with hct | htc
  · exact D.ancestor_rank_le hct
  · have he := D.pathColor_interval htc hc (D.pathColor_idempotent a)
    rw [hfix] at he
    exact he ▸ le_refl _

theorem common_head_rank_le_top {a b c : A} (hca : c ∈ D.colorHeads a)
    (hcb : c ∈ D.colorHeads b) : D.rank c ≤ D.rank (D.pathColor (D.commonAncestor a b)) := by
  have hs := D.commonAncestor_spec a b
  exact D.fixed_ancestor_rank_le_top
    (hs.2.2 c (D.segmentHead_ancestor ((D.mem_colorHeads a c).mp hca))
      (D.segmentHead_ancestor ((D.mem_colorHeads b c).mp hcb)))
    (D.segmentHead_color_fixed ((D.mem_colorHeads a c).mp hca))

theorem colorEdges_mono {a b : A} (hab : D.IsAncestor a b) (c : A) :
    D.colorEdges c a ⊆ D.colorEdges c b := by
  intro x hx
  obtain ⟨hx, hcol⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨D.rootEdges_mono hab hx, hcol⟩

theorem common_head_colorEdges_eq {a b c : A} (hca : c ∈ D.colorHeads a)
    (hcb : c ∈ D.colorHeads b) (hne : c ≠ D.pathColor (D.commonAncestor a b)) :
    D.colorEdges c a = D.colorEdges c b := by
  let z := D.commonAncestor a b
  have hs := D.commonAncestor_spec a b
  have hcz : D.IsAncestor c z := hs.2.2 c
    (D.segmentHead_ancestor ((D.mem_colorHeads a c).mp hca))
    (D.segmentHead_ancestor ((D.mem_colorHeads b c).mp hcb))
  have hfix := D.segmentHead_color_fixed ((D.mem_colorHeads a c).mp hca)
  have heq (u : A) (hzu : D.IsAncestor z u) : D.colorEdges c u = D.colorEdges c z := by
    apply Finset.Subset.antisymm ?_ (D.colorEdges_mono hzu c)
    intro x hx
    obtain ⟨hx, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxr, hxu⟩ := (D.mem_rootEdges _ _).mp hx
    have hxz : D.IsAncestor x z := by
      rcases D.ancestors_comparable hxu hzu with hxz | hzx
      · exact hxz
      · have he := D.pathColor_interval hcz hzx (hfix.trans hxc.symm)
        rw [hxc] at he
        exact (hne he.symm).elim
    exact Finset.mem_filter.mpr ⟨(D.mem_rootEdges _ _).mpr ⟨hxr, hxz⟩, hxc⟩
  exact (heq a hs.1).trans (heq b hs.2.1).symm

noncomputable def privateHeads (a b : A) : Finset A := D.colorHeads a \ D.colorHeads b

noncomputable def privateLength (a b : A) : ℝ := ∑ c ∈ D.privateHeads a b, D.colorLength c a

theorem privateLength_nonneg (a b : A) : 0 ≤ D.privateLength a b :=
  Finset.sum_nonneg (fun c _ => D.colorLength_nonneg c a)

theorem dist_le_shared_private_lengths (a b : A) :
    (D.graph.dist a b : ℝ) ≤
      |D.colorLength (D.pathColor (D.commonAncestor a b)) a -
        D.colorLength (D.pathColor (D.commonAncestor a b)) b| +
        D.privateLength a b + D.privateLength b a := by
  let c₀ := D.pathColor (D.commonAncestor a b)
  have hpoint (c : A) : |D.colorLength c a - D.colorLength c b| ≤
      (if c = c₀ then |D.colorLength c₀ a - D.colorLength c₀ b| else 0) +
      (if c ∈ D.privateHeads a b then D.colorLength c a else 0) +
      (if c ∈ D.privateHeads b a then D.colorLength c b else 0) := by
    by_cases he : c = c₀
    · subst c
      rw [if_pos rfl]
      split_ifs <;> linarith [D.colorLength_nonneg c₀ a, D.colorLength_nonneg c₀ b]
    · rw [if_neg he]
      by_cases hca : c ∈ D.colorHeads a <;> by_cases hcb : c ∈ D.colorHeads b
      · have hlen : D.colorLength c a = D.colorLength c b := by
          unfold colorLength
          rw [D.common_head_colorEdges_eq hca hcb he]
        simp [privateHeads, hca, hcb, hlen]
      · have hz := D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using hcb)
        simp [privateHeads, hca, hcb, hz, abs_of_nonneg (D.colorLength_nonneg c a)]
      · have hz := D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using hca)
        simp [privateHeads, hca, hcb, hz, abs_of_nonneg (D.colorLength_nonneg c b)]
      · have hza := D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using hca)
        have hzb := D.colorLength_eq_zero_of_not_head (by simpa only [D.mem_colorHeads] using hcb)
        simp [privateHeads, hca, hcb, hza, hzb]
  rw [D.dist_eq_colorLength_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpoint c)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_mem_eq, privateLength] using h

end Thesis.RankedRoot
