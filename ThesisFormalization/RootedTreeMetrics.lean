import ThesisFormalization.NativeMetric

/-!
# Finite trees specified by decreasing parent indices

This supports complete binary heaps and padding by a pendant path.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

/-- Each nonroot vertex has exactly the specified parent. -/
def parentTree (n : ℕ) (p : Fin n → Fin n)
    (hp : ∀ i, i.val ≠ 0 → (p i).val < i.val) : SimpleGraph (Fin n) where
  Adj a b := (a.val ≠ 0 ∧ p a = b) ∨ (b.val ≠ 0 ∧ p b = a)
  symm.symm _ _ h := h.symm
  loopless.irrefl a := by
    rintro (⟨ha, he⟩ | ⟨ha, he⟩) <;> have h := hp a ha <;> rw [he] at h <;> omega

theorem parentTree_connected (n : ℕ) (hn : 0 < n) (p : Fin n → Fin n)
    (hp : ∀ i, i.val ≠ 0 → (p i).val < i.val) : (parentTree n p hp).Connected := by
  have hr : ∀ k, ∀ i : Fin n, i.val = k →
      (parentTree n p hp).Reachable i ⟨0, hn⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_cases hz : i.val = 0
      · have he : i = ⟨0, hn⟩ := Fin.ext hz
        subst i
        exact SimpleGraph.Reachable.refl _
      · exact (show (parentTree n p hp).Adj i (p i) from Or.inl ⟨hz, rfl⟩).reachable.trans
          (ih (p i).val (by simpa only [← hi] using hp i hz) (p i) rfl)
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun a b => (hr a.val a rfl).trans (hr b.val b rfl).symm⟩

/-- Counting at most one edge per nonroot vertex proves acyclicity. -/
theorem parentTree_isTree (n : ℕ) (hn : 0 < n) (p : Fin n → Fin n)
    (hp : ∀ i, i.val ≠ 0 → (p i).val < i.val) : (parentTree n p hp).IsTree := by
  classical
  let G := parentTree n p hp
  have hc := parentTree_connected n hn p hp
  have hE : G.edgeFinset =
      (Finset.univ.filter fun i : Fin n => i.val ≠ 0).image (fun i => s(i, p i)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      change ((a.val ≠ 0 ∧ p a = b) ∨ (b.val ≠ 0 ∧ p b = a)) ↔ _
      constructor
      · rintro (⟨ha, he⟩ | ⟨hb, he⟩)
        · exact ⟨a, ha, by rw [he]⟩
        · exact ⟨b, hb, by rw [he]; exact Sym2.eq_swap⟩
      · rintro ⟨i, hi, he⟩
        rcases Sym2.eq_iff.mp he with ⟨hia, hpb⟩ | ⟨hib, hpa⟩
        · exact Or.inl ⟨by simpa only [← hia] using hi,
            by simpa only [← hia] using hpb⟩
        · exact Or.inr ⟨by simpa only [← hib] using hi,
            by simpa only [← hib] using hpa⟩
  have hfilter : (Finset.univ.filter fun i : Fin n => i.val ≠ 0) =
      Finset.univ.erase ⟨0, hn⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h he => h (congrArg Fin.val he), fun h he => h (Fin.ext he)⟩
  have hupper : G.edgeFinset.card ≤ n - 1 := by
    rw [hE]
    exact (Finset.card_image_le).trans (by rw [hfilter]; simp)
  have hlower := hc.card_vert_le_card_edgeSet_add_one
  have he : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, G.edgeFinset_card]
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc, ?_⟩
  rw [he, Nat.card_fin] at hlower ⊢
  omega

/-- Binary parents below m; a single pendant path begins at the last heap leaf. -/
def heapTailParentIndex (m i : ℕ) : ℕ := if i < m then (i - 1) / 2 else i - 1

theorem heapTailParentIndex_le (m i : ℕ) : heapTailParentIndex m i ≤ i := by
  unfold heapTailParentIndex
  split <;> omega

theorem heapTailParentIndex_lt (m i : ℕ) (hi : i ≠ 0) : heapTailParentIndex m i < i := by
  unfold heapTailParentIndex
  split <;> omega

def heapTailParent (m n : ℕ) (i : Fin n) : Fin n :=
  ⟨heapTailParentIndex m i.val, (heapTailParentIndex_le m i.val).trans_lt i.isLt⟩

def heapTailTree (m n : ℕ) : SimpleGraph (Fin n) :=
  parentTree n (heapTailParent m n) (fun i hi => heapTailParentIndex_lt m i.val hi)

theorem heapTailTree_isTree (m n : ℕ) (hn : 0 < n) : (heapTailTree m n).IsTree :=
  parentTree_isTree n hn _ _

/-- Adjacency can be checked directly using natural-number labels. -/
theorem heapTailTree_adj (m n : ℕ) (a b : Fin n) :
    (heapTailTree m n).Adj a b ↔
      (a.val ≠ 0 ∧ heapTailParentIndex m a.val = b.val) ∨
      (b.val ≠ 0 ∧ heapTailParentIndex m b.val = a.val) := by
  simp only [heapTailTree, parentTree, heapTailParent, Fin.mk.injEq, Fin.ext_iff]

/-- The binary part has two children per vertex; the tail has at most one.
The attachment vertex is the last heap vertex, hence a leaf. -/
theorem heapTailTree_degree_le (m n : ℕ) (hm : 0 < m) (a : Fin n) :
    (heapTailTree m n).degree a ≤ 3 := by
  classical
  let G := heapTailTree m n
  let S := (G.neighborFinset a).image Fin.val
  have hcard : G.degree a = S.card := by
    exact (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  by_cases ha : a.val < m - 1
  · have hsub : S ⊆ {heapTailParentIndex m a.val, 2 * a.val + 1, 2 * a.val + 2} := by
      intro j hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have hb' := (heapTailTree_adj m n a b).mp ((G.mem_neighborFinset a b).mp hb)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb' with ⟨_, hb'⟩ | ⟨hb0, hb'⟩
      · exact Or.inl hb'.symm
      · unfold heapTailParentIndex at hb'
        split at hb' <;> omega
    exact (Finset.card_le_card hsub).trans (by
      have := Finset.card_insert_le (heapTailParentIndex m a.val)
        ({2 * a.val + 1, 2 * a.val + 2} : Finset ℕ)
      have := Finset.card_insert_le (2 * a.val + 1) ({2 * a.val + 2} : Finset ℕ)
      simp only [Finset.card_singleton] at *
      omega)
  · have hsub : S ⊆ {heapTailParentIndex m a.val, a.val + 1} := by
      intro j hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have hb' := (heapTailTree_adj m n a b).mp ((G.mem_neighborFinset a b).mp hb)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb' with ⟨_, hb'⟩ | ⟨hb0, hb'⟩
      · exact Or.inl hb'.symm
      · unfold heapTailParentIndex at hb'
        split at hb' <;> omega
    exact (Finset.card_le_card hsub).trans (by
      have := Finset.card_insert_le (heapTailParentIndex m a.val) ({a.val + 1} : Finset ℕ)
      simp only [Finset.card_singleton] at *
      omega)

theorem heapTailTree_maxDegree_le (m n : ℕ) (hm : 0 < m) :
    (heapTailTree m n).maxDegree ≤ 3 := by
  classical
  exact (heapTailTree m n).maxDegree_le_of_forall_degree_le 3
    (heapTailTree_degree_le m n hm)

/-- Any connected induced embedding into a tree preserves shortest-path metrics. -/
theorem treeEmbedding_isometry {A B : Type*} {G : SimpleGraph A} {T : SimpleGraph B}
    (hG : G.Connected) (hT : T.IsTree) (f : G ↪g T) :
    Isometry (fun x : GraphMetric G hG => (⟨f x.vertex⟩ : GraphMetric T hT.connected)) := by
  let φ := f.isoInduceRange
  have hc := φ.connected_iff.mp hG
  apply isometry_iff_dist_eq.mpr
  intro x y
  change (T.dist (f x.vertex) (f y.vertex) : ℝ) = (G.dist x.vertex y.vertex : ℝ)
  have he := (tree_induce_dist_eq hT (Set.range f) hc (φ x.vertex) (φ y.vertex)).symm
  exact_mod_cast he.trans (graphIso_dist_eq φ hG x.vertex y.vertex)

end Thesis
