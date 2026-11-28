import ThesisFormalization.NativeMetric

/-!
# Exact-size padding of connected graph metrics

Add new leaves at vertex zero. The original graph embeds isometrically, even
when it contains cycles; a retraction proves that no distances decrease.
-/

namespace Thesis

def paddingRetraction (m n : ℕ) (hm : 0 < m) (a : Fin n) : Fin m :=
  if ha : a.val < m then ⟨a.val, ha⟩ else ⟨0, hm⟩

@[simp] theorem paddingRetraction_cast (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (a : Fin m) :
    paddingRetraction m n hm (a.castLE hmn) = a := by
  apply Fin.ext
  simp [paddingRetraction, a.isLt]

def leafPaddedGraph {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (hm : 0 < m) :
    SimpleGraph (Fin n) where
  Adj a b :=
    (a.val < m ∧ b.val < m ∧
      G.Adj (paddingRetraction m n hm a) (paddingRetraction m n hm b)) ∨
    (a.val = 0 ∧ m ≤ b.val) ∨ (b.val = 0 ∧ m ≤ a.val)
  symm.symm _ _ h := by
    rcases h with ⟨ha, hb, h⟩ | h | h
    · exact Or.inl ⟨hb, ha, h.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless.irrefl a := by
    rintro (⟨_, _, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact G.ne_of_adj h rfl
    · omega
    · omega

def leafPaddingEmbedding {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) : G ↪g leafPaddedGraph G n hm where
  toFun a := a.castLE hmn
  inj' := by
    intro a b h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  map_rel_iff' := by
    intro a b
    change ((a.val < m ∧ b.val < m ∧ G.Adj _ _) ∨
      (a.val = 0 ∧ m ≤ b.val) ∨ (b.val = 0 ∧ m ≤ a.val)) ↔ G.Adj a b
    simp only [a.isLt, b.isLt, paddingRetraction_cast, true_and,
      not_le.mpr a.isLt, not_le.mpr b.isLt, and_false, or_false]
    change G.Adj (paddingRetraction m n hm (a.castLE hmn))
      (paddingRetraction m n hm (b.castLE hmn)) ↔ G.Adj a b
    simp only [paddingRetraction_cast]

theorem leafPaddedGraph_connected {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (n : ℕ) (hm : 0 < m) (hmn : m ≤ n) : (leafPaddedGraph G n hm).Connected := by
  let i := leafPaddingEmbedding G n hm hmn
  have hr (a : Fin n) : (leafPaddedGraph G n hm).Reachable a (i ⟨0, hm⟩) := by
    by_cases ha : a.val < m
    · have he : i ⟨a.val, ha⟩ = a := Fin.ext rfl
      exact he ▸ (hG (⟨a.val, ha⟩ : Fin m) ⟨0, hm⟩).map i.toHom
    · exact (show (leafPaddedGraph G n hm).Adj a (i ⟨0, hm⟩) from
        Or.inr (Or.inr ⟨rfl, by omega⟩)).reachable
  letI : Nonempty (Fin n) := ⟨⟨0, hm.trans_le hmn⟩⟩
  exact ⟨fun a b => (hr a).trans (hr b).symm⟩

theorem leafPadding_retraction_step {m : ℕ} (G : SimpleGraph (Fin m))
    (n : ℕ) (hm : 0 < m) {a b : Fin n} (h : (leafPaddedGraph G n hm).Adj a b) :
    G.Adj (paddingRetraction m n hm a) (paddingRetraction m n hm b) ∨
      paddingRetraction m n hm a = paddingRetraction m n hm b := by
  rcases h with ⟨_, _, h⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact Or.inl h
  · right
    apply Fin.ext
    simp [paddingRetraction, ha, hm, not_lt.mpr hb]
  · right
    apply Fin.ext
    simp [paddingRetraction, hb, hm, not_lt.mpr ha]

theorem leafPadding_retraction_walk {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (n : ℕ) (hm : 0 < m) {a b : Fin n} (p : (leafPaddedGraph G n hm).Walk a b) :
    G.dist (paddingRetraction m n hm a) (paddingRetraction m n hm b) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hstep : G.dist (paddingRetraction m n hm a) (paddingRetraction m n hm b) ≤ 1 := by
      rcases leafPadding_retraction_step G n hm h with h | h
      · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h).le
      · simp [h]
    have ht := hG.dist_triangle (u := paddingRetraction m n hm a)
      (v := paddingRetraction m n hm b) (w := paddingRetraction m n hm c)
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem leafPadding_dist_eq {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (a b : Fin m) :
    (leafPaddedGraph G n hm).dist (a.castLE hmn) (b.castLE hmn) = G.dist a b := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    have h := (leafPaddedGraph G n hm).dist_le (p.map (leafPaddingEmbedding G n hm hmn).toHom)
    rw [SimpleGraph.Walk.length_map, hp] at h
    change (leafPaddedGraph G n hm).dist (a.castLE hmn) (b.castLE hmn) ≤ G.dist a b at h
    exact h
  · obtain ⟨p, hp⟩ := (leafPaddedGraph_connected G hG n hm hmn).exists_walk_length_eq_dist
      (a.castLE hmn) (b.castLE hmn)
    simpa only [paddingRetraction_cast, hp] using leafPadding_retraction_walk G hG n hm p

theorem leafPadding_isometry {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    Isometry (fun x : GraphMetric G hG =>
      (⟨x.vertex.castLE hmn⟩ : GraphMetric (leafPaddedGraph G n hm)
        (leafPaddedGraph_connected G hG n hm hmn))) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  change ((leafPaddedGraph G n hm).dist (x.vertex.castLE hmn) (y.vertex.castLE hmn) : ℝ) =
    (G.dist x.vertex y.vertex : ℝ)
  exact_mod_cast leafPadding_dist_eq G hG n hm hmn x.vertex y.vertex

end Thesis
