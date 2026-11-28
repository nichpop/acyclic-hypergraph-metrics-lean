import ThesisFormalization.NativeMetric

/-! # Counting short-distance vertices in bounded-degree graphs

The recursively constructed walk ball contains every endpoint reached in at
most `r` steps and has cardinality at most `(d+1)^r` when all degrees are at
most `d`. No expansion hypothesis is needed for this counting estimate.
-/

namespace Thesis

variable {A : Type*} [Fintype A]
attribute [local instance] Classical.propDecidable

noncomputable def graphWalkBall (G : SimpleGraph A) (x : A) : ℕ → Finset A
  | 0 => {x}
  | r + 1 => insert x ((G.neighborFinset x).biUnion (fun y => graphWalkBall G y r))

theorem graphWalkBall_card_le (G : SimpleGraph A) (d : ℕ)
    (hd : ∀ x, G.degree x ≤ d) (r : ℕ) (x : A) :
    (graphWalkBall G x r).card ≤ (d + 1) ^ r := by
  classical
  induction r generalizing x with
  | zero => simp [graphWalkBall]
  | succ r ih =>
    have hpow : 1 ≤ (d + 1) ^ r := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ ((G.neighborFinset x).biUnion (fun y => graphWalkBall G y r)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (∑ y ∈ G.neighborFinset x, (graphWalkBall G y r).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _y ∈ G.neighborFinset x, (d + 1) ^ r) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun y _ => ih y)) 1
      _ = G.degree x * (d + 1) ^ r + 1 := by simp
      _ ≤ d * (d + 1) ^ r + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hd x)) 1
      _ ≤ (d + 1) ^ (r + 1) := by rw [pow_succ]; nlinarith

theorem walk_end_mem_graphWalkBall (G : SimpleGraph A) (r : ℕ) {x y : A}
    (p : G.Walk x y) (hp : p.length ≤ r) : y ∈ graphWalkBall G x r := by
  classical
  induction r generalizing x y with
  | zero =>
    have he : p.length = 0 := by omega
    have hxy := p.eq_of_length_eq_zero he
    simpa [graphWalkBall] using hxy.symm
  | succ r ih =>
    cases p with
    | nil => simp [graphWalkBall]
    | @cons x z y h p =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨z, (G.mem_neighborFinset x z).mpr h, ih p ?_⟩
      simpa only [SimpleGraph.Walk.length_cons, Nat.succ_le_succ_iff] using hp

theorem dist_le_mem_graphWalkBall (G : SimpleGraph A) (hG : G.Connected)
    (r : ℕ) (x y : A) (h : G.dist x y ≤ r) : y ∈ graphWalkBall G x r := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  exact walk_end_mem_graphWalkBall G r p (hp ▸ h)

theorem graph_short_distance_card_le (G : SimpleGraph A) (hG : G.Connected)
    (d : ℕ) (hd : ∀ x, G.degree x ≤ d) (r : ℕ) (x : A) :
    (Finset.univ.filter (fun y => G.dist x y ≤ r)).card ≤ (d + 1) ^ r := by
  apply (Finset.card_le_card (t := graphWalkBall G x r) ?_).trans (graphWalkBall_card_le G d hd r x)
  intro y hy
  exact dist_le_mem_graphWalkBall G hG r x y (Finset.mem_filter.mp hy).2

end Thesis
