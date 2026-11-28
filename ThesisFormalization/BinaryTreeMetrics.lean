import ThesisFormalization.RootedTreeMetrics
import ThesisFormalization.NativeUpperBounds

/-!
# Complete binary trees and exact-size pendant-path padding

Heap labels 0,...,2^(h+1)-2 encode the complete binary tree of depth h.
The lower-bound transfer takes only the classical binary-tree input C4.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

def binaryTreeSize (h : ℕ) : ℕ := 2 ^ (h + 1) - 1

@[simp] theorem binaryTreeSize_zero : binaryTreeSize 0 = 1 := by norm_num [binaryTreeSize]

theorem binaryTreeSize_pos (h : ℕ) : 0 < binaryTreeSize h := by
  have hp : 1 < 2 ^ (h + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  unfold binaryTreeSize
  omega

theorem binaryTreeSize_succ (h : ℕ) :
    binaryTreeSize (h + 1) = 2 * binaryTreeSize h + 1 := by
  unfold binaryTreeSize
  rw [pow_succ]
  have hp : 0 < 2 ^ (h + 1) := by positivity
  omega

theorem binaryTreeSize_ge (h : ℕ) : h + 1 ≤ binaryTreeSize h := by
  induction h with
  | zero => simp
  | succ h ih => rw [binaryTreeSize_succ]; omega

theorem binaryTreeSize_strictMono : StrictMono binaryTreeSize := by
  apply strictMono_nat_of_lt_succ
  intro h
  rw [binaryTreeSize_succ]
  have := binaryTreeSize_pos h
  omega

/-- The complete binary tree, using the standard breadth-first heap indexing. -/
def binaryTree (h : ℕ) : SimpleGraph (Fin (binaryTreeSize h)) :=
  heapTailTree (binaryTreeSize h) (binaryTreeSize h)

theorem binaryTree_isTree (h : ℕ) : (binaryTree h).IsTree :=
  heapTailTree_isTree _ _ (binaryTreeSize_pos h)

@[simp] theorem binaryTree_card (h : ℕ) :
    Nat.card (Fin (binaryTreeSize h)) = 2 ^ (h + 1) - 1 := by simp [binaryTreeSize]

/-- The two children of a heap label are exactly 2*i+1 and 2*i+2. -/
theorem binaryTree_adj (h : ℕ) (a b : Fin (binaryTreeSize h)) :
    (binaryTree h).Adj a b ↔
      (b.val = 2 * a.val + 1 ∨ b.val = 2 * a.val + 2) ∨
      (a.val = 2 * b.val + 1 ∨ a.val = 2 * b.val + 2) := by
  rw [binaryTree, heapTailTree_adj]
  simp only [heapTailParentIndex, if_pos a.isLt, if_pos b.isLt]
  omega

theorem binaryTree_degree_le (h : ℕ) (a : Fin (binaryTreeSize h)) :
    (binaryTree h).degree a ≤ 3 :=
  heapTailTree_degree_le _ _ (binaryTreeSize_pos h) a

theorem binaryTree_maxDegree_le (h : ℕ) : (binaryTree h).maxDegree ≤ 3 :=
  heapTailTree_maxDegree_le _ _ (binaryTreeSize_pos h)

/-- A canonical leaf, including the single root when h=0. -/
def binaryTreeLast (h : ℕ) : Fin (binaryTreeSize h) :=
  ⟨binaryTreeSize h - 1, by have := binaryTreeSize_pos h; omega⟩

theorem binaryTreeLast_degree_le_one (h : ℕ) :
    (binaryTree h).degree (binaryTreeLast h) ≤ 1 := by
  classical
  let a := binaryTreeLast h
  let S := ((binaryTree h).neighborFinset a).image Fin.val
  have hcard : (binaryTree h).degree a = S.card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard]
  have hsub : S ⊆ {heapTailParentIndex (binaryTreeSize h) a.val} := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    have hb' := (heapTailTree_adj _ _ a b).mp
      (((binaryTree h).mem_neighborFinset a b).mp hb)
    have hb_lt := b.isLt
    have hpos := binaryTreeSize_pos h
    apply Finset.mem_singleton.mpr
    change b.val = heapTailParentIndex (binaryTreeSize h) a.val
    rcases hb' with ⟨_, hb'⟩ | ⟨hb0, hb'⟩
    · exact hb'.symm
    · simp only [heapTailParentIndex, if_pos b.isLt] at hb'
      change (b.val - 1) / 2 = binaryTreeSize h - 1 at hb'
      omega
  simpa using Finset.card_le_card hsub

/-- The initial m labels induce exactly the same heap in every longer padding. -/
def heapPrefixEmbedding (m n : ℕ) (hmn : m ≤ n) :
    heapTailTree m m ↪g heapTailTree m n where
  toFun a := a.castLE hmn
  inj' := by
    intro a b he
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) he
  map_rel_iff' := by
    intro a b
    rw [heapTailTree_adj, heapTailTree_adj]
    rfl

/-- There is exactly one edge joining the heap to the added path. -/
theorem heapTailTree_cross_adj (m n : ℕ) (hm : 0 < m) (a b : Fin n)
    (ha : a.val < m) (hb : m ≤ b.val) :
    (heapTailTree m n).Adj a b ↔ a.val + 1 = m ∧ b.val = m := by
  rw [heapTailTree_adj]
  have hp := heapTailParentIndex_le m a.val
  simp only [heapTailParentIndex, if_pos ha, if_neg (not_lt.mpr hb)]
  unfold heapTailParentIndex at hp
  simp only [if_pos ha] at hp
  omega

/-- The vertices beyond the heap form the ordinary consecutive-label path. -/
theorem heapTailTree_tail_adj (m n : ℕ) (hm : 0 < m) (a b : Fin n)
    (ha : m ≤ a.val) (hb : m ≤ b.val) :
    (heapTailTree m n).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  rw [heapTailTree_adj]
  simp only [heapTailParentIndex, if_neg (not_lt.mpr ha), if_neg (not_lt.mpr hb)]
  omega

/-- Largest complete binary depth fitting into n vertices. -/
def paddedDepth (n : ℕ) : ℕ := Nat.findGreatest (fun h => binaryTreeSize h ≤ n) n

theorem paddedDepth_size_le (n : ℕ) (hn : 0 < n) : binaryTreeSize (paddedDepth n) ≤ n :=
  Nat.findGreatest_spec (P := fun h => binaryTreeSize h ≤ n) (m := 0)
    (show 0 ≤ n by omega) (by simpa using (show 1 ≤ n by omega))

theorem paddedDepth_ge_of_size_le (h n : ℕ) (hsize : binaryTreeSize h ≤ n) :
    h ≤ paddedDepth n :=
  Nat.le_findGreatest (by have := binaryTreeSize_ge h; omega) hsize

theorem paddedDepth_next_size_gt (n : ℕ) : n < binaryTreeSize (paddedDepth n + 1) := by
  by_contra h
  have he := paddedDepth_ge_of_size_le (paddedDepth n + 1) n (by omega)
  omega

theorem paddedDepth_size_comparison (n : ℕ) (hn : 0 < n) :
    binaryTreeSize (paddedDepth n) ≤ n ∧ n ≤ 2 * binaryTreeSize (paddedDepth n) := by
  have hi := paddedDepth_next_size_gt n
  rw [binaryTreeSize_succ] at hi
  exact ⟨paddedDepth_size_le n hn, by omega⟩

theorem paddedDepth_pow_bound (n : ℕ) : n < 2 ^ (paddedDepth n + 2) := by
  have hi := paddedDepth_next_size_gt n
  unfold binaryTreeSize at hi
  have hi' : n < 2 ^ (paddedDepth n + 2) - 1 := by
    simpa only [Nat.add_assoc] using hi
  exact hi'.trans_le (Nat.sub_le _ _)

@[simp] theorem paddedDepth_binaryTreeSize (h : ℕ) : paddedDepth (binaryTreeSize h) = h := by
  have hl := paddedDepth_ge_of_size_le h (binaryTreeSize h) le_rfl
  have hu := paddedDepth_size_le (binaryTreeSize h) (binaryTreeSize_pos h)
  apply Nat.le_antisymm _ hl
  by_contra hnot
  have hh : h < paddedDepth (binaryTreeSize h) := by omega
  exact (binaryTreeSize_strictMono hh).not_ge hu

/-- Q_n: preserve the complete binary heap and add n-N_h consecutive path vertices. -/
def paddedTree (n : ℕ) : SimpleGraph (Fin n) :=
  heapTailTree (binaryTreeSize (paddedDepth n)) n

theorem paddedTree_isTree (n : ℕ) (hn : 0 < n) : (paddedTree n).IsTree :=
  heapTailTree_isTree _ _ hn

@[simp] theorem paddedTree_card (n : ℕ) : Nat.card (Fin n) = n := Nat.card_fin n

theorem paddedTree_maxDegree_le (n : ℕ) : (paddedTree n).maxDegree ≤ 3 :=
  heapTailTree_maxDegree_le _ _ (binaryTreeSize_pos _)

@[simp] theorem paddedTree_no_padding (h : ℕ) :
    paddedTree (binaryTreeSize h) = binaryTree h := by
  simp only [paddedTree, paddedDepth_binaryTreeSize, binaryTree]

def binaryTree_paddedEmbedding (n : ℕ) (hn : 0 < n) :
    binaryTree (paddedDepth n) ↪g paddedTree n :=
  heapPrefixEmbedding _ n (paddedDepth_size_le n hn)

theorem binaryTree_padded_isometry (n : ℕ) (hn : 0 < n) :
    Isometry (fun x : GraphMetric (binaryTree (paddedDepth n))
        (binaryTree_isTree _).connected =>
      (⟨binaryTree_paddedEmbedding n hn x.vertex⟩ :
        GraphMetric (paddedTree n) (paddedTree_isTree n hn).connected)) :=
  treeEmbedding_isometry (binaryTree_isTree _).connected (paddedTree_isTree n hn)
    (binaryTree_paddedEmbedding n hn)

theorem binaryTree_distortion_le_padded (n : ℕ) (hn : 0 < n) :
    euclideanDistortion (GraphMetric (binaryTree (paddedDepth n))
        (binaryTree_isTree _).connected) ≤
      euclideanDistortion (GraphMetric (paddedTree n) (paddedTree_isTree n hn).connected) :=
  euclideanDistortion_mono_isometry _ (binaryTree_padded_isometry n hn)

end Thesis
