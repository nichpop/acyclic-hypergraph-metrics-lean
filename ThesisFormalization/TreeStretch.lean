import Mathlib
import ThesisFormalization.JoinTreeComponents

/-!
# Exact trace-diameter/stretch identity (Theorem 3.4)

Finite suprema of natural numbers give empty maxima the value zero. Trace
enumeration uses the finite vertex support rather than the ambient vertex type.
-/

namespace Thesis

attribute [local instance] Classical.propDecidable

/-- Ordered endpoint pairs of graph edges; ordering does not change the maximum. -/
noncomputable def stretchPairs {A : Type*} [Finite A] (G : SimpleGraph A) :
    Finset (A × A) := by
  classical
  letI := Fintype.ofFinite A
  exact Finset.univ.filter fun p => G.Adj p.1 p.2

@[simp] theorem mem_stretchPairs {A : Type*} [Finite A] (G : SimpleGraph A)
    (p : A × A) : p ∈ stretchPairs G ↔ G.Adj p.1 p.2 := by simp [stretchPairs]

/-- Maximum T-distance over G-edges, with empty maximum zero. -/
noncomputable def edgeStretch {A : Type*} [Finite A] (T G : SimpleGraph A) : ℕ :=
  (stretchPairs G).sup fun p => T.dist p.1 p.2

/-- Every edge distance is bounded by the stretch maximum. -/
theorem dist_le_edgeStretch {A : Type*} [Finite A] (T G : SimpleGraph A)
    {u v : A} (h : G.Adj u v) : T.dist u v ≤ edgeStretch T G := by
  exact Finset.le_sup (f := fun p : A × A => T.dist p.1 p.2) (b := (u, v))
    ((mem_stretchPairs G (u, v)).mpr h)

/-- Replacing each edge of a walk bounds its endpoint distance. -/
theorem walk_dist_le_mul_length {A : Type*} {G T : SimpleGraph A}
    (hT : T.Connected) (k : ℕ) (hk : ∀ u v, G.Adj u v → T.dist u v ≤ k)
    {u v : A} (p : G.Walk u v) : T.dist u v ≤ k * p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
      calc
        T.dist u w ≤ T.dist u v + T.dist v w := hT.dist_triangle
        _ ≤ k + k * p.length := Nat.add_le_add (hk u v h) ih
        _ = k * (p.cons h).length := by simp [Nat.mul_add, Nat.add_comm]

/-- The general spanning-subgraph inequality; in particular, it applies to trees. -/
theorem spanning_dist_bounds {A : Type*} [Finite A] {G T : SimpleGraph A}
    (hG : G.Connected) (hT : T.Connected) (hle : T ≤ G) (u v : A) :
    G.dist u v ≤ T.dist u v ∧ T.dist u v ≤ edgeStretch T G * G.dist u v := by
  refine ⟨(hT u v).dist_anti hle, ?_⟩
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have h := walk_dist_le_mul_length hT (edgeStretch T G)
    (fun _ _ h => dist_le_edgeStretch T G h) p
  simpa only [hp] using h

variable {V : Type*} [DecidableEq V]
variable {H : FiniteHypergraph V} {J : SimpleGraph H.edges}

/-- The finite ground-vertex support of a hypergraph. -/
def hypergraphSupport (H : FiniteHypergraph V) : Finset V := H.edges.biUnion id

/-- Diameter of a trace in the ambient join graph, with empty maximum zero. -/
noncomputable def traceDiameter (J : SimpleGraph H.edges) (S : Finset V) : ℕ :=
  ((trace H S).product (trace H S)).sup fun p => J.dist p.1 p.2

/-- Nontrivial s-traces contained in a specified native component. -/
noncomputable def admissibleTraces (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : Finset (Finset V) :=
  ((hypergraphSupport H).powersetCard s).filter fun S =>
    2 ≤ (trace H S).card ∧ ∀ e ∈ trace H S, e ∈ C.supp

/-- The paper's D_s(C,J), with empty maximum zero. -/
noncomputable def traceDiameterMax (J : SimpleGraph H.edges) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) : ℕ :=
  (admissibleTraces H s C).sup (traceDiameter J)

@[simp] theorem mem_admissibleTraces (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (S : Finset V) :
    S ∈ admissibleTraces H s C ↔ S ⊆ hypergraphSupport H ∧ S.card = s ∧
      2 ≤ (trace H S).card ∧ ∀ e ∈ trace H S, e ∈ C.supp := by
  simp [admissibleTraces, Finset.mem_powersetCard, and_assoc]

/-- Every set with a nonempty trace lies in the finite vertex support. -/
theorem trace_nonempty_subset_support (H : FiniteHypergraph V) (S : Finset V)
    (hn : (trace H S).Nonempty) : S ⊆ hypergraphSupport H := by
  obtain ⟨e, he⟩ := hn
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨e.val, e.property, (mem_trace H S e).mp he hx⟩

/-- Finite-support enumeration captures exactly the paper's qualifying traces. -/
theorem mem_admissibleTraces_iff (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (S : Finset V) :
    S ∈ admissibleTraces H s C ↔ S.card = s ∧ 2 ≤ (trace H S).card ∧
      ∀ e ∈ trace H S, e ∈ C.supp := by
  rw [mem_admissibleTraces]
  constructor
  · exact fun h => h.2
  · intro h
    have hn : 0 < (trace H S).card := by omega
    exact ⟨trace_nonempty_subset_support H S (Finset.card_pos.mp hn), h⟩

/-- A particular pair of trace vertices is bounded by the trace diameter. -/
theorem dist_le_traceDiameter (J : SimpleGraph H.edges) (S : Finset V)
    {e f : H.edges} (he : e ∈ trace H S) (hf : f ∈ trace H S) :
    J.dist e f ≤ traceDiameter J S := by
  exact Finset.le_sup (f := fun p : H.edges × H.edges => J.dist p.1 p.2)
    (b := (e, f)) (Finset.mem_product.mpr ⟨he, hf⟩)

/-- A pairwise distance bound bounds the whole trace diameter. -/
theorem traceDiameter_le (J : SimpleGraph H.edges) (S : Finset V) (k : ℕ)
    (hk : ∀ e ∈ trace H S, ∀ f ∈ trace H S, J.dist e f ≤ k) :
    traceDiameter J S ≤ k := by
  apply Finset.sup_le
  rintro ⟨e, f⟩ hp
  obtain ⟨he, hf⟩ := Finset.mem_product.mp hp
  exact hk e he f hf

/-- Every native edge supplies an admissible s-trace containing both endpoints. -/
theorem native_adj_trace_witness (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) {e f : C}
    (h : C.toSimpleGraph.Adj e f) :
    ∃ S ∈ admissibleTraces H s C, e.val ∈ trace H S ∧ f.val ∈ trace H S := by
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq h.2
  have he : e.val ∈ trace H S := (mem_trace H S e.val).mpr fun x hx =>
    (Finset.mem_inter.mp (hsub hx)).1
  have hf : f.val ∈ trace H S := (mem_trace H S f.val).mpr fun x hx =>
    (Finset.mem_inter.mp (hsub hx)).2
  refine ⟨S, (mem_admissibleTraces H s C S).mpr ⟨?_, hcard, ?_, ?_⟩, he, hf⟩
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨e.val.val, e.val.property, (mem_trace H S e.val).mp he hx⟩
  · have hne : e.val ≠ f.val := (sLineGraph H s).ne_of_adj h
    have hc := Finset.one_lt_card_iff.mpr ⟨e.val, f.val, he, hf, hne⟩
    omega
  · intro a ha
    by_cases hae : a = e.val
    · subst a
      exact e.property
    · exact C.mem_supp_of_adj_mem_supp e.property
        (trace_is_clique H S s hcard he ha (Ne.symm hae))

/-- Theorem 3.4: stretch equals the maximum trace diameter.
With zero-valued empty maxima, the identity also includes singleton components. -/
theorem joinStretch_eq_traceDiameter (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) :
    edgeStretch (A := C) (J.induce C.supp) C.toSimpleGraph = traceDiameterMax J s C := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro p hp
    have hadj := (mem_stretchPairs C.toSimpleGraph p).mp hp
    obtain ⟨S, hS, he, hf⟩ := native_adj_trace_witness H s C hadj
    calc
      (J.induce C.supp).dist p.1 p.2 = J.dist p.1.val p.2.val :=
        nativeComponent_join_dist_eq hJ s C p.1 p.2
      _ ≤ traceDiameter J S := dist_le_traceDiameter J S he hf
      _ ≤ traceDiameterMax J s C := Finset.le_sup hS
  · apply Finset.sup_le
    intro S hS
    obtain ⟨_, hcard, _, hC⟩ := (mem_admissibleTraces H s C S).mp hS
    apply traceDiameter_le
    intro e he f hf
    by_cases hef : e = f
    · subst f; simp
    · have heC := hC e he
      have hfC := hC f hf
      have hadj : C.toSimpleGraph.Adj ⟨e, heC⟩ ⟨f, hfC⟩ :=
        trace_is_clique H S s hcard he hf hef
      calc
        J.dist e f = (J.induce C.supp).dist ⟨e, heC⟩ ⟨f, hfC⟩ :=
          (nativeComponent_join_dist_eq hJ s C ⟨e, heC⟩ ⟨f, hfC⟩).symm
        _ ≤ edgeStretch (A := C) (J.induce C.supp) C.toSimpleGraph :=
          dist_le_edgeStretch _ _ hadj

/-- Theorem 3.4's componentwise graph-distance inequalities. -/
theorem native_join_dist_bounds (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (e f : C) :
    C.toSimpleGraph.dist e f ≤ J.dist e.val f.val ∧
      J.dist e.val f.val ≤ traceDiameterMax J s C * C.toSimpleGraph.dist e f := by
  have h := spanning_dist_bounds C.connected_toSimpleGraph
    (nativeComponent_join_connected hJ s C) (joinComponent_le_nativeComponent hJ s C) e f
  simpa only [nativeComponent_join_dist_eq hJ s C, joinStretch_eq_traceDiameter hJ s C] using h

/-- The same inequalities for the real-valued native metric space. -/
theorem nativeMetric_join_bounds (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) (e f : NativeMetric H s C) :
    dist e f ≤ (J.dist e.vertex.val f.vertex.val : ℝ) ∧
      (J.dist e.vertex.val f.vertex.val : ℝ) ≤ (traceDiameterMax J s C : ℝ) * dist e f := by
  have h := native_join_dist_bounds hJ s C e.vertex f.vertex
  change (C.toSimpleGraph.dist e.vertex f.vertex : ℝ) ≤ _ ∧
    _ ≤ (traceDiameterMax J s C : ℝ) * (C.toSimpleGraph.dist e.vertex f.vertex : ℝ)
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- A nontrivial connected native component has a nonempty edge-index family. -/
theorem native_stretchPairs_nonempty (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) [Nontrivial C] :
    (stretchPairs C.toSimpleGraph).Nonempty := by
  classical
  let e : C := Classical.choice C.connected_toSimpleGraph.nonempty
  obtain ⟨f, h⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial e
  exact ⟨(e, f), (mem_stretchPairs C.toSimpleGraph (e, f)).mpr h⟩

/-- A nontrivial native component has at least one nontrivial s-trace. -/
theorem admissibleTraces_nonempty (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) [Nontrivial C] :
    (admissibleTraces H s C).Nonempty := by
  obtain ⟨p, hp⟩ := native_stretchPairs_nonempty H s C
  obtain ⟨S, hS, _, _⟩ := native_adj_trace_witness H s C
    ((mem_stretchPairs C.toSimpleGraph p).mp hp)
  exact ⟨S, hS⟩

/-- The inner trace-diameter maximum is also over a nonempty pair family. -/
theorem admissible_trace_pairs_nonempty (H : FiniteHypergraph V) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) {S : Finset V}
    (hS : S ∈ admissibleTraces H s C) :
    ((trace H S).product (trace H S)).Nonempty := by
  have hc := ((mem_admissibleTraces H s C S).mp hS).2.2.1
  have hn : 0 < (trace H S).card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hn
  exact ⟨(e, e), Finset.mem_product.mpr ⟨he, he⟩⟩

/-- The paper's trace-diameter parameter is at least one on nontrivial components. -/
theorem one_le_traceDiameterMax (hJ : IsJoinTree H J) (s : ℕ)
    (C : (sLineGraph H s).ConnectedComponent) [Nontrivial C] :
    1 ≤ traceDiameterMax J s C := by
  obtain ⟨p, hp⟩ := native_stretchPairs_nonempty H s C
  have hadj := (mem_stretchPairs C.toSimpleGraph p).mp hp
  have hpos : 1 ≤ (J.induce C.supp).dist p.1 p.2 :=
    (nativeComponent_join_connected hJ s C).pos_dist_of_ne (C.toSimpleGraph.ne_of_adj hadj)
  have h := hpos.trans (dist_le_edgeStretch (A := C) (J.induce C.supp) C.toSimpleGraph hadj)
  simpa only [joinStretch_eq_traceDiameter hJ s C] using h

end Thesis
