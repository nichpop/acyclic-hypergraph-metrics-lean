import ThesisFormalization.LineGraphNeighborhoods
import ThesisFormalization.OrderingNeighborhoodTrees
import ThesisFormalization.NeighborhoodTreeRepresentation
import ThesisFormalization.FiniteMetricModels

/-!
# Ordinary-line characterization of dually chordal graphs

The two definitions remain independent: maximum-neighborhood orderings on
one side, finite alpha-acyclic hypergraph representations on the other.

The intermediate neighborhood-compatible tree follows Theorems 4 and 9 of
Brandstädt, Dragan, Chepoi and Voloshin, *Dually chordal graphs* (1998):
https://www.cs.kent.edu/~dragan/DualChGr.pdf.
The constructions here include disconnected graphs and the empty graph.
-/

namespace Thesis

universe u v w

theorem ordinaryLineCharacterization_sameUniverse {A : Type u} [Fintype A]
    (G : SimpleGraph A) : OrdinaryLineCharacterization.{u, u} G := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA => exact ordinaryLineCharacterization_of_isEmpty G
  | inr hA =>
    exact ⟨fun h => h.neighborhoodTree.lineRealizable, fun h => h.duallyChordal⟩

theorem IsLineRealizable.changeGroundUniverse {A : Type v} {G : SimpleGraph A} {s : ℕ}
    (h : IsLineRealizable.{w, v} G s) : IsLineRealizable.{u, v} G s := by
  classical
  obtain ⟨m, H, hH, ⟨φ⟩⟩ := h.finGround
  let q : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
  exact ⟨ULift.{u} (Fin m), inferInstance, inferInstance, relabelHypergraph H q,
    relabelHypergraph_alphaAcyclic hH q, ⟨φ.trans (relabelLineGraphIso H q s)⟩⟩

theorem ordinaryLineCharacterization {A : Type v} [Fintype A]
    (G : SimpleGraph A) : OrdinaryLineCharacterization.{u, v} G :=
  ⟨fun h => ((ordinaryLineCharacterization_sameUniverse G).mp h).changeGroundUniverse,
    fun h => h.duallyChordal⟩

theorem sLineGraph_characterization_proved {A : Type v} [Fintype A]
    (G : SimpleGraph A) (s : ℕ) (hs : 0 < s) :
    IsDuallyChordal G ↔ IsLineRealizable.{u, v} G s :=
  sLineGraph_characterization G (ordinaryLineCharacterization G) s hs

end Thesis
