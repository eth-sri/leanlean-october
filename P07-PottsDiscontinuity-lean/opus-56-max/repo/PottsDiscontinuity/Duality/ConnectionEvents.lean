module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import PottsDiscontinuity.Duality.Decay
public import PottsDiscontinuity.Duality.ScreenBridge
public import PottsDiscontinuity.FK.BoxCylinders
public import PottsDiscontinuity.FK.Wiring

/-! Finite actual-path witnesses for whole-plane connectivity. -/

@[expose] public section

open MeasureTheory

namespace PottsDiscontinuity.Duality

open FK

private lemma finite_openGraph_le (ω : LatticeConfiguration)
    (F : Finset squareLattice.edgeSet) (hF : ω ∈ LatticeConfiguration.allOpen F) :
    openGraph squareLattice F ≤ rcInfiniteOpenGraph ω := by
  intro u v huv
  have hG := openGraph_le squareLattice F huv
  obtain ⟨e, he, heval⟩ := (openGraph_adj squareLattice F u v).1 huv
  have heq : e = ⟨s(u, v), squareLattice.mem_edgeSet.mpr hG⟩ := Subtype.ext heval
  refine (rcInfiniteOpenGraph_adj ω u v).2 ⟨hG, ?_⟩
  simpa only [← heq] using hF e he

/-- Every actual whole-plane connection is witnessed by finitely many open
original lattice edges, and conversely. -/
theorem mem_connectionEvent_iff_finite_witness
    (ω : LatticeConfiguration) (u v : LatticeVertex) :
    ω ∈ connectionEvent u v ↔ ∃ F : Finset squareLattice.edgeSet,
      ActualConnected squareLattice F u v ∧ ω ∈ LatticeConfiguration.allOpen F := by
  change (rcInfiniteOpenGraph ω).Reachable u v ↔ _
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨∅, SimpleGraph.Reachable.refl _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @cons a b c hab p ih =>
      obtain ⟨F, hconn, hF⟩ := ih
      obtain ⟨hG, hopen⟩ := (rcInfiniteOpenGraph_adj ω a b).1 hab
      let e : squareLattice.edgeSet := ⟨s(a, b), hG⟩
      have hadj : (openGraph squareLattice (insert e F)).Adj a b := by
        rw [openGraph_adj]
        exact ⟨e, Finset.mem_insert_self _ _, rfl⟩
      refine ⟨insert e F, hadj.reachable.trans
        (actualConnected_mono (Finset.subset_insert _ _) hconn), ?_⟩
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hopen
      · exact hF d hd
  · rintro ⟨F, hconn, hF⟩
    exact hconn.mono (finite_openGraph_le ω F hF)

end PottsDiscontinuity.Duality
