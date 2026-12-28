module

public import PottsDiscontinuity.Duality.ScreenBridge
public import PottsDiscontinuity.FK.FreeBoxLimitV1
public import PottsDiscontinuity.FK.BoxLimits
public import PottsDiscontinuity.FK.BoxCompactness
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular
public import PottsDiscontinuity.FK.ProbabilityProduct
public import PottsDiscontinuity.FK.WiredBoxLimits
public import PottsDiscontinuity.FK.WiredBoxLaw
public import PottsDiscontinuity.FK.BoundaryPartitionLaw
public import PottsDiscontinuity.Infra.CylinderUniqueness

/-!
# Finite witnesses for infinite-lattice connection events

Connection is expressed as the existence of a finite set of open edges that
connects the marked vertices. The countable finite-witness union is measurable
and is approximated from below by clopen increasing events.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.CorrLength

open PottsDiscontinuity.FK

noncomputable section

local instance connectionEdgeCountable : Countable squareLattice.edgeSet := inferInstance
local instance connectionFinsetCountable : Countable (Finset squareLattice.edgeSet) := inferInstance

/-- A surjective enumeration of all finite sets of square-lattice edges. -/
noncomputable def finiteEdgeSetEnumeration : ℕ → Finset squareLattice.edgeSet :=
  (exists_surjective_nat (Finset squareLattice.edgeSet)).choose

theorem finiteEdgeSetEnumeration_surjective :
    Function.Surjective finiteEdgeSetEnumeration :=
  (exists_surjective_nat (Finset squareLattice.edgeSet)).choose_spec

/-- The event that a fixed finite edge set is open and connects the endpoints. -/
def finiteConnectionEvent (u v : LatticeVertex) (F : Finset squareLattice.edgeSet) :
    Set LatticeConfiguration :=
  {ω | ActualConnected squareLattice F u v ∧ ω ∈ LatticeConfiguration.allOpen F}

/-- Finite approximations to connection, enumerated by finite edge sets. -/
def connectionApprox (u v : LatticeVertex) (n : ℕ) : Set LatticeConfiguration :=
  ⋃ i : {i : ℕ // i ≤ n}, finiteConnectionEvent u v (finiteEdgeSetEnumeration i)

/-- Connection by some finite set of open edges. -/
def connectionEvent (u v : LatticeVertex) : Set LatticeConfiguration :=
  {ω | ∃ F : Finset squareLattice.edgeSet,
    ActualConnected squareLattice F u v ∧ ω ∈ LatticeConfiguration.allOpen F}

theorem mem_connectionApprox_iff (u v : LatticeVertex) (n : ℕ)
    (ω : LatticeConfiguration) :
    ω ∈ connectionApprox u v n ↔
      ∃ i ≤ n, ActualConnected squareLattice (finiteEdgeSetEnumeration i) u v ∧
        ω ∈ LatticeConfiguration.allOpen (finiteEdgeSetEnumeration i) := by
  rw [connectionApprox]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hconn, hopen⟩
    exact ⟨i.1, i.2, hconn, hopen⟩
  · rintro ⟨i, hi, hconn, hopen⟩
    exact ⟨⟨i, hi⟩, hconn, hopen⟩

theorem connectionEvent_eq_iUnion_connectionApprox (u v : LatticeVertex) :
    connectionEvent u v = ⋃ n, connectionApprox u v n := by
  ext ω
  constructor
  · rintro ⟨F, hconn, hopen⟩
    obtain ⟨i, hi⟩ := finiteEdgeSetEnumeration_surjective F
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hconn' : ActualConnected squareLattice (finiteEdgeSetEnumeration i) u v := by
      simpa [hi] using hconn
    have hopen' : ω ∈ LatticeConfiguration.allOpen (finiteEdgeSetEnumeration i) := by
      simpa [hi] using hopen
    exact (mem_connectionApprox_iff u v i ω).mpr ⟨i, le_rfl, hconn', hopen'⟩
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
    rcases (mem_connectionApprox_iff u v n ω).mp hn with ⟨i, hi, hconn, hopen⟩
    exact ⟨finiteEdgeSetEnumeration i, hconn, hopen⟩

theorem connectionApprox_isClopen (u v : LatticeVertex) (n : ℕ) :
    IsClopen (connectionApprox u v n) := by
  apply isClopen_iUnion_of_finite
  intro i
  by_cases hconn : ActualConnected squareLattice (finiteEdgeSetEnumeration i) u v
  · simpa [connectionApprox, finiteConnectionEvent, hconn] using
      LatticeConfiguration.allOpen_isClopen (finiteEdgeSetEnumeration i)
  · simpa [connectionApprox, finiteConnectionEvent, hconn] using
      (isClopen_empty : IsClopen (∅ : Set LatticeConfiguration))

theorem connectionEvent_isMeasurableSet (u v : LatticeVertex) :
    MeasurableSet (connectionEvent u v) := by
  rw [connectionEvent_eq_iUnion_connectionApprox]
  exact MeasurableSet.iUnion fun n => (connectionApprox_isClopen u v n).2.measurableSet

private theorem openGraph_subset_rcInfiniteOpenGraph (ω : LatticeConfiguration)
    (F : Finset squareLattice.edgeSet)
    (hopen : ω ∈ LatticeConfiguration.allOpen F) :
    openGraph squareLattice F ≤ PottsDiscontinuity.rcInfiniteOpenGraph ω := by
  intro u v huv
  obtain ⟨e, heF, heq⟩ := (openGraph_adj squareLattice F u v).mp huv
  have hEdge : s(u, v) ∈ squareLattice.edgeSet := by
    rw [← heq]
    exact e.property
  have he : (⟨s(u, v), hEdge⟩ : squareLattice.edgeSet) = e := by
    apply Subtype.ext
    exact heq.symm
  have hω : ω ⟨s(u, v), hEdge⟩ = true := by
    rw [he]
    exact hopen e heF
  rw [PottsDiscontinuity.rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨hEdge, hω⟩, ?_⟩
  exact squareLattice.not_isDiag_of_mem_edgeSet hEdge

private theorem reachable_to_finiteConnectionEvent (ω : LatticeConfiguration)
    {u v : LatticeVertex}
    (h : (PottsDiscontinuity.rcInfiniteOpenGraph ω).Reachable u v) :
    ω ∈ connectionEvent u v := by
  rcases h with ⟨p⟩
  induction p with
  | nil =>
      refine ⟨∅, ?_, ?_⟩
      · simp
      · simp [LatticeConfiguration.allOpen]
  | @cons u v w huv p ih =>
      change s(u, v) ∈ {e | ∃ he : s(u, v) ∈ squareLattice.edgeSet,
        ω ⟨s(u, v), he⟩ = true} ∧ u ≠ v at huv
      have hEdge := huv.1
      change ∃ he : s(u, v) ∈ squareLattice.edgeSet,
        ω ⟨s(u, v), he⟩ = true at hEdge
      obtain ⟨he, hω⟩ := hEdge
      obtain ⟨F, hF, hopen⟩ := ih
      let e : squareLattice.edgeSet := ⟨s(u, v), he⟩
      refine ⟨insert e F, ?_, ?_⟩
      · have hfirst :
            ActualConnected squareLattice (insert e F) u v := by
          have hAdj : (openGraph squareLattice (insert e F)).Adj u v := by
            apply (openGraph_adj squareLattice (insert e F) u v).mpr
            change s(u, v) ∈ Subtype.val '' (↑(insert e F) : Set squareLattice.edgeSet)
            exact ⟨e, by simp [e], rfl⟩
          exact hAdj.reachable
        have htail : ActualConnected squareLattice (insert e F) v w :=
          actualConnected_mono (Finset.subset_insert e F) hF
        exact hfirst.trans htail
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hω
        · exact hopen f hf

/-- The finite-witness event is exactly reachability in the frozen infinite open graph. -/
theorem connectionEvent_iff_rcInfiniteReachable (u v : LatticeVertex)
    (ω : LatticeConfiguration) :
    ω ∈ connectionEvent u v ↔
      (PottsDiscontinuity.rcInfiniteOpenGraph ω).Reachable u v := by
  constructor
  · rintro ⟨F, hF, hopen⟩
    exact SimpleGraph.Reachable.mono
      (openGraph_subset_rcInfiniteOpenGraph ω F hopen) hF
  · exact reachable_to_finiteConnectionEvent ω

end

end PottsDiscontinuity.CorrLength
