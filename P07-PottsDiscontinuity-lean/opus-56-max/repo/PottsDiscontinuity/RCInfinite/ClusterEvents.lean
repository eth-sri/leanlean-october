module

public import PottsDiscontinuity.Duality.ScreenBridge
public import PottsDiscontinuity.FK.BoxCompactness
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular
public import PottsDiscontinuity.FK.ProbabilityProduct
public import PottsDiscontinuity.Frozen.Defs.IsTranslationErgodic
public import PottsDiscontinuity.FK.ConditionalEmbeddedLaw
public import PottsDiscontinuity.FK.IncreasingEvents
public import PottsDiscontinuity.RCInfinite.Cylinders
public import PottsDiscontinuity.FK.WiredRemoval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory Set

namespace PottsDiscontinuity.RCInfinite
open FK
noncomputable section
open scoped Classical

/-- The actual open cluster of a vertex, including the vertex itself. -/
def cluster (ω : LatticeConfiguration) (x : LatticeVertex) : Set LatticeVertex :=
  {y | (rcInfiniteOpenGraph ω).Reachable x y}

def infiniteAt (x : LatticeVertex) : Set LatticeConfiguration :=
  {ω | (cluster ω x).Infinite}

theorem measurableSet_open_adj (x y : LatticeVertex) :
    MeasurableSet {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Adj x y} := by
  by_cases h : squareLattice.Adj x y
  · have he : s(x, y) ∈ squareLattice.edgeSet := squareLattice.mem_edgeSet.mpr h
    have heq : {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Adj x y} =
        {ω | ω ⟨s(x, y), he⟩ = true} := by
      ext ω
      simp only [mem_ofPred_eq, rcInfiniteOpenGraph_adj]
      exact ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨he, hh⟩⟩
    rw [heq]
    exact (isCylinder_coordinate _ true).measurableSet
  · have heq : {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Adj x y} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, rcInfiniteOpenGraph_adj]
      rintro ⟨he, _⟩
      exact h (squareLattice.mem_edgeSet.mp he)
    rw [heq]
    exact MeasurableSet.empty

def openChain : ℕ → LatticeConfiguration → LatticeVertex → LatticeVertex → Prop
  | 0, _, x, y => x = y
  | n + 1, ω, x, y => ∃ z, (rcInfiniteOpenGraph ω).Adj x z ∧ openChain n ω z y

theorem openChain_reachable {n : ℕ} {ω : LatticeConfiguration} {x y : LatticeVertex}
    (h : openChain n ω x y) : (rcInfiniteOpenGraph ω).Reachable x y := by
  induction n generalizing x with
  | zero => exact h ▸ SimpleGraph.Reachable.refl x
  | succ n ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    exact hxz.reachable.trans (ih hzy)

theorem reachable_iff_openChain (ω : LatticeConfiguration) (x y : LatticeVertex) :
    (rcInfiniteOpenGraph ω).Reachable x y ↔ ∃ n, openChain n ω x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons h w ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, h, hn⟩
  · rintro ⟨n, hn⟩
    exact openChain_reachable hn

theorem measurableSet_openChain (n : ℕ) (x y : LatticeVertex) :
    MeasurableSet {ω : LatticeConfiguration | openChain n ω x y} := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = y <;> simp [openChain, h]
  | succ n ih =>
    have h := MeasurableSet.iUnion (fun z : LatticeVertex =>
      (measurableSet_open_adj x z).inter (ih z))
    convert h using 1
    ext ω
    simp [openChain]

theorem measurableSet_open_reachable (x y : LatticeVertex) :
    MeasurableSet {ω : LatticeConfiguration | (rcInfiniteOpenGraph ω).Reachable x y} := by
  have h := MeasurableSet.iUnion (fun n : ℕ => measurableSet_openChain n x y)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, reachable_iff_openChain, mem_iUnion]

theorem infinite_cluster_iff (ω : LatticeConfiguration) (x : LatticeVertex) :
    (cluster ω x).Infinite ↔ ∀ F : Finset LatticeVertex,
      ∃ y, y ∉ F ∧ (rcInfiniteOpenGraph ω).Reachable x y := by
  constructor
  · intro h F
    obtain ⟨y, hy, hyF⟩ := h.exists_notMem_finset F
    exact ⟨y, hyF, hy⟩
  · intro h hfin
    obtain ⟨y, hyF, hy⟩ := h hfin.toFinset
    exact hyF (hfin.mem_toFinset.mpr hy)

end
end PottsDiscontinuity.RCInfinite
