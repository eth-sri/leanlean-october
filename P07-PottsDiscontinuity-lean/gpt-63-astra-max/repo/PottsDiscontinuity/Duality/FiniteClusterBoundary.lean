module

public import PottsDiscontinuity.Duality.DualBonds

@[expose] public section

noncomputable section

/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Namespaces/imports adapted to the shared FK library. -/

namespace PottsDiscontinuity.Duality

open MeasureTheory

/-!
# Exponential two-point decay excludes an infinite origin cluster

The hypothesis below uses the integer lattice's ℓ¹ distance, explicitly
`|x₁| + |x₂|`. This module works for any measure with the stated bound; it
requires neither a Gibbs property nor planar duality. It does not prove wired
percolation or the discontinuity implication.
-/

/-- The actual open cluster, with no boundary identifications. -/
def cluster (ω : FK.LatticeConfiguration) (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {x | (rcInfiniteOpenGraph ω).Reachable v x}

/-- The two-point event for actual open connectivity. -/
def connectionEvent (v x : ℤ × ℤ) : Set FK.LatticeConfiguration :=
  {ω | x ∈ cluster ω v}

/-- The event that the actual open cluster of `v` has infinitely many vertices. -/
def infiniteClusterAt (v : ℤ × ℤ) : Set FK.LatticeConfiguration :=
  {ω | (cluster ω v).Infinite}

/-- Existence of an infinite actual open cluster. -/
def existsInfiniteCluster : Set FK.LatticeConfiguration :=
  {ω | ∃ v : ℤ × ℤ, (cluster ω v).Infinite}

lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.2
  have h := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)
  constructor
  · simpa [mul_comm] using h
  · simpa [mul_comm] using h

lemma summable_exp_neg_l1 {c : ℝ} (hc : 0 < c) :
    Summable (fun x : ℤ × ℤ => Real.exp (-c * (|(x.1 : ℝ)| + |(x.2 : ℝ)|))) := by
  have h := summable_exp_neg_abs_int hc
  simpa [mul_add, Real.exp_add] using h.mul_of_nonneg h (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)

/-- In particular the infinite-cluster event at the origin is null. -/
theorem infiniteClusterAt_zero_of_exponential_decay
    (μ : Measure FK.LatticeConfiguration) (C c : ℝ) (hc : 0 < c)
    (hdecay : ∀ x : ℤ × ℤ, μ (connectionEvent 0 x) ≤
      ENNReal.ofReal (C * Real.exp (-c * (|(x.1 : ℝ)| + |(x.2 : ℝ)|)))) :
    μ (infiniteClusterAt 0) = 0 := by
  exact ae_finite_setOfPred_mem (ne_top_of_le_ne_top
    ((summable_exp_neg_l1 hc).mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hdecay))

open FK FK.Medial MeasureTheory
open scoped Classical

/-! The copied whole-plane geometry uses the exact frozen open graph. -/

/-- Equality of the literal edge-state graph and the frozen open graph. -/
theorem wholePlaneOpenPrimalGraph_eq_rcInfiniteOpenGraph (ω : LatticeConfiguration) :
    wholePlaneOpenPrimalGraph ω = rcInfiniteOpenGraph ω := by
  ext u v
  rw [rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hadj, hopen⟩
    grind
  · tauto

/-! Finite actual-path witnesses for whole-plane connectivity. -/

private lemma finite_openGraph_le (ω : LatticeConfiguration)
    (F : Finset squareLattice.edgeSet) (hF : ω ∈ LatticeConfiguration.allOpen F) :
    openGraph squareLattice F ≤ wholePlaneOpenPrimalGraph ω := by
  intro u v huv
  have hG := openGraph_le squareLattice F huv
  obtain ⟨e, he, heval⟩ := (openGraph_adj squareLattice F u v).1 huv
  have heq : e = ⟨s(u, v), squareLattice.mem_edgeSet.mpr hG⟩ := Subtype.ext heval
  refine ⟨hG, ?_⟩
  simpa [heq] using hF e he

/-- Every actual whole-plane connection is witnessed by finitely many open
original lattice edges, and conversely. -/
theorem mem_connectionEvent_iff_finite_witness
    (ω : LatticeConfiguration) (u v : LatticeVertex) :
    ω ∈ connectionEvent u v ↔ ∃ F : Finset squareLattice.edgeSet,
      ActualConnected squareLattice F u v ∧ ω ∈ LatticeConfiguration.allOpen F := by
  change (rcInfiniteOpenGraph ω).Reachable u v ↔ _
  rw [← wholePlaneOpenPrimalGraph_eq_rcInfiniteOpenGraph]
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨∅, SimpleGraph.Reachable.refl _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @cons a b c hab p ih =>
      obtain ⟨F, hconn, hF⟩ := ih
      obtain ⟨hG, hopen⟩ := hab
      let e : squareLattice.edgeSet := ⟨s(a, b), squareLattice.mem_edgeSet.mpr hG⟩
      have hadj : (openGraph squareLattice (insert e F)).Adj a b := by
        rw [openGraph_adj]
        exact ⟨e, Finset.mem_insert_self _ _, rfl⟩
      refine ⟨insert e F, hadj.reachable.trans
        (actualConnected_mono (Finset.subset_insert _ _) hconn), ?_⟩
      aesop
  · rintro ⟨F, hconn, hF⟩
    exact hconn.mono (finite_openGraph_le ω F hF)

/-- A finite original-edge configuration connecting the prescribed vertices. -/
abbrev ConnectionWitness (u v : LatticeVertex) :=
  {F : Finset squareLattice.edgeSet // ActualConnected squareLattice F u v}

/-- A finite union of finite path cylinders. -/
def finiteConnectionUnion (u v : LatticeVertex) (S : Finset (ConnectionWitness u v)) :
    Set LatticeConfiguration :=
  ⋃ F ∈ S, LatticeConfiguration.allOpen F.val

lemma finiteConnectionUnion_isClopen (u v : LatticeVertex)
    (S : Finset (ConnectionWitness u v)) : IsClopen (finiteConnectionUnion u v S) :=
  isClopen_biUnion_finset (fun F _ => LatticeConfiguration.allOpen_isClopen F.val)

lemma allOpen_isUpperSet (F : Finset squareLattice.edgeSet) :
    IsUpperSet (LatticeConfiguration.allOpen F) := by
  intro ω η hle hω e he
  aesop

lemma finiteConnectionUnion_isUpperSet (u v : LatticeVertex)
    (S : Finset (ConnectionWitness u v)) : IsUpperSet (finiteConnectionUnion u v S) := by
  intro ω η hle hω
  obtain ⟨F, hF, hω⟩ := Set.mem_iUnion₂.1 hω
  exact Set.mem_iUnion₂.2 ⟨F, hF, allOpen_isUpperSet F.val hle hω⟩

lemma finiteConnectionUnion_mono (u v : LatticeVertex) :
    Monotone (finiteConnectionUnion u v) := by
  intro S T hST ω hω
  obtain ⟨F, hF, hω⟩ := Set.mem_iUnion₂.1 hω
  exact Set.mem_iUnion₂.2 ⟨F, hST hF, hω⟩

lemma connectionEvent_eq_iUnion (u v : LatticeVertex) :
    connectionEvent u v = ⋃ S : Finset (ConnectionWitness u v), finiteConnectionUnion u v S := by
  ext ω
  rw [mem_connectionEvent_iff_finite_witness]
  constructor
  · rintro ⟨F, hconn, hF⟩
    exact Set.mem_iUnion.2 ⟨{⟨F, hconn⟩},
      Set.mem_iUnion₂.2 ⟨⟨F, hconn⟩, Finset.mem_singleton_self _, hF⟩⟩
  · intro h
    obtain ⟨S, hS⟩ := Set.mem_iUnion.1 h
    obtain ⟨F, _, hF⟩ := Set.mem_iUnion₂.1 hS
    grind

lemma connectionEvent_isOpen (u v : LatticeVertex) : IsOpen (connectionEvent u v) := by
  rw [connectionEvent_eq_iUnion]
  exact isOpen_iUnion (fun S => (finiteConnectionUnion_isClopen u v S).isOpen)

lemma connectionEvent_measurableSet (u v : LatticeVertex) :
    MeasurableSet (connectionEvent u v) := (connectionEvent_isOpen u v).measurableSet

lemma measure_connectionEvent_eq_iSup (μ : Measure LatticeConfiguration) (u v : LatticeVertex) :
    μ (connectionEvent u v) =
      ⨆ S : Finset (ConnectionWitness u v), μ (finiteConnectionUnion u v S) := by
  rw [connectionEvent_eq_iUnion]
  exact (finiteConnectionUnion_mono u v).directed_le.measure_iUnion

end PottsDiscontinuity.Duality
