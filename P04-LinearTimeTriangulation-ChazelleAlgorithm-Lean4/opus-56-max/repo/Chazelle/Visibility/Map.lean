module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Visibility.Chord

/-!
# The horizontal visibility map

`visibilityMap P` is the set of all vertex chords of `P` (`chords P`, see `Chord.lean`), and
`chordUnion P` their union: a closed subset of the filled region.  The *regions* of the map are
the connected components of the free interior `freeRegion P = (P.filled \ P.boundary) \
chordUnion P`.

This file proves the elementary structure only: the free interior is open, every region is a
nonempty open preconnected subset of it, two regions are equal or disjoint, and the regions
cover the free interior (`regions_open`, `regions_nonempty`, `regions_eq_or_disjoint`,
`sUnion_regions`).  That each region is (the interior of) a trapezoid with horizontal top and
bottom is *not* proved here.
-/

namespace Chazelle.Visibility

@[expose] public section

open Set Filter Topology Chazelle.Jordan

variable {P : Polygon} {C D : Set Point}

/-- The union of all vertex chords. -/
def chordUnion (P : Polygon) : Set Point := ⋃₀ chords P

/-- The free interior: the interior region minus all chords. -/
def _root_.Chazelle.Polygon.freeRegion (P : Polygon) : Set Point := (P.filled \ P.boundary) \ chordUnion P

/-- The regions of the visibility map: the connected components of the free interior. -/
def regions (P : Polygon) : Set (Set Point) :=
  {C | ∃ z ∈ P.freeRegion, C = connectedComponentIn P.freeRegion z}

/-- The union of the chords is closed (finitely many closed segments). -/
theorem isClosed_chordUnion (P : Polygon) : IsClosed (chordUnion P) :=
  (chords_finite P).isClosed_sUnion fun _ hS => chords_isClosed hS

/-- Every chord lies in the filled region. -/
theorem chordSet_subset_filled (hP : P.Simple) {i : ℕ} (hi : i < P.n) {σ : ℝ}
    (h : DirInterior P i σ) : chordSet P i σ ⊆ P.filled := by
  intro p hp
  rcases auto mem_chordSet_cases with rfl | rfl | hint
  · exact boundary_subset_filled P ⟨i, hi, Geometry.left_mem_segment _ _⟩
  · exact boundary_subset_filled P (auto chordEnd_mem_boundary)
  grind

/-- The free interior is open. -/
theorem isOpen_freeRegion (hP : P.Simple) : IsOpen P.freeRegion :=
  (isOpen_filled_sdiff_boundary hP).sdiff (isClosed_chordUnion P)

section
variable (hC : C ∈ regions P)
include hC

/-- Every region lies in the free interior. -/
theorem regions_subset : C ⊆ P.freeRegion := by
  obtain_z_4
  exact connectedComponentIn_subset _ _

/-- Two regions are equal or disjoint. -/
theorem regions_eq_or_disjoint
    (hD : D ∈ regions P) : C = D ∨ Disjoint C D := by
  obtain_z_4
  obtain ⟨w, -, rfl⟩ := hD
  by_cases h : Disjoint (connectedComponentIn P.freeRegion z)
      (connectedComponentIn P.freeRegion w)
  · grind
  · left
    obtain ⟨p, hpz, hpw⟩ := not_disjoint_iff.1 h
    rw [connectedComponentIn_eq hpz, connectedComponentIn_eq hpw]
