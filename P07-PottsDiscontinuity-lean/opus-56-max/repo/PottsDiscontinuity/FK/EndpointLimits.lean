/- The box-exhaustion argument is adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The endpoint weight and measure proofs are original proofs for the frozen definitions. -/
module

public import PottsDiscontinuity.Frozen.Defs.IsRCInfiniteVolumeLimit
public import Mathlib
public import PottsDiscontinuity.Frozen.Defs.RCWeight

/-!
# The random-cluster limits at the two edge-parameter endpoints

For every positive cluster weight and either boundary condition, the frozen finite-volume
laws at `p = 0` and `p = 1` concentrate on the constant configurations. Their cylinder limits
are the corresponding Dirac probability measures.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.FK

/-- Every fixed lattice vertex lies in all sufficiently large frozen boxes. -/
theorem eventually_mem_box (x : ℤ × ℤ) : ∀ᶠ n : ℕ in atTop, x ∈ box n := by
  filter_upwards [eventually_ge_atTop (max x.1.natAbs x.2.natAbs)] with n hn
  grind [box]

/-- Every fixed lattice edge has a lift to the induced graph on every sufficiently large box. -/
theorem eventually_edge_lift_box (e : squareLattice.edgeSet) :
    ∀ᶠ n : ℕ in atTop,
      ∃ f : (squareLattice.induce (box n)).edgeSet,
        Sym2.map Subtype.val f.1 = e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
      filter_upwards [eventually_mem_box x, eventually_mem_box y] with n hx hy
      refine ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩, rfl⟩
      exact he

end PottsDiscontinuity.FK
