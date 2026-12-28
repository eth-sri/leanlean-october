module

public import PottsDiscontinuity.Torus.NetEuler
public import PottsDiscontinuity.TorusLoops.LoopClusterProjection

/-! Boundary-loop chains span the primal conserved chains whenever the
horizontal displacement vanishes on all primal cycles. This replaces the
planar-lift separation argument by the proved exact cellular radical theorem. -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusLoops
variable {N M : ℕ}
noncomputable section

/-- When all primal cycles are vertically aligned, each is an actual ribbon
boundary, by the exact intersection-radical theorem. -/
theorem mem_boundary_of_horizontal_displacement_zero
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M)
    (hX : ∀ f : diamondCycleSpace hN hM A, diamondHorizontalDisplacement A f.val = 0)
    (f : diamondCycleSpace hN hM A) : f ∈ ribbonBoundarySpace hN hM A := by
  simp_all [mem_ribbonBoundarySpace_of_intersection_zero, ribbonIntersection_eq_zero_iff_windingDeterminant_zero, diamondWindingDeterminant]

end
end PottsDiscontinuity.TorusTopology
