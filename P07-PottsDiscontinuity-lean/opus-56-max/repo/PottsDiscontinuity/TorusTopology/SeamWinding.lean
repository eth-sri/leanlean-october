module

public import PottsDiscontinuity.Torus.DiamondSeamWinding
public import PottsDiscontinuity.TorusLoops.LoopClusterProjection
public import PottsDiscontinuity.TorusLoops.DualTranslation
public import PottsDiscontinuity.TorusRC.CylinderEvents

/-! The zigzag seam bound, via the homotopic primal and dual ribbon shadows.
The boundary chain's signed intersection with the seam equals the medial loop's
vertical winding. A single open seam edge has only two incident boundary ends. -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusLoops
variable {N M : ℕ}
noncomputable section

/-- The primal ribbon shadow and its medial loop have the same vertical
intersection with the horizontal seam. This is the zigzag cocycle comparison. -/
theorem loopBoundaryCycle_windingY (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (j : Fin M) (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    diamondWindingY A (loopBoundaryCycle hN hM A q).val =
      (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q) := by
  apply mul_left_cancel₀ (show (M : ℚ) ≠ 0 by positivity)
  rw [diamondWindingY_mul_period, loopBoundaryCycle_displacement_y,
    loop_vertical_displacement _ _ _ j q]
  push_cast
  rfl

end
end PottsDiscontinuity.TorusTopology
