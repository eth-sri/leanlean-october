module

public import PottsDiscontinuity.TorusTopology.LiftedEdgeCover
public import PottsDiscontinuity.TorusRC.CylinderEvents

/-! Lifting the finite annular strip while retaining its horizontal coordinates.
The vertical coordinate is unwrapped, so a finite-strip crossing gives the exact
lifted event used in the barrier event B (`TorusRC.torusRCBarrier`). -/

@[expose] public section

open PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusRC CorrLength
variable {N M : ℕ}

/-- The representative with both coordinates in the fundamental rectangle. -/
def faceLift (u : FaceVertex N M true) : RotatedVertex :=
  ⟨(u.val.1.val,u.val.2.val),by
    grind [checker]⟩

lemma faceLift_projects (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (u : FaceVertex N M true) : liftedFaceVertex hN hM hNp hMp (faceLift u) = u := by
  apply Subtype.ext
  exact Prod.ext (periodicCoordinate_nat hNp u.val.1) (periodicCoordinate_nat hMp u.val.2)

end PottsDiscontinuity.TorusTopology
