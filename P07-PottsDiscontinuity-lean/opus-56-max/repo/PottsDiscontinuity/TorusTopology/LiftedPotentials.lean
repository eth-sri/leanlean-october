module

public import PottsDiscontinuity.Torus.DiamondDisplacement
public import PottsDiscontinuity.TorusRC.LiftedPaths

/-! Potentials on the finite torus telescope along the specified integer lifts.
These lemmas preserve lifted displacements instead of substituting finite torus
connectivity for a winding path. -/

@[expose] public section

open PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusRC CorrLength
variable {N M : ℕ}

lemma faceEndpoint_false_y (hN : Even N) (hM : Even M) (e : Fin N × Fin M) :
    (faceEndpoint hN hM true e false).val.2 = e.2 := by
  grind [faceEndpoint, faceEndpointRaw]

end PottsDiscontinuity.TorusTopology
