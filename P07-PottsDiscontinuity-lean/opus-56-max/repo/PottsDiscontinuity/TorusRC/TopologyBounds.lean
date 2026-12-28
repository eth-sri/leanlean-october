module

public import PottsDiscontinuity.CorrLength.ConnectionEvents
public import PottsDiscontinuity.FK.Events
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PottsDiscontinuity.CorrLength.RotatedLattice
public import PottsDiscontinuity.TorusRC.LiftedBoxes
public import PottsDiscontinuity.FK.SubgraphComparison
public import PottsDiscontinuity.FK.WiredRemoval
public import PottsDiscontinuity.TorusRC.CylinderEvents
public import PottsDiscontinuity.TorusRC.IndexedGraphBridge
public import PottsDiscontinuity.FK.EdgeRestriction
public import PottsDiscontinuity.TorusTopology.LiftedEdgeCover
public import PottsDiscontinuity.TorusRC.LiftedPaths
public import PottsDiscontinuity.FK.DomainMarkov
public import PottsDiscontinuity.TorusRC.MeasureBridge
public import PottsDiscontinuity.FK.VolumeComparison
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular
public import PottsDiscontinuity.FK.IncreasingEvents
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Measure.Real
public import PottsDiscontinuity.TorusRC.Measure
public import PottsDiscontinuity.TorusRC.MeasureFacts
public import PottsDiscontinuity.TorusRC.CylinderFiniteEnergy
public import PottsDiscontinuity.TorusTopology.BoundarySpan
public import PottsDiscontinuity.TorusTopology.LiftedPotentials
public import PottsDiscontinuity.TorusTopology.SeamWinding
public import PottsDiscontinuity.TorusTopology.StripCover
public import PottsDiscontinuity.Torus.DiamondSeamWinding
public import PottsDiscontinuity.TorusTopology.CylinderCount

/-! # Quantitative reductions with the torus topology premises discharged

The premises that B ∩ C′ forces `U = 1` and that `U ≥ r` forces `r` distinct bottom-to-top
clusters after the seam row is closed are discharged by `TorusTopology.hBCU_proved` and
`TorusTopology.hUr_proved`. -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength

variable {N M : ℕ}

/-- The proved statement that `U ≥ r` forces `r` distinct bottom-to-top clusters after the
seam row is closed (`TorusTopology.hUr_proved`) discharges the premise in the finite-energy
seam cut.
The remaining step for (3.16) is the cylinder exploration estimate. -/
theorem torusRCVerticalTail_close_seam_le_unconditional
    (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (q : Set.Ici (1 : ℝ)) (r : ℕ) :
    (1 - (rcCriticalParameter q).val) ^ N *
        torusRCProbability hN hM q
          (torusRCVerticalTail hN hM ⟨0,hMp⟩ r) ≤
      torusRCProbability hN hM q
        (torusRCSeamClosedCrossingEvent hN hM r ∩ torusRCSeamRowClosed hMp) :=
  torusRCVerticalTail_close_seam_le hN hM hMp q r
    (TorusTopology.hUr_proved hN hM hMp r)

end PottsDiscontinuity.TorusRC
