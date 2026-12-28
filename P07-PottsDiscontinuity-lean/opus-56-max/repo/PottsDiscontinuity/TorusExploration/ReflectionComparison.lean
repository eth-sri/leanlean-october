module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import PottsDiscontinuity.CorrLength.ConnectionEvents
public import PottsDiscontinuity.CorrLength.RotatedLattice
public import PottsDiscontinuity.Duality.FreeAssociation

/-! A reflection bound uniform in the horizontal coordinate of an unrolled
crossing. Its diagonal rate has exactly the normalization required by (3.16). -/

@[expose] public section

namespace PottsDiscontinuity.TorusExploration
open FK MeasureTheory

lemma corrLength_connectionEvent_eq (u v : LatticeVertex) :
    CorrLength.connectionEvent u v = Duality.connectionEvent u v := by
  ext ω
  exact CorrLength.connectionEvent_iff_rcInfiniteReachable u v ω

end PottsDiscontinuity.TorusExploration
