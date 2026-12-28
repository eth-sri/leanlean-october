module

public import Mathlib
public import PottsDiscontinuity.Torus.DiamondDualTranslation
public import Mathlib.Analysis.Convex.Segment
public import PottsDiscontinuity.TorusTopology.LiftedEdgeCover

/-! # Geometric disjointness of actual primal and translated dual paths -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength SixVertex

variable {N M : ℕ}

theorem periodicCoordinate_add_one (hp : 0 < N) (z : ℤ) :
    periodicCoordinate hp (z+1) = nxt (periodicCoordinate hp z) := by
  have h := congrArg nxt (TorusTopology.periodicCoordinate_sub_one hp (z+1))
  simpa only [add_sub_cancel_right,nxt,prv,Equiv.apply_symm_apply] using h.symm

noncomputable section

end

end PottsDiscontinuity.TorusRC
