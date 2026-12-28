module

public import PottsDiscontinuity.TorusRC.MeasureFacts
public import PottsDiscontinuity.Torus.LoopStatistics

/-! # The zero-rate upper-tail case

This module records the exact `r = 1` case of (3.16), where the right-hand
side is zero. It is independent of the unresolved exponential estimate for
`r ≥ 2`.
-/

@[expose] public section

open Filter

namespace PottsDiscontinuity.TorusRC

open Torus

variable {N M : ℕ}

/-- Configurations with at least `r` units of vertical loop winding. -/
def torusRCVerticalTail (hN : Even N) (hM : Even M) (j : Fin M) (r : ℕ) :
    Set (RCConfig N M) :=
  {A | r ≤ rcVerticalWinding hN hM j A}

end PottsDiscontinuity.TorusRC
