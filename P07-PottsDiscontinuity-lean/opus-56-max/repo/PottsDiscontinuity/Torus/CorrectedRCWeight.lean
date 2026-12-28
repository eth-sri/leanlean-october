module

public import PottsDiscontinuity.Torus.RCWeight
public import PottsDiscontinuity.TorusLoops.WindingLoopCount

/-! # The corrected RC summand with the homological `ell₀` statistic -/

@[expose] public section

open PottsDiscontinuity.TorusLoops

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

/-- The homological loop count is a subset cardinality of the full loop carrier. -/
theorem windingLoopCount_le_rcLoopCount
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M) :
    windingLoopCount hN hM i j A ≤ rcLoopCount hN hM A := by
  calc
    (windingLoopSet hN hM i j A).card ≤
        Finset.univ.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = rcLoopCount hN hM A := by simp [rcLoopCount, loopCount]

end PottsDiscontinuity.Torus
