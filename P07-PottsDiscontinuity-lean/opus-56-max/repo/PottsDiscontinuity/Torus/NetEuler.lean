module

public import PottsDiscontinuity.Torus.DiamondIntersectionLocality
public import PottsDiscontinuity.Torus.RibbonIntersectionBoundary

/-!
# Winding nets and the torus Euler relation

A net is a single actual open cluster carrying two conserved rational one-cycles
with independent lifted winding classes. The full cellular homology calculation
identifies those classes with the two displacement coordinates. The cellular
intersection criterion and cluster localization prove the net/handle equivalence.
-/

@[expose] public section

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

/-- The determinant of the two lifted displacement classes. -/
def diamondWindingDeterminant (A : RCConfig N M) (f g : OpenDiamondEdge A → ℚ) : ℚ :=
  diamondHorizontalDisplacement A f * diamondVerticalDisplacement A g -
    diamondVerticalDisplacement A f * diamondHorizontalDisplacement A g

theorem ribbonIntersection_eq_zero_iff_windingDeterminant_zero (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) (f g : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A f g = 0 ↔ diamondWindingDeterminant A f.val g.val = 0 := by
  have he := ribbonIntersection_mul_area_subgraph hN hM hNp hMp A f g
  have hn : (N * M : ℚ) ≠ 0 := by positivity
  grind [diamondWindingDeterminant]

end PottsDiscontinuity.Torus
