/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Probability statements use independent p and its true dual parameter. -/
module

public import PottsDiscontinuity.Duality.FiniteDuality
public import PottsDiscontinuity.Duality.RectangleDualCrossing

@[expose] public section

namespace PottsDiscontinuity.FK

open MeasureTheory PottsDiscontinuity.Duality
noncomputable section
attribute [local instance] configurationMeasurableSpace

def rectangleDualBottomTopCrossingEvent (a : LatticeVertex) (w h : ℕ) :
    Set (Configuration (rectangleDualGraph a w h)) :=
  {A | ∃ b ∈ rectangleDualBottomPorts a w h,
    ∃ t ∈ rectangleDualTopPorts a w h,
      ActualConnected (rectangleDualGraph a w h) A b t}

theorem rectangleHorizontalNoncrossing_subset_dualBottomTopCrossing_preimage
    (a : LatticeVertex) (w h : ℕ) :
    (rectangleHorizontalCrossingEvent a w h)ᶜ ⊆
      (rectanglePrimalDualConfigurationEquiv a w h) ⁻¹'
        rectangleDualBottomTopCrossingEvent a w h := by
  intro A hA
  exact rectangleDualBottomTop_of_no_primal_horizontal_crossing a w h A hA

end
end PottsDiscontinuity.FK
