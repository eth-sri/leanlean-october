module
public import MathCollab.Density.DetectorIdentity
public import MathCollab.Density.MollifierBound
public import MathCollab.Density.ZeroSeparation
public import MathCollab.Density.LargeValues

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density

/-- The normalized critical-line integral in the proved detector identity. -/
def detectorIntegral (ρ : ℂ) (X Y : ℝ) : ℂ :=
  (((1/(2*Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
    detectorKernel ρ X Y (((1/2-ρ.re : ℝ) : ℂ)+(t : ℂ)*I))

end MathCollab.Density
