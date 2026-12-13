module
public import MathCollab.Density.DetectorBlockExpansion
public import MathCollab.Density.DetectorFamilyScales

@[expose] public section

open Real Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density

def densityAmbient (T : ℝ) : ℝ := 32*T*(Real.log T)^2

end MathCollab.Density
