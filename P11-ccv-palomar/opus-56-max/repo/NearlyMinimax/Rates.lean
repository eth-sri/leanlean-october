module

public import NearlyMinimax.Model

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NearlyMinimax

/-- The root-mean-square polynomial exponent. -/
def rateExponent (s d : ℝ) := 2 * (s + 1) / (d + 4)

/-- The logarithmic power in the lower risk scale. -/
def lowerLogPower (s d : ℝ) := (s - 1) / (d + 4)

/-- The common stretched-exponential constant in the paper. -/
def stretchConstant (s d τ) :=
  4 * Real.sqrt (2 * τ * (s - 1) * (d - 4 * s) / (d + 4) ^ 3)

end NearlyMinimax
