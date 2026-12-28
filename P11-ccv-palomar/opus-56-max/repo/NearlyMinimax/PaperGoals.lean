module

public import NearlyMinimax.Rates

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NearlyMinimax

/-- Only the open extension domain varies; the numerical model constants stay fixed. -/
structure ExtensionDomain (d : ℕ) where
  carrier : Set (Covariate d)
  isOpen : IsOpen carrier
  cube_subset : unitCube d ⊆ carrier

def ModelConstants.originalDomain (C : ModelConstants d) : ExtensionDomain d :=
  ⟨C.domain, C.domain_open, C.cube_subset⟩

def ModelConstants.withDomain (C : ModelConstants d)
    (U : ExtensionDomain d) :=
  { C with domain := U.carrier, domain_open := U.isOpen, cube_subset := U.cube_subset }

def highSmoothnessRegime (C : ModelConstants d) :=
  1 < C.smoothness ∧ 4 * C.smoothness < d

/-- The density-ratio parameter in (main-constants). -/
def paperTau (C : ModelConstants d) :=
  Real.log ((Real.sqrt C.densityUpper + Real.sqrt C.densityLower) /
    (Real.sqrt C.densityUpper - Real.sqrt C.densityLower))

def paperPolynomialDimension (C : ModelConstants d) :=
  Nat.choose (d + C.order) d

def paperLogGap (C : ModelConstants d) :=
  d * (paperPolynomialDimension C - 1 / 2) / ((d : ℝ) + 4)

/-- Exactly the displayed lower scale `Psi_n`. -/
def paperRiskScale (C : ModelConstants d) (n : ℕ) :=
  n ^ (-rateExponent C.smoothness d) *
    Real.exp (-stretchConstant C.smoothness d (paperTau C) * Real.sqrt (Real.log n)) *
    Real.log n ^ lowerLogPower C.smoothness d

def lowSmoothnessScale (s : ℝ) (d n : ℕ) :=
  max ((n : ℝ) ^ (-(1 / 2 : ℝ))) (n ^ (-(4 * s / (d + 4 * s))))

end NearlyMinimax
