module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Geometry.Affine
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Quantitative domain predicates

The compatibility boundedness predicate is retained alongside an explicit
Euclidean-diameter bound for quantitative Sobolev estimates.
-/

@[expose] public section

open scoped Pointwise

namespace PDE

section
variable {d : ℕ} (U : Set (Vec d))
include U

/-- Coordinatewise boundedness, compatible with the existing LIH API. -/
def IsBoundedDomain : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∀ i, |x i| ≤ R

/-- The minimal measurable bounded domain class used by Sobolev integration. -/
def IsSobolevRegularDomain : Prop :=
  MeasurableSet U ∧ IsBoundedDomain U

end

namespace IsSobolevRegularDomain

section
variable {d : ℕ} {U : Set (Vec d)} (hU : IsSobolevRegularDomain U)
include hU

theorem measurableSet :
    MeasurableSet U :=
  hU.1

theorem isBoundedDomain :
    IsBoundedDomain U :=
  hU.2

end

end IsSobolevRegularDomain

namespace HasEuclideanDiameterLE

end HasEuclideanDiameterLE

end PDE
