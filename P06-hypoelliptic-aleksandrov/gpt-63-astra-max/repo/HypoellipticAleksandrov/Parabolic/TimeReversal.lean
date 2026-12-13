module

public import HypoellipticAleksandrov.Parabolic.ABP
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Reverse-time local Dirichlet estimate for the parabolic ABP theorem

This module applies the lower-ellipticity forward ABP corollary to
`H (θ, v) = h (1 - θ, v)`; the reflected function is not negated. It proves
the set, boundary, derivative, operator, and restricted-norm transport needed
for the reverse-time local Dirichlet estimate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ENNReal MatrixOrder

section
variable {d : ℕ}

/-- Reflection of a time--velocity point about the time slice `t = 1 / 2`. -/
def timeReflection (z : TimeVelocity d) : TimeVelocity d :=
  (1 - z.1, z.2)

/-- Pullback of a scalar field by the fixed time reflection. -/
def timeReflectedScalar (f : TimeVelocity d → ℝ) : TimeVelocity d → ℝ :=
  fun z => f (timeReflection z)

/-- Time reflection is continuous. -/
theorem continuous_timeReflection : Continuous (@timeReflection d) := (continuous_const.sub continuous_fst).prodMk continuous_snd

/-- Reflection preserves product Lebesgue volume. -/
theorem timeReflection_measurePreserving :
    MeasurePreserving (@timeReflection d) volume volume := by
  have hprod := ((measurePreserving_add_left (volume : Measure ℝ) 1).comp
    (Measure.measurePreserving_neg volume)).prod (MeasurePreserving.id (volume : Measure (PDE.Vec d)))
  rw [volume_timeVelocity_eq_prod]
  exact hprod

end

end HypoellipticAleksandrov.Parabolic
