module

public import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.Correlations.Tails.UnpinnedMeasureIdentification
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- Translation followed by subtraction of the circle pin at the translated center. -/
def translatedField {Ω : Type*} (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) : Ω → Distr :=
  repinField X (fun ω => Xc ω z 0) 1 z

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (z : ℂ)

include hX hc

theorem translated_field_isEquatorGFF : IsEquatorGFF P (translatedField X Xc z) := by
  grind [translatedField, norm_one, Real.log_one, isEquatorGFF_repinField]

theorem translated_field_circleAverage : IsCircleAverage P (translatedField X Xc z)
       fun ω x r => Xc ω (z+x) r - Xc ω z 0  := by
  have hh := isCircleAverage_repinField P X Xc 1 z hX hc one_ne_zero
  rw [show repinCircle Xc _ 1 z =
       fun ω x r => Xc ω (z+x) r - Xc ω z 0  by
      funext ω x r
      simp [repinCircle, add_comm]] at hh
  grind [translatedField, norm_one, Real.log_one]

end DOZZ.Proofs
