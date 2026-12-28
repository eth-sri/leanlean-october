module

public import DOZZ.Correlations.SeparatedTail.SingularMoment
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Correlations.Tails.MultiplierVariation
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import DOZZ.Brownian.LastExitShiftLaw
public import DOZZ.Brownian.TwoSided.InverseMoments
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Correlations.Tails.FirstOrderSingularError
public import DOZZ.Correlations.Tails.CopiedMultiplierParameter
public import DOZZ.Correlations.Tails.ParameterIntegralLimit

@[expose] public noncomputable section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (ω : Ω)

/-- The literal extended-real insertion mass is dominated by the bare singular mass. -/
theorem separatedTail_localSingularMass_le (M : Ω → Measure ℂ) (F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) {S : ℝ≥0∞} (hS : S ≠ ⊤) (hF : ∀ x, ENNReal.ofReal (F x) ≤ S) :
    localSingularMass M F z γ α ω ≤ S * weightedGmcBallMass γ (M ω) α z 1 := by
  classical
  unfold localSingularMass weightedGmcBallMass
  rw [← lintegral_const_mul' S _ hS, ← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ ball z 1
  · simpa only [hx, ite_true, Set.indicator_of_mem] using
      mul_le_mul_left (hF x) ((ENNReal.ofReal ‖x-z‖).rpow (-γ*α))
  simp_all

/-- The first-order coefficient is absorbed by a pure exponential of the pin correction. -/
theorem polynomial_pin_envelope_le {D d s : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    (d+s*(D+4))*Real.exp (D+4) ≤
       (d+5*s)*Real.exp 4 *Real.exp (2*D) := by
  have he  := Real.one_le_exp hD
  have hDe : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hc : d+s*(D+4) ≤ (d+5*s)*Real.exp D := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans_eq (by
          simp_rw [mul_assoc, ← Real.exp_add]
          ring_nf)

/-- Last-exit ordering implies ordering of the retained reflection masses. -/
theorem reflection_cut_mass_le_of_last_exit_le (γ : ℝ) {c d : ℝ} {B : Ω → BrownianPath × BrownianPath} (Z : Ω → Measure ℝ) (hcd : negativeLastExitTime (B ω).2 c ≤ negativeLastExitTime (B ω).2 d) :
    twoSidedReflectionCutMass γ c B Z ω ≤ twoSidedReflectionCutMass γ d B Z ω := by
  have ht : (negativeLastExitTime .. : ℝ) ≤
      (negativeLastExitTime .. : ℝ) := hcd
  unfold twoSidedReflectionCutMass
  apply lintegral_mono
  intro s
  beta_reduce
  split_ifs with hc hd
  · simp
  · linarith
  · positivity
  positivity

/-- Multiplying a compact test by a bounded continuous coefficient's exponential. -/
def exponentialParameterTest
    (f c : BoundedContinuousFunction ℂ ℝ) (t : ℝ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x * Real.exp (c x * t))
    (f.continuous.mul (c.continuous.mul continuous_const).rexp)
    (‖f‖ * Real.exp (‖c‖ * |t|)) (fun x => by
      rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (f.norm_coe_le_norm x) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (norm_nonneg _)
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by
          simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm x) (abs_nonneg t)))

end DOZZ.Proofs
