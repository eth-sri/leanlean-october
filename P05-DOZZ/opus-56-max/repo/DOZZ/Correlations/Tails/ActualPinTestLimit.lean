module

public import DOZZ.Correlations.Tails.ProbabilityPullback
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.GFFStructure.HarmonicMoments

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

/-- Gaussian marginal moments control exponential moments of a pin difference even when
its two operands are correlated. -/
theorem pin_difference_exp_abs_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U V : Ω → ℝ)
    (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P)
    (hmU :  ∫ ω, U ω ∂P  = 0) (hmV :  ∫ ω, V ω ∂P  = 0) (l : ℝ) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω-V ω|)) ∂P  < ⊤ := by
  let a := max l 0
  have hpoint ω : ENNReal.ofReal (Real.exp (l*|U ω-V ω|)) ≤
      ENNReal.ofReal (Real.exp (a*|U ω|)) * ENNReal.ofReal (Real.exp (a*|V ω|)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_left (abs_sub ..) (le_max_right ..)).trans_eq (by ring))
  exact ((lintegral_mono hpoint).trans
    (gaussian_product_lintegral_exp_abs_le a hU hV hmU hmV le_rfl le_rfl)).trans_lt ENNReal.ofReal_lt_top

end DOZZ.Proofs
