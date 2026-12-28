module

public import DOZZ.GFFStructure.HarmonicMoments
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DOZZ.Correlations.Tails.PinWickBound
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import Mathlib.Analysis.Calculus.MeanValue

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace DOZZ.Proofs

/-- Combining a linear multiplier bound with a first-order exponential correction retains
linear decay. This deterministic estimate is applied before the Gaussian moment bound. -/
theorem multiplier_exponential_variation {f f0 t L S D d : ℝ} (hf : |f - f0| ≤ L * d) (hf0 : |f0| ≤ S) (ht : |t| ≤ D * d) (hL : 0 ≤ L) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hD : 0 ≤ D) :
    |f * Real.exp t - f0| ≤ (L + S * D) * Real.exp D * d := by
  have hS  := (abs_nonneg _).trans hf0
  have htD := ht.trans (mul_le_of_le_one_right hD hd1)
  calc
    _ = |(f - f0) * Real.exp t + f0 * (Real.exp t - 1)| := by ring_nf
    _ ≤ _ := ((abs_add_le _ _).trans_eq (by simp)).trans ((add_le_add
(mul_le_mul hf (Real.exp_le_exp.mpr ((le_abs_self t).trans htD)) (Real.exp_nonneg _) (by positivity))
(mul_le_mul hf0 ((exp_sub_one_bound t).trans ((mul_le_mul ht (Real.exp_le_exp.mpr htD)
                      (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)) : _ ≤ D * Real.exp D * d) (abs_nonneg _) hS)).trans_eq (by ring))

end DOZZ.Proofs
