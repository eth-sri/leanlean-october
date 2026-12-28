module

public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GFFStructure.DiskGreenKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The forward conditioned candidate and reversed stopped prefix, in the half ordering of
`DOZZ.twoSidedConditionedValue`. -/
def williamsSplitPaths (ν : ℝ) (p : BrownianPath) :
    BrownianPath × BrownianPath :=
  ((williamsReversedMark ν p).2, (williamsReversedMark ν p).1.2.2)

/-- At every original nonnegative time, the maximum-centered two-sided path reconstructs
the original drifted path minus its marked height. This is a deterministic identity. -/
theorem williams_split_value (ν : ℝ) (p : BrownianPath) (t : ℝ≥0) :
    twoSidedConditionedValue (fun _ : Unit => williamsSplitPaths ν p) ()
      (t -  driftedBrownianMaximumTime ν p ) =
        p t - ν * t - driftedBrownianMaximum ν p := by
  let σ := driftedBrownianMaximumTime ν p
  by_cases hst : σ ≤ t
  · have hs : 0 ≤ (t : ℝ) - (σ : ℝ) := sub_nonneg.mpr (by assumption)
    have he : σ +  NNReal.mk _ hs  = t := by
      apply NNReal.eq
      simp
    rw [twoSidedConditionedValue, dite_eq_left hs]
    change p (σ +  NNReal.mk _ hs ) -
      ν * ((σ +  NNReal.mk _ hs  : _) : ℝ) -
        _ = _
    grind
  · have hts : t < σ := lt_of_not_ge hst
    have hs : ¬ 0 ≤ (t : ℝ) - (σ : ℝ) := not_le.mpr
      (sub_neg.mpr (by assumption))
    have hnn : 0 ≤ -((t : ℝ) - (σ : ℝ)) := by
      linarith
    change twoSidedConditionedValue _ _
      (_ - (σ : ℝ)) = _
    rw [twoSidedConditionedValue, dite_eq_right hs]
    change (stopBrownianPath (⟨_, by fun_prop⟩ : BrownianPath) σ)
      (σ - min (NNReal.mk _ hnn) σ) -
        driftedBrownianMaximum .. = _
    rw [show  NNReal.mk _ hnn  = σ - t by
        apply NNReal.eq
        rw [NNReal.coe_sub hts.le]
        simp, min_eq_left tsub_le_self, tsub_tsub_cancel_of_le hts.le]
    change _ - _ - driftedBrownianMaximum .. = _
    grind

end DOZZ.Proofs
