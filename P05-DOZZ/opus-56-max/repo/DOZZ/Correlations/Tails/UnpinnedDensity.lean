module

public import DOZZ.Correlations.Tails.OffCenterWickCopy
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Tails.OffCenterCircleLaw
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The original and unpinned second moments at local circle coordinates. -/
theorem local_circle_second_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {z : ℂ} (hz : 2 ≤ ‖z‖) (p : localCircle) :
     ∫ ω, Xc ω (z+p.val.1) p.val.2 ^ 2 ∂P  =
        p.val.2 + 2 * Real.log ‖z+p.val.1‖ ∧
       ∫ ω, (Xc ω (z+p.val.1) p.val.2 - Xc ω z 0) ^ 2 ∂P  = p.val.2 := by
  let  := hX.1
  obtain ⟨hG, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hO := offCenter_circle_self_covariance hz hX hc p
  have hU := offCenter_unpinned_circle_covariance hz p hX hc p
  rw [local_circle_self_potential] at hU
  simp only [covariance, hm] at hO
  simp only [covariance, show  ∫ ω, Xc ω (z+p.val.1) p.val.2 - Xc ω z 0 ∂P  = 0 by
      rw [integral_sub ((hc.2.1 _ _).integrable (by norm_num))
        ((hc.2.1 _ _).integrable (by norm_num)), hm, hm, sub_self]] at hU
  grind

end DOZZ.Proofs
