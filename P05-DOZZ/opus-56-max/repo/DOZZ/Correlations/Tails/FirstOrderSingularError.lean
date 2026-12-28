module

public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory
open scoped ENNReal

namespace DOZZ.Proofs

/-- Integrating the pointwise estimate gives the exact improved-charge dominating mass. -/
theorem first_order_singular_mass_le {γ α C : ℝ} (hγ : γ ≠ 0) (hC : 0 ≤ C) {e : ℂ → ℝ} {ρ : ℝ} (he : ∀ x ∈ Metric.ball 0 ρ, |e x| ≤ C * ‖x‖) {μ : Measure ℂ} :
     ∫⁻ x in Metric.ball 0 ρ,
      ENNReal.ofReal |e x| *  ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ  ≤
      ENNReal.ofReal C * weightedGmcBallMass γ μ (α-1/γ) 0 ρ := by
  calc
    _ ≤ ∫⁻ x in Metric.ball 0 ρ,
        ENNReal.ofReal C *  ENNReal.ofReal ‖x‖ ^(-γ*(α-1/γ)) ∂μ := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro x hx
      have he :=  he x hx 
      by_cases hx : x = 0
      · simp_all
      · have hne  := ne_of_gt (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx))
        calc
          _ ≤ ENNReal.ofReal C *  ENNReal.ofReal ‖x‖ ^(1+ -γ*α ) := (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl).trans_eq (by grind [ENNReal.ofReal_mul, ENNReal.rpow_add, ENNReal.ofReal_ne_top, ENNReal.rpow_one, mul_assoc])
          _ = _ := by
            grind
    _ = _ := by
      simp [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weightedGmcBallMass]

end DOZZ.Proofs
