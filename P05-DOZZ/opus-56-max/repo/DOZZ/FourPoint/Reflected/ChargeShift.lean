module

public import DOZZ.FourPoint.Reflected.CircleTilt
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.Tactic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.DualCrossingL

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

variable (γ a α₁ m α₂ α₃ : ℝ) {x : ℂ} (z : ℂ)

/-- Outside the tilting circle, its exponential density is the exact zero-root ratio power. -/
theorem reflected_circle_density_outside (hx : 0 < ‖x‖) (hm : Real.exp (-m) ≤ ‖x‖) :
    Real.exp (γ * a * (Real.log (normPlus x) - Real.log (max (Real.exp (-m)) ‖x‖))) =
      (normPlus x / ‖x‖) ^ (γ * a) := by
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  rw [max_eq_right hm, Real.rpow_def_of_pos (by positivity), Real.log_div hp.ne' hx.ne']
  ring_nf

/-- The density changes the first ordinary charge and retains the moving degenerate root. -/
theorem reflected_coulombWeight_charge_shift (hx : x ≠ 0) :
    ENNReal.ofReal ((normPlus x / ‖x‖) ^ (γ * a)) *
      coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ x =
        coulombWeight γ ![-γ / 2, α₁ + a, α₂] ![z, 0, 1] α₃ x := by
  have hd : 0 < normPlus x / ‖x‖ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) (norm_pos_iff.mpr hx)
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one, sub_zero]
  rw [ fun e => coulombWeight_rpow_ofReal e hd ,  fun e => coulombWeight_rpow_ofReal e hd , show γ * (α₁ + a) = γ * a + γ * α₁ by ring, Real.rpow_add hd, ENNReal.ofReal_mul (by positivity)]
  ring

/-- The retained mass is a measurable functional of the measure, with no spatial clipping. -/
theorem reflected_outerMass_measure_measurable (ξ : ℝ) :
    Measurable  fun μ  => gammaHalfOuterMass γ α₁ α₂ α₃ μ z ξ  := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hh := Measure.measurable_lintegral
    ((measurable_coulombWeight ![-γ / 2, α₁, α₂] γ ![z, 0, 1] α₃).indicator hD)
  measurability

/-- Exact Cameron-Martin identification of the inverse outer moment at arbitrary real circle time. -/
theorem reflected_outerMass_circle_tilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {ξ : ℝ} (q : ℝ) (hm : 0 ≤ m) (hr : 0 < ‖z‖ ^ (1 - ξ)) (houtside : Real.exp (-m) ≤ ‖z‖ ^ (1 - ξ)) :
     ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Xc ω 0 m - m * a ^ 2 / 2)) *
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P  =
      ∫⁻ ω, gammaHalfOuterMass γ (α₁ + a) α₂ α₃ (M ω) z ξ ^ (-q) ∂P := by
  rw [reflected_lintegral_circleTilt hm hX hγ hγ₂ hM hXc a ((reflected_outerMass_measure_measurable ..).pow_const _)]
  apply lintegral_congr
  intro ω
  rw [show gammaHalfOuterMass .. = gammaHalfOuterMass γ _ α₂ α₃ (M ω) z ξ by
      have hD : MeasurableSet ({x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖} : Set ℂ) := (isClosed_le continuous_const continuous_norm).measurableSet
      unfold gammaHalfOuterMass
      rw [restrict_withDensity hD,
        coulombMass_eq_lintegral_coulombWeight,
        lintegral_withDensity_eq_lintegral_mul _ (by
          unfold normPlus
          fun_prop) (measurable_coulombWeight ..),
        coulombMass_eq_lintegral_coulombWeight]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hD] with x hx
      have hn : 0 < ‖x‖ := hr.trans_le hx
      dsimp only [Pi.mul_apply]
      rw [reflected_circle_density_outside γ a m hn (houtside.trans hx)]
      exact reflected_coulombWeight_charge_shift γ a α₁ α₂ α₃ z (norm_pos_iff.mp hn)]

end DOZZ.Proofs
