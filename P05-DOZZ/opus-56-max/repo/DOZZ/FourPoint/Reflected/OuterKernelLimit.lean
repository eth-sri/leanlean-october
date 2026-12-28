module

public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic
import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- The moving exterior integral converges whenever its zero-kernel mass is finite. -/
theorem reflected_outer_kernel_integral_tendsto (γ α₁ α₂ α₃ : ℝ) {ξ : ℝ} {μ : Measure ℂ} (hξ : 0 < ξ) (hξ₁ : ξ < 1) (h0 : μ {0} = 0) (hfin :  ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ  ≠ ⊤) :
    Tendsto (fun z  => ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ)
      (nhdsWithin 0 {z  | z ≠ 0})
      (nhds (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ)) := by
  let l := nhdsWithin (0 : ℂ) {z  | z ≠ 0}
  let F : ℂ → ℂ → ℝ≥0∞ := fun z =>
    {x  | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}.indicator
      fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let C := ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 / 2))
  let G (x : ℂ) := C * ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)
  have hnorm : Tendsto (fun z  => ‖z‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hmeas z : Measurable (F z) := (ENNReal.measurable_ofReal.comp (gammaHalfKernel_measurable ..)).indicator
             (by measurability)
  have hx0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simp_all
  have hradius : Tendsto (fun z  => ‖z‖ ^ (1 - ξ)) l (nhds 0) := by
    have he  := sub_pos.mpr hξ₁
    simpa only [Function.comp_def, Real.zero_rpow he.ne'] using ((Real.continuous_rpow_const he.le).tendsto _).comp hnorm
  have ht := tendsto_lintegral_filter_of_dominated_convergence G
    (Filter.Eventually.of_forall hmeas) (by
      filter_upwards [(hnorm.eventually (gt_mem_nhds zero_lt_one)), self_mem_nhdsWithin] with z hz hz0
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : ‖z‖ ^ (1 - ξ) ≤ ‖x‖
      · have hr : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) := by
          have hb := Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz0) hz.le
            (by linarith : 1 - ξ ≤ 1)
          simp_all
        dsimp only [F, G, C]
        rw [Set.indicator_of_mem (show x ∈ _ from hx), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
            have hpow := Real.rpow_le_rpow (norm_nonneg (x - z)) ((norm_sub_le ..).trans (by linarith) : ‖x - z‖ ≤ 2 * ‖x‖) (div_nonneg (sq_nonneg _) (by norm_num) : 0 ≤ γ ^ 2 / 2)
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg x)] at hpow
            unfold gammaHalfKernel
            rw [sub_zero]
            exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by unfold normPlus; positivity) _)) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by ring))
      · dsimp only [F]
        simp_all) (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (by
      filter_upwards [hx0] with x hx
      have hevent  :=
        hradius.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))
      have ht : Tendsto (fun z  => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)) l
          (nhds (ENNReal.ofReal (gammaHalfKernel ..))) := ((ENNReal.continuous_ofReal.comp
                                                          ((((Real.continuous_rpow_const
                                                          (by positivity)).comp
                                                          (by fun_prop) ).mul_const _).div_const _)).tendsto _).mono_left nhdsWithin_le_nhds
      apply ht.congr'
      filter_upwards [hevent] with z hz
      grind [Set.indicator_of_mem])
  have hident z : (∫⁻ x, F z x ∂μ) =
      ∫⁻ x in {x  | _ ≤ ‖x‖},
        _ ∂μ := lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet _
  simpa only [hident] using ht

end DOZZ.Proofs
