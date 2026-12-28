module

public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.LeadingRadialMoment
import Mathlib.Tactic
import DOZZ.FourPoint.Reflected.SourceParetoWeights
import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
import DOZZ.FourPoint.Dual.OuterInverseGuard
import DOZZ.FourPoint.Reflected.Normalization
import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
import DOZZ.FourPoint.Reflected.ChargeShift
import DOZZ.FourPoint.Reflected.MassFiniteness
import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (γ ν : ℝ) (Xc : Ω → ℂ → ℝ → ℝ) (h : ℝ)

/-- On the punctured plane the exponential scale equals the literal quadratic restart. -/
theorem dual_radial_scale_eq_restart {z : ℂ} (hz : z ≠ 0) (ω : Ω) :
    dual_radial_scale γ ν h Xc z ω = ‖z‖ ^ (2 : ℝ) *
      Real.exp (γ * (Xc ω 0 (-Real.log ‖z‖ + h) - ν * (-Real.log ‖z‖ + h))) := by
  unfold dual_radial_scale
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz), ← Real.exp_add]
  ring_nf

/-- The normalized leading Pareto expectation has its genuine finite real limit. -/
theorem dual_leading_radial_moment_toReal_tendsto [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hc : IsCircleAverage P X Xc) (α₁ : ℝ) {α₂ α₃ ξ q : ℝ} (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hq : 0 ≤ q) (hα₁ : α₁+2*ν-2/γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z  =>
      (∫⁻ ω, ENNReal.ofReal ( dual_radial_scale γ ν h Xc z ω ^(2*ν/γ))*
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal / ‖z‖^( 4/γ *ν))
      (𝓝[≠] 0)
      (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-2/γ) α₂ α₃ ^(-q) ∂P).toReal) := by
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using  (ENNReal.tendsto_toReal (reflected_rho_inverse_expectation_lt_top hX hγ hγ₂ hM (α₁+2*ν-2/γ) α₂ α₃ hq).ne).comp (show Tendsto (fun z  => (∫⁻ ω, ENNReal.ofReal ((dual_radial_scale γ ν h Xc z ω)^(2*ν/γ))* dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) / ENNReal.ofReal (‖z‖^((4/γ)*ν))) (𝓝[≠] (0 : ℂ)) (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-2/γ) α₂ α₃ ^(-q) ∂P)) by
      apply (show Tendsto (fun z  => ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * ν) * Xc ω 0 (-Real.log ‖z‖ + h) - (-Real.log ‖z‖ + h) * (2 * ν) ^ 2 / 2)) * dualOuterMass .. ^ (-q) ∂P) (nhdsWithin (0 : ℂ) {z  | z ≠ 0}) _ by
          apply (show Tendsto (fun z  => ∫⁻ ω, dualOuterMass .. ^ (-q) ∂P) _ _ by
              let l := nhdsWithin (0 : ℂ) {z  | z ≠ 0}
              let w  := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-2 / γ, ((α₁ + 2 * ν) : ℝ), α₂]) i|) *
                (4 : ℝ) ^ (-|γ * α₃|)
              have hgeom : ∀ᶠ z in l, ‖z‖ ≤ 1 ∧ ‖z‖ ^ (1 - ξ) ≤ 1 ∧ ‖z‖ < ‖z‖ ^ (1 - ξ) := by
                filter_upwards [ (show Tendsto (fun z  => ‖z‖) l _ by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one) , self_mem_nhdsWithin] with z hz hz0
                have hr := Real.rpow_le_rpow (norm_nonneg z) hz.le (sub_nonneg.mpr hξ1.le)
                have hs := Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
                  (by linarith : 1 - ξ < 1)
                exact ⟨hz.le, by simp_all,
                  by simp_all⟩
              exact tendsto_lintegral_filter_of_dominated_convergence' _ (by
                  obtain ⟨M', hM', _, heq⟩ := equatorGFF_GMC_measurable_version hX hγ hγ₂ hM
                  filter_upwards [hgeom] with z hz
                  apply (((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
                                 (dual_kernel_measurable γ (α₁ + 2 * ν) α₂ α₃ z)).indicator
                                 (isClosed_le continuous_const continuous_norm).measurableSet)).comp hM').pow_const (-q)).aemeasurable.congr
                  filter_upwards [heq,
                    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
                    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω he h0 h1
                  dsimp only [Function.comp_def]
                  rw [← he, dual_outerMass_eq_kernel_integral γ (α₁ + 2 * ν) α₂ ξ α₃ hγ.ne' z h0 h1 hz.2.2, lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]) (by
                  filter_upwards [hgeom] with z hz
                  apply Eventually.of_forall
                  intro ω
                  have hlow := dual_outerMass_fixed_disk_lower γ (α₁ + 2 * ν) α₂ α₃ (M ω) hz.1 hz.2.1
                  have hh : dualOuterMass γ (α₁ + 2 * ν) α₂ α₃ (M ω) z ξ ^ (-q) ≤
                      (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
                    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
                    gcongr
                  rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
                      let _ := hM.1 ω
                      simp),
                    ENNReal.ofReal_rpow_of_pos (by positivity)] at hh) (by
                  obtain ⟨C, _, hb⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2)) (by
                  filter_upwards [(by
                      filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
                        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1,
                        reflected_rho_ae_finite γ hX hγ hγ₂ hM hα₁ hα₂ hα₃] with ω h0 h1 hf
                      show Tendsto (fun z  => dualOuterMass γ (α₁ + 2 * ν) α₂ α₃ (M ω) z ξ) (nhdsWithin (0 : ℂ) {z  | z ≠ 0}) (nhds (rho γ (M ω) ((α₁ + 2 * ν) - 2 / γ) α₂ α₃))
                      have heq := dual_zero_kernel_integral_eq_rho γ (α₁ + 2 * ν) α₂ α₃ hγ.ne' h0 h1
                      have ht := dual_outer_kernel_integral_tendsto γ (α₁ + 2 * ν) α₂ ξ α₃ hγ.ne' h0 hξ hξ1 (by grind)
                      rw [heq] at ht
                      apply ht.congr'
                      filter_upwards [(show Tendsto (fun z  => ‖z‖)
                          _ _ by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
                      exact (dual_outerMass_eq_kernel_integral γ (α₁ + 2 * ν) α₂ ξ α₃ hγ.ne' z h0 h1 (by
                          have hh := Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
                            (by linarith : 1 - ξ < 1)
                          simp_all)).symm)] with ω ht
                  exact ENNReal.continuous_rpow_const.tendsto _ |>.comp ht)).congr'
          filter_upwards [(show Tendsto .. by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
          have hp  := norm_pos_iff.mpr hz0
          exact (dual_outerMass_circle_tilt hX hγ hγ₂ hM hc _ _ α₁ α₂ α₃ q (by
              grind [Real.log_nonpos]) (by positivity) ((show Real.exp _ ≤ ‖z‖ by
              have hb : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
              simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hb).trans (by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hz.le
                (by linarith : 1 - ξ ≤ 1)))).symm).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [show (∫⁻ ω, ENNReal.ofReal ((dual_radial_scale γ ν h ..)^(2*ν/γ))*(fun ω => dualOuterMass .. ^ (-q)) ω ∂P) = ENNReal.ofReal (‖z‖^((4/γ)*ν)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2))*(fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q)) ω ∂P by
          have he ω :  dual_radial_scale γ ν h Xc z ω ^(2*ν/γ) =
              ‖z‖^( 4/γ *ν)*Real.exp
                (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2) := by
            dsimp only [dual_radial_scale]
            rw [← Real.exp_mul, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), ← Real.exp_add]
            grind
          grind [ENNReal.ofReal_mul, Real.rpow_nonneg, mul_assoc, lintegral_const_mul', ENNReal.ofReal_ne_top]]
      symm
      rw [mul_comm _]
      exact ENNReal.mul_div_cancel_right (by positivity) ENNReal.ofReal_ne_top)

end DOZZ.Proofs
