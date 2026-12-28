module

public import DOZZ.FourPoint.Reflected.ChargeShift
public import DOZZ.FourPoint.Reflected.Normalization
import Mathlib.Tactic
import DOZZ.FourPoint.Reflected.CircleTilt
public import DOZZ.FourPoint.Reflected.MassFiniteness
import DOZZ.FourPoint.Reflected.SpatialBoundary
import DOZZ.FourPoint.Reflected.OuterKernelLimit
import DOZZ.FourPoint.Reflected.OuterMassLimit
import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.FourPoint.TaylorKernelMass
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- The actual radial restart scale appearing in the inner mass. -/
def reflected_radial_scale {Ω : Type*} (γ ν h : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) (ω : Ω) : ℝ :=
  Real.exp (γ*Xc ω 0 (-Real.log ‖z‖+h)-γ*ν*(-Real.log ‖z‖+h)-γ^2/2*(-Real.log ‖z‖))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ)
  {q : ℝ} (hq : 0 ≤ q)

include hX hγ hγ₂ hM hq

/-- A fixed exterior disk makes every nonnegative inverse order of rho integrable, without
a total-charge hypothesis. -/
theorem reflected_rho_inverse_expectation_lt_top :
     ∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^(-q) ∂P  < ⊤ := by
  obtain ⟨C, _, hb⟩ := coulomb_inverse_moment_uniform_roots γ α₃ hX hγ hγ₂ hM  ![α₁,α₂]  hq
  rw [show  ∫⁻ ω, rho .. ^(-q) ∂P  =
      ∫⁻ ω, coulombMass .. ^(-q) ∂P by
      apply lintegral_congr_ae
      exact (gmc_rho_eq_coulombMass_ae γ hX hγ hγ₂ hM ..).mono
        fun ω => congrArg fun x  => x^(-q)]
  exact (hb _ (by simp)).trans_lt ENNReal.ofReal_lt_top

/-- The normalized leading Pareto expectation has its genuine finite real limit. -/
theorem reflected_leading_radial_moment_toReal_tendsto {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) (ν : ℝ) {ξ h : ℝ} (hh : 0 ≤ h) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hα₁ : α₁+2*ν-γ/2 < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    Tendsto (fun z  =>
      (∫⁻ ω, ENNReal.ofReal ( reflected_radial_scale γ ν h Xc z ω ^(2*ν/γ))*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal / ‖z‖^(γ*ν))
      (𝓝[≠] 0)
      (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-γ/2) α₂ α₃ ^(-q) ∂P).toReal) := by
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using  (ENNReal.tendsto_toReal (reflected_rho_inverse_expectation_lt_top hX hγ hγ₂ hM (α₁+2*ν-γ/2) α₂ α₃ hq).ne).comp (show Tendsto (fun z  => (∫⁻ ω, ENNReal.ofReal ((reflected_radial_scale γ ν h Xc z ω)^(2*ν/γ))* gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) / ENNReal.ofReal (‖z‖^(γ*ν))) (𝓝[≠] (0 : ℂ)) (𝓝 (∫⁻ ω, rho γ (M ω) (α₁+2*ν-γ/2) α₂ α₃ ^(-q) ∂P)) by
      apply (show Tendsto (fun z  => ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * ν) * Xc ω 0 (-Real.log ‖z‖ + h) - (-Real.log ‖z‖ + h) * (2 * ν) ^ 2 / 2)) * gammaHalfOuterMass .. ^ (-q) ∂P) (nhdsWithin (0 : ℂ) {z  | z ≠ 0}) _ by
          apply (show Tendsto (fun z  => ∫⁻ ω, gammaHalfOuterMass .. ^ (-q) ∂P) _ _ by
              let l := nhdsWithin (0 : ℂ) {z  | z ≠ 0}
              let w  := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-γ / 2, ((α₁ + 2 * ν) : ℝ), α₂]) i|) *
                (4 : ℝ) ^ (-|γ * α₃|)
              let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (w ^ (-q)) *
                M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-q)
              have hgeom : ∀ᶠ z in l, ‖z‖ ≤ 1 ∧ ‖z‖ ^ (1 - ξ) ≤ 1 ∧ ‖z‖ < ‖z‖ ^ (1 - ξ) := by
                filter_upwards [ (show Tendsto (fun z  => ‖z‖) l _ by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one) , self_mem_nhdsWithin] with z hz hz0
                have hr := Real.rpow_le_rpow (norm_nonneg z) hz.le (sub_nonneg.mpr hξ1.le)
                have hs := Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
                  (by linarith : 1 - ξ < 1)
                exact ⟨hz.le, by simp_all,
                  by simp_all⟩
              exact tendsto_lintegral_filter_of_dominated_convergence' G (by
                  obtain ⟨M', hM', _, heq⟩ := equatorGFF_GMC_measurable_version hX hγ hγ₂ hM
                  filter_upwards [hgeom] with z hz
                  apply (((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
                                 (gammaHalfKernel_measurable γ z ((α₁ + 2 * ν) : ℝ) α₂ α₃)).indicator
                                 (isClosed_le continuous_const continuous_norm).measurableSet)).comp hM').pow_const (-q)).aemeasurable.congr
                  filter_upwards [heq,
                    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
                    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω he h0 h1
                  dsimp only [Function.comp_def]
                  rw [← he, reflected_outerMass_eq_kernel_integral γ ((α₁ + 2 * ν) : ℝ) α₂ α₃ h0 h1 ξ hz.2.2, lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]) (by
                  filter_upwards [hgeom] with z hz
                  apply Eventually.of_forall
                  intro ω
                  have hlow := reflected_outerMass_fixed_disk_lower (γ := γ) (M ω) ((α₁ + 2 * ν) : ℝ) α₂ α₃ hz.1 hz.2.1
                  have hh : gammaHalfOuterMass γ ((α₁ + 2 * ν) : ℝ) α₂ α₃ (M ω) z ξ ^ (-q) ≤
                      (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
                    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
                    gcongr
                  rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
                      let _ := hM.1 ω
                      simp),
                    ENNReal.ofReal_rpow_of_pos (by positivity)] at hh) (by
                  obtain ⟨C, _, hb⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
                  dsimp only [G]
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2)) (by
                  filter_upwards [(by
                      filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
                        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1,
                        reflected_rho_ae_finite γ hX hγ hγ₂ hM hα₁ hα₂ hα₃] with ω h0 h1 hf
                      show Tendsto (fun z : ℂ => gammaHalfOuterMass γ ((α₁ + 2 * ν) : ℝ) α₂ α₃ ((M ω) : Measure ℂ) z ξ) (nhdsWithin (0 : ℂ) {z  | z ≠ 0}) (nhds (rho γ ((M ω) : Measure ℂ) (((α₁ + 2 * ν) : ℝ) - γ / 2) α₂ α₃))
                      have heq := reflected_zero_kernel_integral_eq_rho γ ((α₁ + 2 * ν) : ℝ) α₂ α₃ h0 h1
                      have ht := reflected_outer_kernel_integral_tendsto γ ((α₁ + 2 * ν) : ℝ) α₂ α₃ hξ hξ1 h0 (by grind)
                      rw [heq] at ht
                      apply ht.congr'
                      filter_upwards [(show Tendsto (fun z  => ‖z‖)
                          _ _ by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
                      exact (reflected_outerMass_eq_kernel_integral (z := z) γ ((α₁ + 2 * ν) : ℝ) α₂ α₃ h0 h1 ξ (by
                          have hh := Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.mpr hz0) hz
                            (by linarith : 1 - ξ < 1)
                          simp_all)).symm)] with ω ht
                  exact ENNReal.continuous_rpow_const.tendsto _ |>.comp ht)).congr'
          filter_upwards [(show Tendsto .. by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz0
          have hp  := norm_pos_iff.mpr hz0
          exact (reflected_outerMass_circle_tilt γ _ α₁ _ α₂ α₃ z hX hγ hγ₂ hM hc q (by
              grind [Real.log_nonpos]) (by positivity) ((show Real.exp _ ≤ ‖z‖ by
              have hb : -(-Real.log ‖z‖ + h) ≤ Real.log ‖z‖ := by linarith
              simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hb).trans (by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hz.le
                (by linarith : 1 - ξ ≤ 1)))).symm).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [show (∫⁻ ω, ENNReal.ofReal ((reflected_radial_scale γ ν h ..)^(2*ν/γ))*(fun ω => gammaHalfOuterMass .. ^ (-q)) ω ∂P) = ENNReal.ofReal (‖z‖^(γ*ν)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2))*(fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q)) ω ∂P by
          have hn  := norm_pos_iff.mpr hz
          have he ω :  reflected_radial_scale γ ν h Xc z ω ^(2*ν/γ) =
              ‖z‖^(γ*ν)*Real.exp
                (2*ν*Xc ω 0 (-Real.log ‖z‖+h)-(-Real.log ‖z‖+h)*(2*ν)^2/2) := by
            grind [reflected_radial_scale, reflected_radial_tilt_identity, reflected_log_radius_power]
          grind [ENNReal.ofReal_mul, Real.rpow_nonneg, mul_assoc, lintegral_const_mul', ENNReal.ofReal_ne_top]]
      symm
      rw [mul_comm _]
      exact ENNReal.mul_div_cancel_right (by positivity) ENNReal.ofReal_ne_top)

end DOZZ.Proofs
