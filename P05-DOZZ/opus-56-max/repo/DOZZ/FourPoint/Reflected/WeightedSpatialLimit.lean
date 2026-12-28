module

public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.FourPoint.Reflected.FreezingInput
import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.Tactic
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.SpatialComparisonLimit
public import DOZZ.FourPoint.Reflected.IndependentRegroup

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable (γ : ℝ) (μ : Measure ℂ) {U : Set ℂ} (hU : MeasurableSet U)

/-- Deleting a small disk has order r^(4−γα₁), with no missing logarithmic endpoint. -/
theorem dual_deleted_disk_spatial_bound {α₁ : ℝ} (α₂ α₃ : ℝ) (hβ : γ * α₁ < 4) :
    ∃ C , 0 < C ∧ ∀ r , 0 < r → r ≤ 1 / 2 →
       ∫⁻ x in Metric.ball 0 r,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂gmcReferenceMeasure  ≤
          ENNReal.ofReal (C * r ^ (4 - γ * α₁)) := by
  obtain ⟨C₀, hC₀, hb⟩ := planar_radial_ball_bound (a := 2 - γ * α₁) (by linarith)
  refine ⟨(2 : ℝ) ^ |γ * α₂| * C₀, by positivity, ?_⟩
  intro r hr hr₁
  have hd : Measurable  fun x  => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))  := by
    unfold normPlus
    fun_prop
  have hk : Measurable  fun x => ENNReal.ofReal _  :=
    ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ 0)
  rw [gmcReferenceMeasure, restrict_withDensity measurableSet_ball,
    lintegral_withDensity_eq_lintegral_mul _ hd hk]
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ |γ * α₂|) * ENNReal.ofReal (C₀ * r ^ ( 2 - γ * α₁  + 2)) := LE.le.trans (by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hn  := (by simp_all : ‖x‖ < r).trans_le hr₁
          have hplus : normPlus x = 1 := max_eq_left (by linarith)
          simp only [Pi.mul_apply, hplus, Real.one_rpow, ENNReal.ofReal_one, one_mul]
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (show dualFusionKernel .. ≤ (2 : ℝ) ^ |γ * α₂| * ‖x‖ ^ (2 - γ * α₁) by
              by_cases hx0 : x = 0
              · subst x
                simp [dualFusionKernel]
                positivity
              have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              have hdlo :  1 / 2  ≤ ‖x - 1‖ := by
                have h := norm_sub_norm_le (1 : ℂ) x
                grind [norm_one, norm_sub_rev]
              have hdhi : ‖x - 1‖ ≤ 2 := by
                grind [norm_sub_le, norm_one]
              have hu := coulombWeight_rpow_le (by linarith)
                (by linarith) hdhi (-(γ * α₂))
              simp only [abs_neg] at hu
              have he : dualFusionKernel γ α₁ α₂ α₃ 0 x =
                  ‖x‖ ^ (2 - γ * α₁) * ‖x - 1‖ ^ (-(γ * α₂)) := by
                unfold dualFusionKernel normPlus
                rw [sub_zero, max_eq_left (by linarith), Real.one_rpow, mul_one,
                  Real.rpow_sub hp, Real.rpow_two, Real.rpow_neg (norm_nonneg _)]
                ring
              rw [he]
              exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))) ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (by simpa using hb 0 r hr)))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      ring_nf

include hU

/-- A compact test supported in a measurable region has the same weighted mass on that
region and on the whole plane, for arbitrary nonnegative weights. -/
theorem reflected_supported_test_lintegral {f : BoundedContinuousFunction ℂ ℝ} (hfU : tsupport f ⊆ U) {w : ℂ → ℝ≥0∞} :
     ∫⁻ x in U, ENNReal.ofReal (f x)*w x ∂μ  = ∫⁻ x, ENNReal.ofReal (f x)*w x ∂μ := by
  rw [← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · have hf  := image_eq_zero_of_notMem_tsupport fun hs => hx (hfU hs)
    simp_all

/-- The constructed unweighted spatial convergence transfers to each actual radial path
and lateral sample by changing the measure. No finiteness assumption on the full mass is needed. -/
theorem reflected_global_spatial_mass_limit (a : TwoSidedPath) {w : ℂ → ℝ} (hw : Measurable w) {g : ℕ → BoundedContinuousFunction ℂ ℝ} (hgU : ∀ n, tsupport (g n) ⊆ U) (hlim : ∀ ν : Measure ℂ, Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂ν) atTop
      (𝓝 (∫⁻ x in U, ENNReal.ofReal (w x) ∂ν))) :
    Tendsto (fun n => ∫⁻ x in U, ENNReal.ofReal (g n x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ) atTop
      (𝓝 (∫⁻ x in U, ENNReal.ofReal (w x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ)) := by
  let W (x : ℂ) := ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)
  have he (f : ℂ → ℝ≥0∞) (hf : Measurable f) :  ∫⁻ x in U, f x*W x ∂μ  =
      ∫⁻ x in U, f x ∂μ.withDensity W := by
    rw [restrict_withDensity hU]
    have ht := lintegral_withDensity_eq_lintegral_mul (μ.restrict U) (((reflected_global_reinsertionWeight_measurable γ).comp
                                              (measurable_const.prodMk measurable_id)).ennreal_ofReal : Measurable W) hf
    grind [Pi.mul_apply, mul_comm]
  have hn n :  ∫⁻ x, ENNReal.ofReal (g n x) ∂μ.withDensity W  =
      ∫⁻ x in U, ENNReal.ofReal (g n x)*W x ∂μ := by
    rw [he _ (by fun_prop)]
    simpa using (reflected_supported_test_lintegral (w := fun _ => 1) _ hU (hgU n)).symm
  simpa only [hn, ← he _ hw.ennreal_ofReal] using  hlim (μ.withDensity W)

end DOZZ.Proofs
