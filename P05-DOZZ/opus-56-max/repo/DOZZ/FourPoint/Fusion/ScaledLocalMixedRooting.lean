module

public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Fusion.ScaledFactor
public import DOZZ.FourPoint.Fusion.MixedSpatialSplit
import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Change variables in the rooted local integral, retaining the full signed complex kernel. -/
theorem fusion_localR2_reference_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
     ∫ x in Metric.ball 0 (1 / 2),
      (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) *
      (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal  =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
         ∫ y ,  planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y  *
          (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)  := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := B.indicator fun x  =>
    gammaHalfKernel γ α₁ α₂ α₃ z x  / (‖x - z‖ ^ 2 : ℝ) *
     ((∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
       ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal : ℂ)
  have hscale := fusion_integral_mul_complex z hz F
  rw [show ∫ y , F (y * z)  =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) / ‖z‖ ^ (2 : ℕ) : ℝ) *
       ∫ y , (planarMixedKernel .. : ℝ) *
        (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ) by
      rw [← integral_const_mul]
      exact integral_congr_ae (by
          filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with y hy0 hy1
          by_cases hyz : ‖y * z‖ < 1 / 2
          · dsimp only [F]
            rw [Set.indicator_of_mem (by grind [Metric.mem_ball, dist_zero_right]), show (gammaHalfKernel γ α₁ α₂ α₃ z _ : ℂ) / (‖y * z - z‖ ^ 2 : ℝ) = ((‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) / ‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) * (planarMixedKernel _ _ 1 y : ℝ) * (‖y * z - 1‖ ^ (-γ * α₂) : ℝ) by
                have h := congrArg norm (fusion_localR1_kernel_scaled γ α₁ α₂ α₃ z y hz hyz)
                rw [fusion_secondKernel_norm, norm_mul, norm_mul, norm_div,
                  Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
                  norm_planarWirtingerKernel_eq _ _ hy0 hy1,
                  Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
                simpa only [Complex.ofReal_div, Complex.ofReal_mul, planarMixedKernel] using  congrArg Complex.ofReal h, show ∫⁻ ω, coulombMass γ _
                _ _ α₃ ^ s ∂P  =
                ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y z (M ω) ^ s ∂P by
                apply lintegral_congr_ae
                filter_upwards [fusionMovingMass_eq_rooted_ae hX hγ hγ2 hM α₁ α₂ α₃ y z]
                  with ω hω
                grind]
            simp only [fusionScaledFactor, ite_eq_left hyz, Complex.ofReal_mul]
            ring
          · have hyB : y * z ∉ B := by grind [Metric.mem_ball, dist_zero_right]
            simp_all [F, fusionScaledFactor])] at hscale
  exact ((integral_indicator  Metric.isOpen_ball.measurableSet ).symm.trans hscale).trans (by rw [← mul_assoc, ← Complex.ofReal_mul, show ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) / ‖z‖ ^ (2 : ℕ)) =
      ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) by field_simp])

end DOZZ.Proofs
