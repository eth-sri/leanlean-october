module

public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.RootedCoulombComplex
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Fusion.ScaledFactor
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.FourPoint.Fusion.RootedKernelBound
public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (α₁ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (α₂ : ℝ) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) (α₃ : ℝ) (z : ℂ) {s : ℝ} (hz : z ≠ 0)

include hX hγ hγ2 hM hz

/-- The literal local `r₁` spatial integral equals its rooted reference-measure integral. -/
theorem fusion_localR1_rooting (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : s < 0) (hz4 : ‖z‖ ≤ 1 / 4) :
     ∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal *
       ∫ x in Metric.ball 0 (1 / 2),
         gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2 ∂M ω  ∂P  =
      ∫ x in Metric.ball 0 (1 / 2),
         gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2 *
        (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
          ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let f x :=  gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2
  have hz1 : z ≠ 1 := by
    grind [norm_one]
  have h := (fusion_rooted_coulomb_complex_integral       (f := B.indicator f) hX hγ hγ2 hM (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      simp) s hs (fusion_coulombMass_finite_ae (P := P) (X := X) (γ := γ) (M := M) (αinf := α₃) hX hγ hγ2 hM ![-γ / 2, α₁, α₂] ![z, 0, 1] (by
           intro i j hij
           fin_cases i <;> fin_cases j <;> simp_all) (by
           intro j
           fin_cases j
           · change _ / 2 < _
             unfold Q
             nlinarith
           · change α₁ < _
             unfold Q
             linarith
           assumption) hα₃) (((Complex.measurable_ofReal.comp
((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
(measurable_const.prodMk measurable_id))).div (by fun_prop)).indicator Metric.isOpen_ball.measurableSet) (fusion_localSecondKernel_integrable (γ := γ) α₁ α₂ α₃ z (by positivity) hβ (by have h := (lt_div_iff₀ hγ).mp hα₁; nlinarith) hz)).2.2.2
  rw [show (fun x  => B.indicator f x *
      (∫⁻ ω, coulombMass γ _
       _ _ α₃ ^ s ∂P).toReal) =
      B.indicator  fun x => f x *
        (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
         ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal  by
      funext x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
      simp_all, integral_indicator  Metric.isOpen_ball.measurableSet , gmcReferenceMeasure_restrict_unit_chart  Metric.isOpen_ball.measurableSet fun x hx => by
     grind [Metric.mem_ball, dist_zero_right]] at h
  simpa only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using h

/-- Change variables in the rooted local integral, retaining the full signed complex kernel. -/
theorem fusion_localR1_reference_scaled :
     ∫ x in Metric.ball 0 (1 / 2),
       gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2 *
      (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
        ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal  =
      (‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 *
         ∫ y , planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
           fusionScaledFactor P M γ α₁ α₂ α₃ s y z   := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := B.indicator fun x  =>
    gammaHalfKernel γ α₁ α₂ α₃ z x  / (x - z) ^ 2 *
     (∫⁻ ω, coulombMass γ (gmcRootedMeasure γ x (M ω))
      ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s ∂P).toReal
  have hpoint y : F (y * z) =
      (‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 *
        (planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
           fusionScaledFactor P M γ α₁ α₂ α₃ s y z ) := by
    by_cases hyz : ‖y * z‖ < 1 / 2
    · dsimp only [F]
      rw [Set.indicator_of_mem (by grind [Metric.mem_ball, dist_zero_right]), fusion_localR1_kernel_scaled γ α₁ α₂ α₃ z y hz hyz, show ∫⁻ ω, coulombMass .. ^ s ∂P  =
          ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y z (M ω) ^ s ∂P by
          apply lintegral_congr_ae
          filter_upwards [fusionMovingMass_eq_rooted_ae hX hγ hγ2 hM α₁ α₂ α₃ y z]
            with ω hω
          grind]
      simp only [fusionScaledFactor, ite_eq_left hyz, Complex.ofReal_mul]
      ring
    · have hyB : y * z ∉ B := by grind [Metric.mem_ball, dist_zero_right]
      simp_all [F, fusionScaledFactor]
  have hscale := fusion_integral_mul_complex z hz F
  rw [funext hpoint, integral_const_mul] at hscale
  exact ((integral_indicator  Metric.isOpen_ball.measurableSet ).symm.trans hscale).trans (by
          rw [← mul_assoc]
          have hc : ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) *
              ((‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2) =
              (‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) : ℝ) / z ^ 2 := by
            rw [← mul_div_assoc, ← Complex.ofReal_mul, show ‖z‖ ^ (2 : ℕ) * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) =
      ‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) by
                rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
                ring_nf]
          grind)

omit hX hγ hγ2 hM hz

def fusionDifferenceKernel (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x

/-- The difference kernel is jointly measurable. -/
theorem fusionDifferenceKernel_measurable :
    Measurable  fun q : ℂ × ℂ => fusionDifferenceKernel γ α₁ α₂ α₃ q.1 q.2  :=
  (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).sub
    ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp (measurable_const.prodMk measurable_snd))

/-- In the local chart the difference has exactly the first-subtracted planar kernel. -/
theorem fusion_difference_kernel_local (x : ℂ) (hx : ‖x‖ < 1 / 2) :
    fusionDifferenceKernel γ α₁ α₂ α₃ z x =
      planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) z x * ‖x - 1‖ ^ (-γ * α₂) := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  unfold fusionDifferenceKernel gammaHalfKernel planarDifferenceKernel
  rw [hn, Real.one_rpow, mul_one, mul_one, sub_zero, neg_mul γ α₂, Real.rpow_neg (by positivity)]
  ring

include hz in
/-- Local scaling of the signed difference preserves its sign. -/
theorem fusion_difference_kernel_scaled {y : ℂ} (hlocal : ‖y * z‖ < 1 / 2) :
    fusionDifferenceKernel γ α₁ α₂ α₃ z (y * z) =
      ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) *
        planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y * ‖y * z - 1‖ ^ (-γ * α₂) := by
  rw [fusion_difference_kernel_local γ α₁ α₂ α₃ z _ hlocal]
  have he : planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) z (y * z) =
      ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) * planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y := by
    unfold planarDifferenceKernel
    rw [show y * z - z = (y - 1) * z by ring, norm_mul, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_sub (norm_pos_iff.mpr hz)]
    ring
  grind

/-- The local signed difference is absolutely integrable against the reference measure. -/
theorem fusion_difference_local_integrable (hk : 0 < γ ^ 2 / 2) (hβ : γ ^ 2 / 2 + 1 < γ * α₁) (hβ2 : γ * α₁ < 2) (_hz : z ≠ 0) :
    Integrable ((Metric.ball 0 (1 / 2)).indicator
      (fusionDifferenceKernel γ α₁ α₂ α₃ z)) gmcReferenceMeasure := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  change Integrable _ (gmcReferenceMeasure.restrict B)
  rw [gmcReferenceMeasure_restrict_unit_chart Metric.isOpen_ball.measurableSet fun x hx => by
     grind [Metric.mem_ball, dist_zero_right]]
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp (by
      apply ((planar_difference_integral hk hβ2 hβ z).1.norm.const_mul ((2 : ℝ) ^ |γ * α₂|)).mono' ((show Measurable (fusionDifferenceKernel γ α₁ α₂ α₃ z) by simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable ..).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℂ => (z, x))).indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, fusion_difference_kernel_local γ α₁ α₂ α₃ z x
            (by grind [Metric.mem_ball, dist_zero_right]), norm_mul,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have h := fusion_oneRoot_factor_bound x (by
            grind [Metric.mem_ball, dist_zero_right]) (γ * α₂)
          rw [← Real.rpow_neg (norm_nonneg _), ← neg_mul] at h
          exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_comm ..)
        · rw [Set.indicator_of_notMem hx, norm_zero]
          positivity)

end DOZZ.Proofs
