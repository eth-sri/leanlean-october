module

public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Hypergeom.Planar.RieszConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DOZZ.Hypergeom.ODE.LiftUniqueness
public import DOZZ.Hypergeom.Planar.TaylorFiniteDifference
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ODE.PathContinuation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace DOZZ.Proofs

/-- The four-direction discrete Laplacian of the first-order-subtracted difference kernel. -/
def planarDifferenceDiscreteQuotient (k β : ℝ) (t : ℝ) (u : ℂ) : ℝ :=
  (DOZZ.planarDifferenceKernel k β (1 + (t : ℂ)) u +
    DOZZ.planarDifferenceKernel k β (1 - (t : ℂ)) u +
    DOZZ.planarDifferenceKernel k β (1 + (t : ℂ) * Complex.I) u +
    DOZZ.planarDifferenceKernel k β (1 - (t : ℝ) * Complex.I) u -
    4 * DOZZ.planarDifferenceKernel k β 1 u) / t ^ 2

variable {k : ℝ} {a : ℝ} {f : ℂ → ℂ} {b : ℝ} {g : ℂ → ℂ} {β : ℝ} {U : Set ℂ} (hU : IsOpen U)
  {c : ℝ} (hf : AnalyticOnNhd ℂ f U) (hk : 0 < k) {t : ℝ} (hg : AnalyticOnNhd ℂ g U) (hβ : k < β)
  (hβ₂ : β < 2) {z : ℂ} (hz : z ∈ U)

/-- The first-subtraction quotient coincides with the corrected Taylor quotient after the
counterterm cancels under the four-direction Laplacian. -/
theorem planarDifferenceDiscreteQuotient_eq_taylor (ht : t ≠ 0) (u : ℂ) :
    planarDifferenceDiscreteQuotient k β t u = planarTaylorDiscreteQuotient k β t u := by
  rw [show ∀ (u : ℂ), planarDifferenceDiscreteQuotient k β t u = ‖u‖ ^ (-β) * normPowerDiscreteLaplacian k t (u - 1) by
      intro u
      rw [planarDifferenceDiscreteQuotient, show DOZZ.planarDifferenceKernel .. +
            DOZZ.planarDifferenceKernel .. +
            DOZZ.planarDifferenceKernel .. +
            DOZZ.planarDifferenceKernel .. -
            4 * DOZZ.planarDifferenceKernel .. =
          (‖u - (1 + (t : ℂ))‖ ^ k + ‖u - (1 - (t : ℂ))‖ ^ k +
            ‖u - (1 + (t : ℂ) * Complex.I)‖ ^ k +
            ‖u - (1 - (t : ℝ) * Complex.I)‖ ^ k - 4 * ‖u - 1‖ ^ k) /
            ‖u‖ ^ β by
          simp only [DOZZ.planarDifferenceKernel]
          ring, show u - (1 + (t : ℂ)) =  u - 1  - (t : ℂ) by ring, show u - (1 - (t : ℂ)) =  u - 1  + (t : ℂ) by ring, show u - (1 + (t : ℂ) * Complex.I) =  u - 1  - (t : ℂ) * Complex.I by ring, show u - (1 - (t : ℝ) * Complex.I) =  u - 1  + (t : ℝ) * Complex.I by ring, Real.rpow_neg (norm_nonneg u)]
      simp only [normPowerDiscreteLaplacian]
      ring,
    planarTaylorDiscreteQuotient_eq_kernel]

include hk hβ hβ₂

/-- The coefficient of the first-subtracted parent, recovered from its dominated discrete
Laplacian. -/
theorem planarDifference_constant_from_discrete_laplacian (hβtail : k + 1 < β) :
     ∫ u , DOZZ.planarDifferenceKernel k β 1 u  =
      DOZZ.planarGaussConstant k β := by
  let α  := 2 + k - β
  let A  := ∫ u , DOZZ.planarDifferenceKernel k β 1 u
  let l  := 𝓝[≠] (0 : ℝ)
  let P (t : ℝ) := ((∫ u , DOZZ.planarDifferenceKernel k β (1 + t) u) +
                     (∫ u , DOZZ.planarDifferenceKernel k β (1 - t) u) +
                     (∫ u , DOZZ.planarDifferenceKernel k β (1 + t * Complex.I) u) +
                     (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 - t * Complex.I) u) -
                     4 * A) / t ^ 2
  have hscale (z : ℂ)  := planarDifferenceKernel_integral_scale_norm hk hβ hβ₂ z
  have hParentLimit : Tendsto P l (𝓝 (α ^ 2 * A)) := by
    simpa [mul_comm] using  (tendsto_const_nhds.mul (norm_rpow_discrete_laplacian_tendsto α 1 (by norm_num))).congr' (show P =ᶠ[l]
      fun t => A * normPowerDiscreteLaplacian .. by
        filter_upwards [] with t
        grind [normPowerDiscreteLaplacian]).symm 
  have hCoeff := tendsto_nhds_unique (by simpa only [MeasureTheory.integral_const_mul] using  (show Tendsto (fun t  => ∫ u : ℂ, planarDifferenceDiscreteQuotient k β t u) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ u : ℂ, k ^ 2 * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))) by
                                             let bound (u : ℂ) := (2 * (2 * (k * (1 +  15 / 4  * ((1 - k / 2) *
                                                           (1 / 4) ^ (k / 2 - 2)))) + 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))) * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
                                             have hRiesz := positive_riesz_convolution_integrable hk hβ hβ₂ 1 (by norm_num)
                                             exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
                                               (by
                                                 filter_upwards [] with t
                                                 exact (show Integrable _ volume by
                                                     have hN : Integrable (fun u  => DOZZ.planarDifferenceKernel k β (1 + t) u + DOZZ.planarDifferenceKernel k β (1 - t) u + DOZZ.planarDifferenceKernel k β (1 + t * Complex.I) u + DOZZ.planarDifferenceKernel k β (1 - t * Complex.I) u - 4 * DOZZ.planarDifferenceKernel k β 1 u) volume := by
                                                         have h₁ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 + t)
                                                         have h₂ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 - t)
                                                         have h₃ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 + t * Complex.I)
                                                         have h₄ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 - t * Complex.I)
                                                         have h₀ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail 1
                                                         fun_prop
                                                     change Integrable fun u : ℂ =>
                                                      (_ -
                                                        4 * _) / t ^ 2
                                                     fun_prop).aestronglyMeasurable) (by
                                                 filter_upwards [self_mem_nhdsWithin] with t ht
                                                 filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                                                 grind [planarDifferenceDiscreteQuotient_eq_taylor, planarTaylorDiscreteQuotient_norm_le]) (by fun_prop) (by
                                                 filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                                                 exact (planarTaylorDiscreteQuotient_tendsto hu k β).congr' (show (fun t  => planarDifferenceDiscreteQuotient k β t u) =ᶠ[𝓝[≠] (0 : ℝ)]
                                                     fun t => planarTaylorDiscreteQuotient k β t u by
                                                     filter_upwards [ by
                                                         filter_upwards [self_mem_nhdsWithin] with t ht
                                                         assumption ] with t ht
                                                     exact planarDifferenceDiscreteQuotient_eq_taylor ht u).symm)).congr' (by
                                                                                    filter_upwards [] with t
                                                                                    have h₁ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 + t)
                                                                                    have h₂ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 - t)
                                                                                    have h₃ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 + t * Complex.I)
                                                                                    have h₄ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail (1 - t * Complex.I)
                                                                                    have h₀ := integrable_planarDifferenceKernel hk hβ hβ₂ hβtail 1
                                                                                    let f₁  := DOZZ.planarDifferenceKernel k β (1 + t)
                                                                                    let f₂  := DOZZ.planarDifferenceKernel k β (1 - t)
                                                                                    let f₃  := DOZZ.planarDifferenceKernel k β (1 + t * Complex.I)
                                                                                    let f₄  := DOZZ.planarDifferenceKernel k β (1 - t * Complex.I)
                                                                                    let f₀  := DOZZ.planarDifferenceKernel k β 1
                                                                                    have hf₁ : Integrable f₁ volume := by assumption
                                                                                    have hf₂ : Integrable f₂ volume := by assumption
                                                                                    have hf₃ : Integrable f₃ volume := by assumption
                                                                                    let N (u : ℂ) := f₁ u + f₂ u + f₃ u + f₄ u - 4 * f₀ u
                                                                                    rw [show  planarDifferenceDiscreteQuotient k β t  =
                                                                                        fun u => (t ^ 2)⁻¹ * N u by
                                                                                        grind [planarDifferenceDiscreteQuotient], integral_const_mul, show  ∫ u , N u  =
                                                                                        (∫ u , f₁ u) + (∫ u , f₂ u) + (∫ u , f₃ u) +
                                                                                          (∫ u , f₄ u) - 4 *  ∫ u , f₀ u  by
                                                                                        have h₁₂  := integral_add hf₁ hf₂
                                                                                        have h₁₂₃ :  ∫ u ,  f₁ u + f₂ u  + f₃ u  =
                                                                                             (∫ u , f₁ u) + (∫ u , f₂ u)  +  ∫ u , f₃ u  := by
                                                                                          calc
                                                                                            _ = (∫ u , f₁ u + f₂ u) +  ∫ u , f₃ u  := by
                                                                                              apply integral_add <;> fun_prop
                                                                                            _ = _ := by grind
                                                                                        exact (Eq.trans (by rfl) (integral_sub
                                                                (by fun_prop) (by fun_prop))).trans (by
                                                                                                rw [show  ∫ u ,   f₁ u + f₂ u  + f₃ u  + f₄ u  =
                                                                                        (∫ u , f₁ u) + (∫ u , f₂ u)  + (∫ u , f₃ u)  +
                                                                                         ∫ u , f₄ u  by
                                                                                                    calc
                                                                                                      _ = (∫ u ,  f₁ u + f₂ u  + f₃ u) +  ∫ u , f₄ u  := by
                                                                                                        apply integral_add <;> fun_prop
                                                                                                      _ = _ := by grind, integral_const_mul])]
                                                                                    ring) ) hParentLimit
  have hRieszVal :
       ∫ u : ℂ, ‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)  = (Real.pi *
                                           (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) * Real.Gamma ((β - k) / 2) /
                                             (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
                                               Real.Gamma (1 + (k - β) / 2)))) := by
    simpa using  positive_riesz_convolution_integral hk hβ hβ₂ 1 (by norm_num) 
  have hαsq  := pow_ne_zero 2 (show 0 < α by linarith).ne'
  have hconst := positive_riesz_coefficient_eq_planarGaussConstant hk hβ hβ₂
  grind

omit hβ in
/-- Proof of the difference-integral statement `DOZZ.planar_difference_integral`. -/
theorem planar_difference_integral (hβ : k + 1 < β) :
    ∀ z , Integrable (DOZZ.planarDifferenceKernel k β z) volume ∧
      ( ∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u  : ℂ) =
        (‖z‖ ^ (2 + k - β) : ℝ) * DOZZ.planarGaussConstant k β := by
  have hA := planarDifference_constant_from_discrete_laplacian hk (by linarith) hβ₂ hβ
  intro z
  refine ⟨integrable_planarDifferenceKernel hk (by linarith) hβ₂ hβ z, ?_⟩
  rw [integral_complex_ofReal]
  calc
    _ = Complex.ofReal (‖z‖ ^ (2 + k - β)) *
        Complex.ofReal (∫ u , DOZZ.planarDifferenceKernel k β 1 u) := (congrArg Complex.ofReal (planarDifferenceKernel_integral_scale_norm hk (by linarith) hβ₂ z)).trans (by simp)
    _ = Complex.ofReal (‖z‖ ^ (2 + k - β)) * DOZZ.planarGaussConstant k β := by grind

/-- The coefficient of the corrected Taylor parent, recovered from its dominated discrete
Laplacian. -/
theorem planarTaylor_constant_from_discrete_laplacian (hβlin : β < k + 1) :
     ∫ u , DOZZ.planarTaylorRemainder k β 1 u  =
      DOZZ.planarGaussConstant k β := by
  let α  := 2 + k - β
  let A  := ∫ u , DOZZ.planarTaylorRemainder k β 1 u
  let l  := 𝓝[≠] (0 : ℝ)
  let P (t : ℝ) := ((∫ u , DOZZ.planarTaylorRemainder k β (1 + t) u) +
                     (∫ u , DOZZ.planarTaylorRemainder k β (1 - t) u) +
                     (∫ u , DOZZ.planarTaylorRemainder k β (1 + t * Complex.I) u) +
                     (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - t * Complex.I) u) -
                     4 * A) / t ^ 2
  have hscale (z : ℂ)  := planarTaylorRemainder_integral_scale_norm hk hβ hβ₂ z
  have hParentLimit : Tendsto P l (𝓝 (α ^ 2 * A)) := by
    simpa [mul_comm] using  (tendsto_const_nhds.mul (norm_rpow_discrete_laplacian_tendsto α 1 (by norm_num))).congr' (show P =ᶠ[l]
      fun t => A * normPowerDiscreteLaplacian .. by
        filter_upwards [] with t
        grind [normPowerDiscreteLaplacian]).symm 
  have hCoeff := tendsto_nhds_unique (by simpa only [MeasureTheory.integral_const_mul] using  (show Tendsto (fun t  => ∫ u : ℂ, planarTaylorDiscreteQuotient k β t u) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ u : ℂ, k ^ 2 * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))) by
                                             let bound (u : ℂ) := (2 * (2 * (k * (1 +  15 / 4  * ((1 - k / 2) *
                                                           (1 / 4) ^ (k / 2 - 2)))) + 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))) * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
                                             have hRiesz := positive_riesz_convolution_integrable hk hβ hβ₂ 1 (by norm_num)
                                             exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
                                               (by
                                                 filter_upwards [] with t
                                                 exact (show Integrable _ volume by
                                                     have hN : Integrable (fun u  => DOZZ.planarTaylorRemainder k β (1 + t) u + DOZZ.planarTaylorRemainder k β (1 - t) u + DOZZ.planarTaylorRemainder k β (1 + t * Complex.I) u + DOZZ.planarTaylorRemainder k β (1 - t * Complex.I) u - 4 * DOZZ.planarTaylorRemainder k β 1 u) volume := by
                                                         have h₁ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 + t)
                                                         have h₂ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 - t)
                                                         have h₃ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 + t * Complex.I)
                                                         have h₄ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 - t * Complex.I)
                                                         have h₀ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin 1
                                                         fun_prop
                                                     change Integrable fun u : ℂ =>
                                                      (_ -
                                                        4 * _) / t ^ 2
                                                     fun_prop).aestronglyMeasurable) (by
                                                 filter_upwards [self_mem_nhdsWithin] with t ht
                                                 filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                                                 apply planarTaylorDiscreteQuotient_norm_le <;> assumption) (by fun_prop) (by
                                                 filter_upwards [Measure.ae_ne volume (1 : ℂ)] with u hu
                                                 exact planarTaylorDiscreteQuotient_tendsto hu ..)).congr' (by
                                                                                    filter_upwards [] with t
                                                                                    have h₁ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 + t)
                                                                                    have h₂ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 - t)
                                                                                    have h₃ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 + t * Complex.I)
                                                                                    have h₄ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin (1 - t * Complex.I)
                                                                                    have h₀ := integrable_planarTaylorRemainder hk hβ hβ₂ hβlin 1
                                                                                    let N (u : ℂ) := DOZZ.planarTaylorRemainder k β (1 + t) u +
                                                                                                       DOZZ.planarTaylorRemainder k β (1 - t) u +
                                                                                                       DOZZ.planarTaylorRemainder k β (1 + t * Complex.I) u +
                                                                                                       DOZZ.planarTaylorRemainder k β (1 - t * Complex.I) u -
                                                                                                       4 * DOZZ.planarTaylorRemainder k β 1 u
                                                                                    let f₁  := DOZZ.planarTaylorRemainder k β (1 + t)
                                                                                    let f₂  := DOZZ.planarTaylorRemainder k β (1 - t)
                                                                                    let f₃  := DOZZ.planarTaylorRemainder k β (1 + t * Complex.I)
                                                                                    let f₄  := DOZZ.planarTaylorRemainder k β (1 - t * Complex.I)
                                                                                    have hf₁ : Integrable f₁ volume := by assumption
                                                                                    have hf₂ : Integrable f₂ volume := by assumption
                                                                                    have h₁₂  :=
                                                                                      integral_add hf₁ hf₂
                                                                                    have h₁₂₃ :  ∫ u ,  f₁ u + f₂ u  + f₃ u  =
                                                                                         (∫ u , f₁ u) + (∫ u , f₂ u)  +  ∫ u , f₃ u  := by
                                                                                      calc
                                                                                        _ = (∫ u , f₁ u + f₂ u) +  ∫ u , f₃ u  := by
                                                                                          apply integral_add <;> fun_prop
                                                                                        _ = _ := by grind
                                                                                    rw [show  planarTaylorDiscreteQuotient k β t  =
                                                                                        fun u => (t ^ 2)⁻¹ * N u by
                                                                                        funext u
                                                                                        exact div_eq_inv_mul .., integral_const_mul, show  ∫ u , N u  =
                                                                                        (∫ u , DOZZ.planarTaylorRemainder ..) +
                                                                                          (∫ u , DOZZ.planarTaylorRemainder ..) +
                                                                                          (∫ u , DOZZ.planarTaylorRemainder ..) +
                                                                                          (∫ u , DOZZ.planarTaylorRemainder ..) -
                                                                                          4 *  ∫ u , DOZZ.planarTaylorRemainder ..  by
                                                                                        exact (Eq.trans (by rfl) (integral_sub
                                                                (by fun_prop) (by fun_prop))).trans (by
                                                                                                rw [show  ∫ u ,   f₁ u + f₂ u  + f₃ u  + f₄ u  =
                                                                                      (∫ u , f₁ u) + (∫ u , f₂ u)  + (∫ u , f₃ u)  +
                                                                                       ∫ u , f₄ u  by
                                                                                                    calc
                                                                                                      _ = (∫ u ,  f₁ u + f₂ u  + f₃ u) +  ∫ u , f₄ u  := by
                                                                                                        apply integral_add <;> fun_prop
                                                                                                      _ = _ := by grind, integral_const_mul])]
                                                                                    ring) ) hParentLimit
  have hRieszVal :
       ∫ u : ℂ, ‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)  = (Real.pi *
                                           (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) * Real.Gamma ((β - k) / 2) /
                                             (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
                                               Real.Gamma (1 + (k - β) / 2)))) := by
    simpa using  positive_riesz_convolution_integral hk hβ hβ₂ 1 (by norm_num) 
  have hαsq  := pow_ne_zero 2 (show 0 < α by linarith).ne'
  have hconst := positive_riesz_coefficient_eq_planarGaussConstant hk hβ hβ₂
  grind

omit hk hβ hβ₂

def gaussCramerWronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

def gaussCramerNumerator₁ (T : ℂ → ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (T z : ℂ) * deriv g z -
    wirtingerZ (fun w => (T w : ℂ)) z * g z

def gaussCramerNumerator₂ (T : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * wirtingerZ (fun w => (T w : ℂ)) z - deriv f z * (T z : ℂ)

def gaussCramerCoefficient₁ (T : ℂ → ℝ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  gaussCramerNumerator₁ T g z * (gaussCramerWronskian f g z)⁻¹

def gaussCramerCoefficient₂ (T : ℂ → ℝ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  gaussCramerNumerator₂ T f z * (gaussCramerWronskian f g z)⁻¹

/-- On the regular slit plane, the two Cramer coefficients of a real PDE solution have zero
`∂z` derivative. The proof uses the scalar PDE as a first-order system for `(T, ∂z T)`;
the numerator and the Wronskian then satisfy the same Abel equation. -/
theorem realGaussCramerCoefficients_wirtingerZ_eq_zero {T : ℂ → ℝ} (hT : IsRealGaussSolution a b c T) (hf : AnalyticOnNhd ℂ f gaussCutPlane) (hg : AnalyticOnNhd ℂ g gaussCutPlane) (hODEf : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c f z = 0) (hODEg : ∀ z ∈ gaussCutPlane,
      gaussHolomorphicOperator a b c g z = 0) (hW : ∀ z ∈ gaussCutPlane, gaussCramerWronskian f g z ≠ 0) :
    ∀ z ∈ gaussCutPlane,
      DifferentiableAt ℝ (gaussCramerCoefficient₁ T f g) z ∧
        wirtingerZ (gaussCramerCoefficient₁ T f g) z = 0 ∧
      DifferentiableAt ℝ (gaussCramerCoefficient₂ T f g) z ∧
        wirtingerZ (gaussCramerCoefficient₂ T f g) z = 0 := by
  intro z hz
  have hzReg  := gaussCutPlane_subset_regularPlane hz
  let den  := z * (1 - z)
  have hden : den ≠ 0 := by
    dsimp [den]
    exact mul_ne_zero hzReg.1 (sub_ne_zero.mpr (Ne.symm hzReg.2))
  have hTAtReal : ContDiffAt ℝ 2 T z :=
    (hT.1 z hzReg).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hzReg)
  have hTAt : ContDiffAt ℝ 2 (fun w => (T w : ℂ)) z := by
    change ContDiffAt ℝ 2 (fun w => Complex.ofRealCLM _) z
    fun_prop
  let t₀ (w : ℂ) := (T w : ℂ)
  let t₁  := (wirtingerZ t₀)
  let t₂  := (wirtingerZ t₁)
  have ht₀ : DifferentiableAt ℝ t₀ z := hTAt.differentiableAt (by norm_num)
  have ht₁ : DifferentiableAt ℝ t₁ z :=
    differentiableAt_wirtingerZ_of_contDiffAt_two hTAt
  have ht₀z : wirtingerZ .. = t₁ z := rfl
  have hPDE := hT.2 z hzReg
  let pz  := (z * (a + b + 1) - c) / den
  let qz  := (a * b) / den
  have hfAt  := (hf z hz).differentiableAt
  have hgAt : DifferentiableAt ℂ g z := (hg z hz).differentiableAt
  have hf₁At  := (hf.deriv z hz).differentiableAt
  have hg₁At : DifferentiableAt ℂ (deriv g) z := (hg.deriv z hz).differentiableAt
  have hODEf' : deriv (deriv f) z = pz * deriv f z + qz * f z := by
    grind [gaussHolomorphicOperator]
  have hODEg' : deriv (deriv g) z = pz * deriv g z + qz * g z := by
    grind [gaussHolomorphicOperator]
  let A  := gaussCramerNumerator₁ T g
  let B  := gaussCramerNumerator₂ T f
  let W  := gaussCramerWronskian f g
  have hAAt : DifferentiableAt ℝ A z := (ht₀.mul (hg₁At.restrictScalars ℝ)).sub
                                    (ht₁.mul (hgAt.restrictScalars ℝ))
  have hBAt : DifferentiableAt ℝ B z := ((hfAt.restrictScalars ℝ).mul ht₁).sub
                                    ((hf₁At.restrictScalars ℝ).mul ht₀)
  have hWAt : DifferentiableAt ℂ W z := (hfAt.mul hg₁At).sub (hf₁At.mul hgAt)
  have hA_z : wirtingerZ A z = pz * A z := by
    have hA_sub := wirtingerZ_sub
      (ht₀.mul (hg₁At.restrictScalars ℝ))
      (ht₁.mul (hgAt.restrictScalars ℝ))
    calc
      _ =
          wirtingerZ (fun w => t₀ w * deriv g w) z -
            wirtingerZ (fun w => t₁ w * g w) z := by
        assumption
      _ = (t₀ z * deriv (deriv g) z + deriv g z * t₁ z) -
            (t₁ z * deriv g z + g z * t₂ z) := by
        rw [wirtingerZ_mul ht₀ (hg₁At.restrictScalars ℝ),
          wirtingerZ_mul ht₁ (hgAt.restrictScalars ℝ), ht₀z,
          wirtingerZ_eq_deriv_of_differentiableAt hg₁At,
          wirtingerZ_eq_deriv_of_differentiableAt hgAt]
      _ = _ := by
        dsimp [A, gaussCramerNumerator₁, t₀, t₁]
        grind
  have hB_z : wirtingerZ B z = pz * B z := by
    have hB_sub := wirtingerZ_sub
      ((hfAt.restrictScalars ℝ).mul ht₁)
      ((hf₁At.restrictScalars ℝ).mul ht₀)
    calc
      _ =
          wirtingerZ (fun w => f w * t₁ w) z -
            wirtingerZ (fun w => deriv f w * t₀ w) z := by
        assumption
      _ = (f z * t₂ z + t₁ z * deriv f z) -
            (deriv f z * t₁ z + t₀ z * deriv (deriv f) z) := by
        rw [wirtingerZ_mul (hfAt.restrictScalars ℝ) ht₁,
          wirtingerZ_mul (hf₁At.restrictScalars ℝ) ht₀, ht₀z,
          wirtingerZ_eq_deriv_of_differentiableAt hfAt,
          wirtingerZ_eq_deriv_of_differentiableAt hf₁At]
      _ = _ := by
        dsimp [B, gaussCramerNumerator₂, t₀, t₁]
        grind
  have hWabel := gauss_pair_wronskian_abel a b hf hg hODEf hODEg z hz
  have hWderiv : deriv W z = pz * W z := by
    have habel : den * deriv W z +
        (c - (a + b + 1) * z) * W z = 0 := by
      assumption
    grind
  have hWne := hW z hz
  have hInvAt : DifferentiableAt ℂ (fun w => (W w)⁻¹) z := hWAt.inv hWne
  have hαAt : DifferentiableAt ℝ (gaussCramerCoefficient₁ T f g) z := by
    change DifferentiableAt ℝ (fun w => A w * (W w)⁻¹) z
    fun_prop
  have hβAt : DifferentiableAt ℝ (gaussCramerCoefficient₂ T f g) z := by
    change DifferentiableAt ℝ (fun w => B w * (W w)⁻¹) z
    fun_prop
  have hαz : wirtingerZ (gaussCramerCoefficient₁ T f g) z = 0 := by
    change wirtingerZ (fun w => A w * (W w)⁻¹) z = 0
    rw [wirtingerZ_mul hAAt (hInvAt.restrictScalars ℝ),
      hA_z, wirtingerZ_inv_of_differentiableAt hWAt hWne, hWderiv]
    grind
  have hβz : wirtingerZ (gaussCramerCoefficient₂ T f g) z = 0 := by
    change wirtingerZ (fun w => B w * (W w)⁻¹) z = 0
    rw [wirtingerZ_mul hBAt (hInvAt.restrictScalars ℝ),
      hB_z, wirtingerZ_inv_of_differentiableAt hWAt hWne, hWderiv]
    grind
  grind

include hf hg hz

theorem wirtingerBar_deriv_term (k : ℂ) :
    wirtingerBar (fun w => k * deriv f w * star (g w)) z =
      k * deriv f z * star (deriv g z) := by
  have hgAt  := (hg z hz).differentiableAt
  have hp : DifferentiableAt ℂ (fun w => k * deriv f w) z :=
    (differentiableAt_const k).mul (hf.deriv z hz).differentiableAt
  have hgStar : DifferentiableAt ℝ (fun w => star (g w)) z :=
    (Complex.differentiable_conj.differentiableAt ).comp z
      (hgAt.restrictScalars ℝ)
  rw [wirtingerBar_mul (hp.restrictScalars ℝ) hgStar, wirtingerBar_eq_zero_of_differentiableAt hp,
    show wirtingerBar .. = star (deriv g z) by
      unfold wirtingerBar
      simp [wirtingerZ_eq_deriv_of_differentiableAt hgAt]]
  ring

theorem hermitianTensorZ_termDiffAt (k : ℂ) :
    DifferentiableAt ℝ (fun w => k * deriv f w * star (g w)) z := (((differentiableAt_const k).mul
                                                                (hf.deriv z hz).differentiableAt).restrictScalars ℝ).mul
                                                              ((Complex.differentiable_conj.differentiableAt ).comp z
                                                                ((hg z hz).differentiableAt.restrictScalars ℝ))

include hU

/-- The mixed conjugate Wirtinger derivative of a Hermitian tensor differentiates both
holomorphic factors. -/
theorem hermitianQuadraticTensor_mixed (A B C D : ℂ) :
    wirtingerBar (fun w => wirtingerZ (hermitianQuadraticTensor f g A B C D) w) z =
      A * deriv f z * star (deriv f z) + B * deriv f z * star (deriv g z) +
        C * deriv g z * star (deriv f z) + D * deriv g z * star (deriv g z) := by
  let t₁ (w : ℂ) := A * deriv f w * star (f w)
  let t₂ (w : ℂ) := B * deriv f w * star (g w)
  let t₃ (w : ℂ) := C * deriv g w * star (f w)
  let t₄ (w : ℂ) := D * deriv g w * star (g w)
  have hZdiff := differentiableAt_wirtingerZ_of_contDiffAt_two (hermitianQuadraticTensor_contDiffAt_two hg A B hz hf C D)
  have hfirstNear :  wirtingerZ (hermitianQuadraticTensor f g A B C D)  =ᶠ[𝓝 z]
      hermitianQuadraticTensorZ f g A B C D := by
    filter_upwards [hU.mem_nhds hz] with w hw
    apply hermitianQuadraticTensor_wirtingerZ <;> assumption
  have hbar := wirtingerBar_congr_of_eventuallyEq hZdiff (hZdiff.congr_of_eventuallyEq hfirstNear.symm) hfirstNear
  have hterm₁ := wirtingerBar_deriv_term hf hf hz A
  have hterm₂ := wirtingerBar_deriv_term hf hg hz B
  have hterm₃ := wirtingerBar_deriv_term hg hf hz C
  have hterm₄ := wirtingerBar_deriv_term hg hg hz D
  have hsum₁ : wirtingerBar (t₁ + t₂) z = _ :=
    wirtingerBar_add (hermitianTensorZ_termDiffAt hf hf hz A)
      (hermitianTensorZ_termDiffAt hf hg hz B)
  have hsum₂ : wirtingerBar (t₃ + t₄) z = _ :=
    wirtingerBar_add (hermitianTensorZ_termDiffAt hg hf hz C)
      (hermitianTensorZ_termDiffAt hg hg hz D)
  have hsum : wirtingerBar ( t₁ + t₂  + (t₃ + t₄)) z =
      _ :=
    wirtingerBar_add
      ((hermitianTensorZ_termDiffAt hf hf hz A).add
        (hermitianTensorZ_termDiffAt hf hg hz B))
      ((hermitianTensorZ_termDiffAt hg hf hz C).add
        (hermitianTensorZ_termDiffAt hg hg hz D))
  have hfun : hermitianQuadraticTensorZ f g A B C D =  t₁ + t₂  + (t₃ + t₄) := by
    funext w
    simp [hermitianQuadraticTensorZ, t₁, t₂, t₃, t₄]
    ring
  grind

/-- Equality of Hermitian tensors on an open set determines all four coefficients whenever the
analytic basis has nonzero Wronskian. The value, both first Wirtinger derivatives, and the mixed
jet recover the coefficient matrix. -/
theorem hermitianTensor_coefficients_eq_of_eqOn (A B C D A' B' C' D' : ℂ) (hW : f z * deriv g z - deriv f z * g z ≠ 0) (hEq : ∀ w ∈ U,
      hermitianQuadraticTensor f g A B C D w =
        hermitianQuadraticTensor f g A' B' C' D' w) :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  have hQ₁At := hermitianQuadraticTensor_contDiffAt_two hg A B hz hf C D
  have hQ₂At := hermitianQuadraticTensor_contDiffAt_two hg A' B' hz hf C' D'
  have hnear :  hermitianQuadraticTensor f g A B C D  =ᶠ[𝓝 z]  hermitianQuadraticTensor f g A' B' C' D'  := by
    filter_upwards [hU.mem_nhds hz] with w hw
    grind
  have hQ₁diff  := hQ₁At.differentiableAt (by norm_num)
  have hQ₂diff  := hQ₂At.differentiableAt (by norm_num)
  have hZeq := wirtingerZ_congr_of_eventuallyEq hQ₁diff hQ₂diff hnear
  have hbareq := wirtingerBar_congr_of_eventuallyEq hQ₁diff hQ₂diff hnear
  have hZeq' :
      wirtingerZ (hermitianQuadraticTensor f g A B C D) z =
        wirtingerZ (hermitianQuadraticTensor f g A' B' C' D') z := by
    assumption
  have h₁₀raw := hZeq'
  rw [hermitianQuadraticTensor_wirtingerZ hg A B hz hf ..,
    hermitianQuadraticTensor_wirtingerZ hg A' B' hz hf ..] at h₁₀raw
  have hbareq' :
      wirtingerBar (hermitianQuadraticTensor f g A B C D) z =
        wirtingerBar (hermitianQuadraticTensor f g A' B' C' D') z := by
    assumption
  have h₀₁raw := hbareq'
  rw [hermitianQuadraticTensor_wirtingerBar hg A B hz hf ..,
    hermitianQuadraticTensor_wirtingerBar hg A' B' hz hf ..] at h₀₁raw
  have h₁₁raw := wirtingerBar_congr_of_eventuallyEq (differentiableAt_wirtingerZ_of_contDiffAt_two hQ₁At) (differentiableAt_wirtingerZ_of_contDiffAt_two hQ₂At) (by
       filter_upwards [hU.mem_nhds hz] with w hw
       exact wirtingerZ_congr_of_eventuallyEq ((hermitianQuadraticTensor_contDiffAt_two hg A B hw hf C D).differentiableAt (by norm_num)) ((hermitianQuadraticTensor_contDiffAt_two hg A' B' hw hf C' D').differentiableAt (by norm_num)) (by
           filter_upwards [hU.mem_nhds hw] with v hv
           grind))
  rw [hermitianQuadraticTensor_mixed hU hf hg hz ..,
    hermitianQuadraticTensor_mixed hU hf hg hz ..] at h₁₁raw
  have hcoeff := hermitianTensor_coefficients_eq_of_wirtinger_jet (C := C - C') (D := D - D') _ (A - A') (B - B') hW (Eq.trans (by dsimp [hermitianQuadraticTensor]; ring) (sub_eq_zero.mpr (hEq z hz))) (Eq.trans (by
                                                                                                                                               simp [hermitianQuadraticTensorZ]
                                                                                                                                               ring) (sub_eq_zero.mpr h₁₀raw)) (by grind) (by grind)
  grind

end DOZZ.Proofs
