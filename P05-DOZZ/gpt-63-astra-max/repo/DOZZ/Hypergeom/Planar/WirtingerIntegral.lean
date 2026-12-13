/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.Planar.RealSecondParent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-! A dominated discrete-Laplacian limit for the corrected Taylor parent integral. -/

/-- The four-direction discrete Laplacian of the corrected Taylor integral kernel, divided by
the squared step. -/
def planarTaylorDiscreteQuotient (k β : ℝ) (t : ℝ) (u : ℂ) : ℝ :=
  (DOZZ.planarTaylorRemainder k β (1 + (t : ℂ)) u +
    DOZZ.planarTaylorRemainder k β (1 - (t : ℂ)) u +
    DOZZ.planarTaylorRemainder k β (1 + (t : ℂ) * Complex.I) u +
    DOZZ.planarTaylorRemainder k β (1 - (t : ℂ) * Complex.I) u -
    4 * DOZZ.planarTaylorRemainder k β 1 u) / t ^ 2

private def planarTaylorLinearCounterterm (u z : ℂ) : ℝ :=
  (z / u + star z / star u).re

private def planarTaylorNumerator (k : ℝ) (z u : ℂ) : ℝ :=
  ‖u - z‖ ^ k - ‖u‖ ^ k +
    (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u z

/-- Four-direction second-difference quotient of the radial power. -/
def normPowerDiscreteLaplacian (k : ℝ) (t : ℝ) (x : ℂ) : ℝ :=
  (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k +
    ‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
    4 * ‖x‖ ^ k) / t ^ 2

private theorem planarTaylorLinearCounterterm_add (u z w : ℂ) :
    planarTaylorLinearCounterterm u (z + w) =
      planarTaylorLinearCounterterm u z + planarTaylorLinearCounterterm u w := by
  simp only [planarTaylorLinearCounterterm, add_div, star_add, Complex.add_re]
  ring

private theorem planarTaylorLinearCounterterm_four_shifts (u : ℂ) (t : ℝ) :
    planarTaylorLinearCounterterm u (1 + t) +
        planarTaylorLinearCounterterm u (1 - t) +
        planarTaylorLinearCounterterm u (1 + t * Complex.I) +
        planarTaylorLinearCounterterm u (1 - t * Complex.I) -
        4 * planarTaylorLinearCounterterm u 1 = 0 := by
  calc
    _ = (planarTaylorLinearCounterterm u (1 + (t : ℂ)) +
          planarTaylorLinearCounterterm u (1 - (t : ℂ))) +
        (planarTaylorLinearCounterterm u (1 + (t : ℂ) * Complex.I) +
          planarTaylorLinearCounterterm u (1 - (t : ℂ) * Complex.I)) -
        4 * planarTaylorLinearCounterterm u 1 := by ring
    _ = planarTaylorLinearCounterterm u
          (1 + t + (1 - t)) +
        planarTaylorLinearCounterterm u
          (1 + t * Complex.I + (1 - t * Complex.I)) -
        4 * planarTaylorLinearCounterterm u 1 := by
          rw [← planarTaylorLinearCounterterm_add, ← planarTaylorLinearCounterterm_add]
    _ = planarTaylorLinearCounterterm u 2 + planarTaylorLinearCounterterm u 2 -
        4 * planarTaylorLinearCounterterm u 1 := by conv_lhs => arg 1; arg 1; arg 2; equals 2 => ring
                                                    ring
    _ = 0 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, planarTaylorLinearCounterterm_add]
      ring

private theorem integrable_planarTaylorDiscreteNumerator (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) (t : ℝ) :
    Integrable (fun u =>
      DOZZ.planarTaylorRemainder k β (1 + (t : ℂ)) u +
        DOZZ.planarTaylorRemainder k β (1 - (t : ℂ)) u +
        DOZZ.planarTaylorRemainder k β (1 + (t : ℂ) * Complex.I) u +
        DOZZ.planarTaylorRemainder k β (1 - (t : ℂ) * Complex.I) u -
        4 * DOZZ.planarTaylorRemainder k β 1 u) volume := by
  have h₁ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin
    (1 + (t : ℂ))
  have h₂ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin
    (1 - (t : ℂ))
  have h₃ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin
    (1 + (t : ℂ) * Complex.I)
  have h₄ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin
    (1 - (t : ℂ) * Complex.I)
  have h₀ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin 1
  fun_prop

/-- The discrete quotient is integrable for every step. -/
theorem integrable_planarTaylorDiscreteQuotient (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) (t : ℝ) :
    Integrable (planarTaylorDiscreteQuotient k β t) volume := by
  have hN := integrable_planarTaylorDiscreteNumerator k β hk hβ hβ₂ hβlin t
  unfold planarTaylorDiscreteQuotient
  fun_prop

/-- Integrating the discrete quotient gives the same quotient of parent integrals. -/
theorem integral_planarTaylorDiscreteQuotient (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) (t : ℝ) :
    (∫ u : ℂ, planarTaylorDiscreteQuotient k β t u) =
      ((∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 + (t : ℂ)) u) +
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - (t : ℂ)) u) +
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 + (t : ℂ) * Complex.I) u) +
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - (t : ℂ) * Complex.I) u) -
        4 * (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u)) / t ^ 2 := by
  have h₁ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin (1 + (t : ℂ))
  have h₂ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin (1 - (t : ℂ))
  have h₃ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin
    (1 + (t : ℂ) * Complex.I)
  have h₄ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin
    (1 - (t : ℂ) * Complex.I)
  have h₀ := integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin 1
  let N : ℂ → ℝ := fun u =>
    DOZZ.planarTaylorRemainder k β (1 + t) u +
      DOZZ.planarTaylorRemainder k β (1 - t) u +
      DOZZ.planarTaylorRemainder k β (1 + t * Complex.I) u +
      DOZZ.planarTaylorRemainder k β (1 - t * Complex.I) u -
      4 * DOZZ.planarTaylorRemainder k β 1 u
  let f₁ := DOZZ.planarTaylorRemainder k β (1 + t)
  let f₂ := DOZZ.planarTaylorRemainder k β (1 - t)
  let f₃ := DOZZ.planarTaylorRemainder k β (1 + t * Complex.I)
  let f₄ := DOZZ.planarTaylorRemainder k β (1 - t * Complex.I)
  let f₀ := DOZZ.planarTaylorRemainder k β 1
  have hf₁ := h₁
  have hf₂ := h₂
  have hf₃ := h₃
  have hf₄ := h₄
  have hsum : (∫ u : ℂ, N u) =
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 + t) u) +
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - t) u) +
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 + t * Complex.I) u) +
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - t * Complex.I) u) -
        4 * (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u) := by
    refine Eq.trans (integral_sub
      (((hf₁.add hf₂).add hf₃).add hf₄) (h₀.const_mul 4)) ?_
    conv_lhs => lhs; equals (((∫ u : ℂ, f₁ u) + (∫ u : ℂ, f₂ u)) + (∫ u : ℂ, f₃ u)) +
      (∫ u : ℂ, f₄ u) =>
      conv_rhs => arg 1; equals (∫ u : ℂ, (f₁ u + f₂ u) + f₃ u) =>
        symm
        rw [← integral_add hf₁ hf₂]
        exact integral_add (hf₁.add hf₂) hf₃
      exact integral_add ((hf₁.add hf₂).add hf₃) hf₄
    rw [integral_const_mul]
  conv_lhs => rhs; equals ((t ^ 2)⁻¹ * N ·) =>
    funext u
    exact div_eq_inv_mul _ _
  rw [integral_const_mul, hsum]
  ring

/-- Away from the fixed denominator singularity, the Taylor counterterms cancel from the
discrete Laplacian and leave the positive radial kernel. -/
theorem planarTaylorDiscreteQuotient_eq_kernel (k β : ℝ) (t : ℝ) (u : ℂ) :
    planarTaylorDiscreteQuotient k β t u =
      ‖u‖ ^ (-β) * normPowerDiscreteLaplacian k t (u - 1) := by
  have hR (z : ℂ) : DOZZ.planarTaylorRemainder k β z u =
      planarTaylorNumerator k z u / ‖u‖ ^ β := rfl
  rw [planarTaylorDiscreteQuotient, hR, hR, hR, hR, hR]
  conv_lhs => lhs; equals (planarTaylorNumerator k (1 + t) u +
    planarTaylorNumerator k (1 - t) u +
    planarTaylorNumerator k (1 + t * Complex.I) u +
    planarTaylorNumerator k (1 - t * Complex.I) u -
    4 * planarTaylorNumerator k 1 u) / ‖u‖ ^ β =>
    ring
  conv_lhs => lhs; lhs; equals (‖u - (1 + t)‖ ^ k + ‖u - (1 - t)‖ ^ k +
    ‖u - (1 + t * Complex.I)‖ ^ k +
    ‖u - (1 - t * Complex.I)‖ ^ k - 4 * ‖u - 1‖ ^ k) =>
    simp only [planarTaylorNumerator]
    linear_combination (k / 2 * ‖u‖ ^ k) * (planarTaylorLinearCounterterm_four_shifts u t)
  have h₃ : u - (1 + t * Complex.I) =
      (u - 1) - t * Complex.I := by ring
  have h₄ : u - (1 - t * Complex.I) =
      (u - 1) + t * Complex.I := by ring
  rw [show u - (1 + t) = (u - 1) - t by ring, show u - (1 - t) = (u - 1) + t by ring, h₃, h₄]
  simp [Real.rpow_neg (norm_nonneg u) β, normPowerDiscreteLaplacian]
  ring

/-- The pointwise limit of the corrected parent quotient is the positive Riesz kernel. -/
theorem planarTaylorDiscreteQuotient_tendsto (k β : ℝ) (u : ℂ) (hu : u ≠ 1) :
    Tendsto (planarTaylorDiscreteQuotient k β · u)
      (𝓝[≠] 0)
      (𝓝 (k ^ 2 * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))) := by
  let w := ‖u‖ ^ (-β)
  have hLap := norm_rpow_discrete_laplacian_tendsto k _ (sub_ne_zero.mpr hu)
  have hEq : (planarTaylorDiscreteQuotient k β · u) =ᶠ[𝓝[≠] 0]
      (w * normPowerDiscreteLaplacian k · (u - 1)) := by
    filter_upwards [] with t
    exact planarTaylorDiscreteQuotient_eq_kernel k β t u
  simpa [w, mul_assoc, mul_left_comm, mul_comm] using (tendsto_const_nhds.mul hLap).congr' hEq.symm

/-- A uniform Riesz-kernel majorant for the discrete quotients, away from the null collision. -/
theorem planarTaylorDiscreteQuotient_norm_le (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hk₂ : β < 2)
    (u : ℂ) (t : ℝ) (hu : u ≠ 1) (ht : t ≠ 0) :
    ‖planarTaylorDiscreteQuotient k β t u‖ ≤
      (2 * (2 * (k * (1 + (15 / 4) * ((1 - k / 2) *
        (1 / 4) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))) *
        (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)) := by
  let C : ℝ := 2 * (2 * (k * (1 + (15 / 4) * ((1 - k / 2) *
    (1 / 4) ^ (k / 2 - 2)))) +
    2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))
  have hx := sub_ne_zero.mpr hu
  have hLap := norm_rpow_discrete_laplacian_le k hk (by linarith)
    _ t hx ht
  have hw : 0 ≤ ‖u‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg u) _
  rw [planarTaylorDiscreteQuotient_eq_kernel k β t u, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (by assumption) hw) ?_
  ring

/-- Dominated convergence identifies the limiting integral of the Taylor discrete quotient with
the positive Riesz convolution multiplied by `k^2`. -/
theorem planarTaylorDiscreteQuotient_integral_tendsto (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) :
    Tendsto (fun t => ∫ u : ℂ, planarTaylorDiscreteQuotient k β t u)
      (𝓝[≠] 0)
      (𝓝 (∫ u : ℂ, k ^ 2 * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))) := by
  let K := 2 * (2 * (k * (1 + (15 / 4) * ((1 - k / 2) *
    (1 / 4) ^ (k / 2 - 2)))) + 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))
  let bound : ℂ → ℝ := fun u => K * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
  have hK : 0 ≤ K := by
    dsimp [K]
    have hk₂ : 0 < 1 - k / 2 := by linarith
    positivity
  have hRiesz := positive_riesz_convolution_integrable k β hk hβ hβ₂ 1 (by norm_num)
  have hboundInt : Integrable bound volume := by
    fun_prop
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    ?_ (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := by exact ht
      filter_upwards [Measure.ae_ne volume 1] with u hu
      simpa [bound, K] using
        planarTaylorDiscreteQuotient_norm_le k β hk hβ hβ₂ u t hu ht0) hboundInt (by
      filter_upwards [Measure.ae_ne volume 1] with u hu
      exact planarTaylorDiscreteQuotient_tendsto k β u hu)
  filter_upwards [] with t
  exact (integrable_planarTaylorDiscreteQuotient k β hk hβ hβ₂ hβlin t).aestronglyMeasurable

/-! The positive Riesz convolution and scaling determine the corrected Taylor integral. -/

/-- The coefficient of the corrected Taylor parent, recovered from its dominated discrete
Laplacian. -/
theorem planarTaylor_constant_from_discrete_laplacian (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) :
    ∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u =
      DOZZ.planarGaussConstant k β := by
  let α := 2 + k - β
  let A := ∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u
  let l := 𝓝[≠] (0 : ℝ)
  let P : ℝ → ℝ := fun t =>
    ((∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 + (t : ℂ)) u) +
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - (t : ℂ)) u) +
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 + (t : ℂ) * Complex.I) u) +
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β (1 - (t : ℂ) * Complex.I) u) -
      4 * A) / t ^ 2
  have hα : 0 < α := by linarith
  have hscale (z : ℂ) :
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u) = ‖z‖ ^ α * A := id (planarTaylorRemainder_integral_scale_norm k β hk hβ hβ₂ z)
  have hParentEq : P =ᶠ[l]
      fun t => A * normPowerDiscreteLaplacian α t 1 := by
    filter_upwards [] with t
    simp [P, hscale]
    simp only [normPowerDiscreteLaplacian, norm_one, Real.one_rpow]
    ring
  have hRad := norm_rpow_discrete_laplacian_tendsto α 1 (by norm_num)
  have hParentLimit : Tendsto P l (𝓝 (α ^ 2 * A)) := by
    simpa [norm_one, Real.one_rpow, mul_assoc, mul_left_comm, mul_comm] using (tendsto_const_nhds.mul hRad).congr' hParentEq.symm
  have hCoeff := tendsto_nhds_unique (by simpa [MeasureTheory.integral_const_mul] using (planarTaylorDiscreteQuotient_integral_tendsto k β hk hβ hβ₂ hβlin).congr' (by
    filter_upwards [] with t
    simpa [P, A] using
      integral_planarTaylorDiscreteQuotient k β hk hβ hβ₂ hβlin t)) hParentLimit
  let G := Real.pi *
    (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) * Real.Gamma ((β - k) / 2) /
      (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
        Real.Gamma (1 + (k - β) / 2)))
  have hRealCoeff : k ^ 2 * G = α ^ 2 * A := by
    simpa [positive_riesz_convolution_integral k β hk hβ hβ₂ 1 (by norm_num)] using hCoeff
  have hαsq := pow_ne_zero 2 hα.ne'
  have hA : A = (k ^ 2 / α ^ 2) * G := by
    grind
  have hratio : k ^ 2 / α ^ 2 = (k / 2) ^ 2 / (α / 2) ^ 2 := by
    ring
  have hconst := positive_riesz_coefficient_eq_planarGaussConstant k β hk hβ hβ₂
  grind

/-! A dominated discrete-Laplacian limit for the difference parent integral. -/

/-- The four-direction discrete Laplacian of the first-order-subtracted difference kernel. -/
def planarDifferenceDiscreteQuotient (k β : ℝ) (t : ℝ) (u : ℂ) : ℝ :=
  (DOZZ.planarDifferenceKernel k β (1 + (t : ℂ)) u +
    DOZZ.planarDifferenceKernel k β (1 - (t : ℂ)) u +
    DOZZ.planarDifferenceKernel k β (1 + (t : ℂ) * Complex.I) u +
    DOZZ.planarDifferenceKernel k β (1 - (t : ℝ) * Complex.I) u -
    4 * DOZZ.planarDifferenceKernel k β 1 u) / t ^ 2

private theorem integrable_planarDifferenceDiscreteNumerator (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) (t : ℝ) :
    Integrable (fun u =>
      DOZZ.planarDifferenceKernel k β (1 + (t : ℂ)) u +
        DOZZ.planarDifferenceKernel k β (1 - (t : ℂ)) u +
        DOZZ.planarDifferenceKernel k β (1 + (t : ℂ) * Complex.I) u +
        DOZZ.planarDifferenceKernel k β (1 - (t : ℝ) * Complex.I) u -
        4 * DOZZ.planarDifferenceKernel k β 1 u) volume := by
  have h₁ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail (1 + (t : ℂ))
  have h₂ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail (1 - (t : ℂ))
  have h₃ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail
    (1 + (t : ℂ) * Complex.I)
  have h₄ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail
    (1 - (t : ℝ) * Complex.I)
  have h₀ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail 1
  fun_prop

/-- The difference discrete quotient is integrable at every step, including the totalized zero step. -/
theorem integrable_planarDifferenceDiscreteQuotient (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) (t : ℝ) :
    Integrable (planarDifferenceDiscreteQuotient k β t) volume := by
  have hN := integrable_planarDifferenceDiscreteNumerator k β hk hβ hβ₂ hβtail t
  unfold planarDifferenceDiscreteQuotient
  fun_prop

/-- Integrating the difference quotient gives the corresponding quotient of parent integrals. -/
theorem integral_planarDifferenceDiscreteQuotient (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) (t : ℝ) :
    (∫ u : ℂ, planarDifferenceDiscreteQuotient k β t u) =
      ((∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 + (t : ℂ)) u) +
        (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 - (t : ℂ)) u) +
        (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 + (t : ℂ) * Complex.I) u) +
        (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 - (t : ℝ) * Complex.I) u) -
        4 * (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u)) / t ^ 2 := by
  have h₁ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail (1 + (t : ℂ))
  have h₂ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail (1 - (t : ℂ))
  have h₃ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail
    (1 + (t : ℂ) * Complex.I)
  have h₄ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail
    (1 - (t : ℝ) * Complex.I)
  have h₀ := integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail 1
  let f₁ := DOZZ.planarDifferenceKernel k β (1 + t)
  let f₂ := DOZZ.planarDifferenceKernel k β (1 - t)
  let f₃ := DOZZ.planarDifferenceKernel k β (1 + t * Complex.I)
  let f₄ := DOZZ.planarDifferenceKernel k β (1 - t * Complex.I)
  let f₀ := DOZZ.planarDifferenceKernel k β 1
  have hf₁ := h₁
  have hf₂ := h₂
  have hf₃ := h₃
  have hf₄ := h₄
  let N : ℂ → ℝ := fun u => f₁ u + f₂ u + f₃ u + f₄ u - 4 * f₀ u
  have hsum : (∫ u : ℂ, N u) =
      (∫ u : ℂ, f₁ u) + (∫ u : ℂ, f₂ u) + (∫ u : ℂ, f₃ u) +
        (∫ u : ℂ, f₄ u) - 4 * (∫ u : ℂ, f₀ u) := by
    refine Eq.trans (integral_sub
      (((hf₁.add hf₂).add hf₃).add hf₄) (h₀.const_mul 4)) ?_
    conv_lhs => lhs; equals (((∫ u : ℂ, f₁ u) + (∫ u : ℂ, f₂ u)) + (∫ u : ℂ, f₃ u)) +
      (∫ u : ℂ, f₄ u) =>
      conv_rhs => arg 1; equals (∫ u : ℂ, (f₁ u + f₂ u) + f₃ u) =>
        symm
        rw [← integral_add hf₁ hf₂]
        exact integral_add (hf₁.add hf₂) hf₃
      exact integral_add ((hf₁.add hf₂).add hf₃) hf₄
    rw [integral_const_mul]
  rw [show (planarDifferenceDiscreteQuotient k β t) =
    ((t ^ 2)⁻¹ * N ·) by
    funext u
    simp [planarDifferenceDiscreteQuotient, N, f₁, f₂, f₃, f₄, f₀,
      div_eq_mul_inv, mul_comm],
    integral_const_mul, hsum]
  ring

/-- The difference quotient is the positive radial Laplacian kernel after cancellation. -/
theorem planarDifferenceDiscreteQuotient_eq_kernel (k β : ℝ) (t : ℝ) (ht : t ≠ 0)
    (u : ℂ) :
    planarDifferenceDiscreteQuotient k β t u =
      ‖u‖ ^ (-β) * normPowerDiscreteLaplacian k t (u - 1) := by
  have h₂ : u - (1 - t) = (u - 1) + t := by ring
  have h₃ : u - (1 + t * Complex.I) = (u - 1) - t * Complex.I := by ring
  have h₄ : u - (1 - t * Complex.I) = (u - 1) + t * Complex.I := by ring
  rw [planarDifferenceDiscreteQuotient]
  conv_lhs => lhs; equals (‖u - (1 + t)‖ ^ k + ‖u - (1 - t)‖ ^ k +
    ‖u - (1 + t * Complex.I)‖ ^ k +
    ‖u - (1 - t * Complex.I)‖ ^ k - 4 * ‖u - 1‖ ^ k) /
    ‖u‖ ^ β =>
    simp only [DOZZ.planarDifferenceKernel]
    ring
  rw [show u - (1 + t) = (u - 1) - t by ring, h₂, h₃, h₄]
  simp [Real.rpow_neg (norm_nonneg u), normPowerDiscreteLaplacian]
  ring

/-- The first-subtraction quotient coincides with the corrected Taylor quotient after the
counterterm cancels under the four-direction Laplacian. -/
theorem planarDifferenceDiscreteQuotient_eq_taylor (k β : ℝ) (t : ℝ) (ht : t ≠ 0)
    (u : ℂ) :
    planarDifferenceDiscreteQuotient k β t u = planarTaylorDiscreteQuotient k β t u := by
  rw [planarDifferenceDiscreteQuotient_eq_kernel k β t ht,
    planarTaylorDiscreteQuotient_eq_kernel]

/-- Dominated convergence identifies the limiting integral with the positive Riesz convolution. -/
theorem planarDifferenceDiscreteQuotient_integral_tendsto (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) :
    Tendsto (fun t => ∫ u : ℂ, planarDifferenceDiscreteQuotient k β t u)
      (𝓝[≠] 0)
      (𝓝 (∫ u : ℂ, k ^ 2 * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))) := by
  let K := 2 * (2 * (k * (1 + (15 / 4) * ((1 - k / 2) *
    (1 / 4) ^ (k / 2 - 2)))) + 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))
  let bound : ℂ → ℝ := fun u => K * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
  have hK : 0 ≤ K := by
    dsimp [K]
    have hk₂ : 0 < 1 - k / 2 := by linarith
    positivity
  have hRiesz := positive_riesz_convolution_integrable k β hk hβ hβ₂ 1 (by norm_num)
  have hboundInt : Integrable bound volume := by
    fun_prop
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    ?_ (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := by exact ht
      filter_upwards [Measure.ae_ne volume 1] with u hu
      rw [planarDifferenceDiscreteQuotient_eq_taylor k β t ht0 u]
      simpa [bound, K] using
        planarTaylorDiscreteQuotient_norm_le k β hk hβ hβ₂ u t hu ht0) hboundInt (by
      filter_upwards [Measure.ae_ne volume 1] with u hu
      /- The pointwise limit of the difference-parent quotient is the positive Riesz kernel. -/
      have htEvent : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
      have hEq : (planarDifferenceDiscreteQuotient k β · u) =ᶠ[𝓝[≠] 0]
          (planarTaylorDiscreteQuotient k β · u) := by
        filter_upwards [htEvent] with t ht
        exact planarDifferenceDiscreteQuotient_eq_taylor k β t ht u
      exact (planarTaylorDiscreteQuotient_tendsto k β u hu).congr' hEq.symm)
  filter_upwards [] with t
  exact (integrable_planarDifferenceDiscreteQuotient k β hk hβ hβ₂ hβtail t).aestronglyMeasurable

/-! The KRV difference integral follows from scaling and its Riesz discrete Laplacian. -/

/-- The coefficient of the first-subtracted parent, recovered from its dominated discrete
Laplacian. -/
theorem planarDifference_constant_from_discrete_laplacian (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) :
    ∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u =
      DOZZ.planarGaussConstant k β := by
  let α := 2 + k - β
  let A := ∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u
  let l := 𝓝[≠] (0 : ℝ)
  let P : ℝ → ℝ := fun t =>
    ((∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 + (t : ℂ)) u) +
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 - (t : ℂ)) u) +
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 + (t : ℂ) * Complex.I) u) +
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β (1 - (t : ℝ) * Complex.I) u) -
      4 * A) / t ^ 2
  have hα : 0 < α := by linarith
  have hscale (z : ℂ) :
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u) = ‖z‖ ^ α * A := id (planarDifferenceKernel_integral_scale_norm k β hk hβ hβ₂ z)
  have hParentEq : P =ᶠ[l]
      fun t => A * normPowerDiscreteLaplacian α t 1 := by
    filter_upwards [] with t
    simp [P, hscale]
    simp only [normPowerDiscreteLaplacian, norm_one, Real.one_rpow]
    ring
  have hRad := norm_rpow_discrete_laplacian_tendsto α 1 (by norm_num)
  have hParentLimit : Tendsto P l (𝓝 (α ^ 2 * A)) := by
    simpa [norm_one, Real.one_rpow, mul_assoc, mul_left_comm, mul_comm] using (tendsto_const_nhds.mul hRad).congr' hParentEq.symm
  have hDctP := (planarDifferenceDiscreteQuotient_integral_tendsto
    k β hk hβ hβ₂ hβtail).congr' (by
    filter_upwards [] with t
    simpa [P, A] using
      integral_planarDifferenceDiscreteQuotient k β hk hβ hβ₂ hβtail t)
  have hCoeff := tendsto_nhds_unique (by simpa [MeasureTheory.integral_const_mul] using hDctP) hParentLimit
  let G := Real.pi *
    (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) * Real.Gamma ((β - k) / 2) /
      (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
        Real.Gamma (1 + (k - β) / 2)))
  have hRealCoeff : k ^ 2 * G = α ^ 2 * A := by
    simpa [positive_riesz_convolution_integral k β hk hβ hβ₂ 1 (by norm_num)] using hCoeff
  have hαsq := pow_ne_zero 2 hα.ne'
  have hA : A = (k ^ 2 / α ^ 2) * G := by
    grind
  have hratio : k ^ 2 / α ^ 2 = (k / 2) ^ 2 / (α / 2) ^ 2 := by
    ring
  have hconst := positive_riesz_coefficient_eq_planarGaussConstant k β hk hβ hβ₂
  grind

/-- Proof of the difference-integral statement `DOZZ.planar_difference_integral`. -/
theorem planar_difference_integral (k β : ℝ) (hk : 0 < k)
    (hβ : k + 1 < β) (hβ₂ : β < 2) :
    ∀ z : ℂ, Integrable (DOZZ.planarDifferenceKernel k β z) volume ∧
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u : ℂ) =
        (‖z‖ ^ (2 + k - β) : ℝ) * DOZZ.planarGaussConstant k β := by
  intro z
  refine ⟨integrable_planarDifferenceKernel k β hk (by linarith) hβ₂ hβ z, ?_⟩
  rw [integral_complex_ofReal]
  trans Complex.ofReal (‖z‖ ^ (2 + k - β)) *
    Complex.ofReal (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u)
  · refine Eq.trans (congrArg Complex.ofReal (planarDifferenceKernel_integral_scale_norm k β hk (by linarith) hβ₂ z)) ?_
    simp
  rw [planarDifference_constant_from_discrete_laplacian k β hk (by linarith) hβ₂ hβ]

/-! The pure Wirtinger integral follows from the real second derivative and the mixed Riesz
convolution. -/

private theorem continuousAt_realGamma_of_pos (x : ℝ) (hx : 0 < x) :
    ContinuousAt Real.Gamma x := by
  have hReal := Complex.continuous_re.continuousAt.comp ((Complex.continuousAt_Gamma _ (by
    intro m hm
    have hxEq : x = -m := by exact_mod_cast hm
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith)).comp
    Complex.continuous_ofReal.continuousAt)
  assumption

private def planarRieszCoefficientReal (k β : ℝ) : ℝ :=
  ((k / 2) ^ 2 / ((2 + k - β) / 2) ^ 2) * Real.pi *
    (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
      Real.Gamma ((β - k) / 2) /
        (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
          Real.Gamma (1 + (k - β) / 2)))

private def planarWirtingerTargetReal (k β : ℝ) : ℝ :=
  ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) *
    planarRieszCoefficientReal k β

private theorem half_cancel (x : ℝ) : x * (1 / 2) + x * (-1 / 2) = 0 := by ring

private theorem planarRealSecondDifferenceLimit_decompose (k β : ℝ) (u : ℂ)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    planarRealSecondDifferenceLimit k β u =
      2 * ((k / 2) * (k / 2 - 1) *
          (DOZZ.planarWirtingerKernel k β 1 u).re +
        (k / 2) ^ 2 * DOZZ.planarMixedKernel k β 1 u) := by
  let v : ℂ := u - 1
  let r : ℝ := ‖u‖
  let s := ‖v‖
  have hr : 0 < r := by exact norm_pos_iff.mpr hu0
  have hs : 0 < s := by exact norm_pos_iff.mpr (by
                        dsimp [v]
                        exact sub_ne_zero.mpr hu1)
  have hsqre : (v ^ 2).re = 2 * v.re ^ 2 - s ^ 2 := by
    rw [pow_two, Complex.mul_re]
    have hnorm : s ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      trans Complex.normSq v
      · exact (Complex.normSq_eq_norm_sq v).symm
      simp [Complex.normSq_apply, pow_two]
    linear_combination hnorm
  have hsqnorm : Complex.normSq (v ^ 2) = s ^ 4 := by
    rw [pow_two, Complex.normSq_mul, Complex.normSq_eq_norm_sq]
    ring
  have hM : DOZZ.planarMixedKernel k β 1 u =
      r ^ (-β) * s ^ (k - 2) := by
    unfold DOZZ.planarMixedKernel
    rw [show u - 1 = v by rfl, div_eq_mul_inv, Real.rpow_neg (norm_nonneg u)]
    ring
  have hpow₁ : (s ^ 2) ^ (k / 2 - 2) = s ^ (k - 4) := by
    have hbase := (Real.rpow_natCast s 2).symm
    trans s ^ (2 * (k / 2 - 2))
    · refine Eq.trans ?_ (Real.rpow_mul hs.le 2 _).symm
      simp
    ring
  have hpowAdd : s ^ (k - 4) * s ^ 2 = s ^ (k - 2) := by
    rw [congrArg (fun x : ℝ => s ^ (k - 4) * x)
      (Real.rpow_natCast s 2).symm]
    refine Eq.trans (Real.rpow_add hs _ 2).symm ?_
    ring
  rw [planarRealSecondDifferenceLimit]
  conv_rhs => rhs; lhs; rhs; equals r ^ (-β) * ((s ^ k : ℝ) / v ^ 2).re =>
    unfold DOZZ.planarWirtingerKernel
    have hshift : 1 - u = -v := by ring
    rw [hshift, neg_sq]
    rw [show (((s ^ k : ℝ) : ℂ) / (v ^ 2 * ((r ^ β : ℝ) : ℂ))) =
      (((s ^ k : ℝ) : ℂ) / v ^ 2) / (r ^ β : ℝ) by
      ring,
      Complex.div_ofReal_re, Real.rpow_neg (norm_nonneg u)]
    ring
  conv_rhs => rhs; lhs; rhs; rhs; equals s ^ (k - 4) * (2 * v.re ^ 2 - s ^ 2) =>
    simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    simp [hsqre, hsqnorm, zero_div, add_zero]
    trans (s ^ k / s ^ 4) * (2 * v.re ^ 2 - s ^ 2)
    · ring
    conv_lhs => arg 1; equals s ^ (k - 4) =>
      rw [← Real.rpow_natCast s 4]
      exact (Real.rpow_sub hs k 4).symm
  rw [hM, hpow₁, show (s ^ 2) ^ (k / 2 - 1) = s ^ (k - 2) by
    trans s ^ (2 * (k / 2 - 1))
    · refine Eq.trans ?_ (Real.rpow_mul hs.le 2 _).symm
      simp
    ring]
  dsimp [r, v]
  ring_nf
  have hpowAddNF : s ^ (-4 + k) * s ^ (2 : ℝ) = s ^ (-2 + k) := by
    simpa [sub_eq_add_neg, add_comm] using hpowAdd
  simp_rw [← hpowAddNF]
  let R := ‖u‖ ^ (-β)
  let S := s ^ (-4 + k)
  have hR : R = ‖u‖ ^ (-β) := rfl
  have hS : S = s ^ (-4 + k) := rfl
  simp_rw [← hR, ← hS]
  ring_nf
  grind

private theorem planarWirtinger_integral_at_one_from_parent (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (A : ℝ)
    (hA : A = DOZZ.planarGaussConstant k β)
    (hsecond : (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) =
      (2 + k - β) * (1 + k - β) * A) :
    (k / 2) * (k / 2 - 1) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β := by
  let W : ℂ → ℂ := DOZZ.planarWirtingerKernel k β 1
  let M : ℂ → ℝ := DOZZ.planarMixedKernel k β 1
  let q := k / 2
  let p := q * (q - 1)
  let α := 2 + k - β
  let X := ∫ u : ℂ, (W u).re
  let m := ∫ u : ℂ, M u
  have hWInt : Integrable W volume := by
    apply (integrable_planarWirtingerKernel_iff k β hk 1 (by norm_num)).2
    exact ⟨hβ, hβ₂⟩
  have hMData := planar_mixed_integral k β hk hβ hβ₂ 1 (by norm_num)
  have hMInt := hMData.1
  have hXInt : Integrable (fun u => (W u).re) volume := hWInt.re
  have hdecompAE : (planarRealSecondDifferenceLimit k β) =ᵐ[volume]
      fun u => 2 * (p * (W u).re + q ^ 2 * M u) := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume 1] with u hu0 hu1
    simpa [p, q, W, M] using planarRealSecondDifferenceLimit_decompose k β u hu0 hu1
  have hdecomp : (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) =
      2 * (p * X + q ^ 2 * m) := by
    rw [integral_congr_ae hdecompAE, integral_const_mul,
      integral_add (hXInt.const_mul p) (hMInt.const_mul (q ^ 2)), integral_const_mul,
      integral_const_mul]
  have hWself := (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (by
    intro u
    change DOZZ.planarWirtingerKernel k β 1 (star u) =
      star (DOZZ.planarWirtingerKernel k β 1 u)
    rw [DOZZ.planarWirtingerKernel, DOZZ.planarWirtingerKernel]
    conv_lhs => lhs; rhs; rw [show star u - 1 = star (u - 1) by simp, norm_star]
    simp))) (integral_conj)).symm.trans (by
    exact (LinearIsometryEquiv.measurePreserving Complex.conjLIE).integral_comp
      Complex.conjLIE.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding W)
  have hsecond' : (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) =
      α * (α - 1) * A := by
    grind
  have htarget : Complex.ofReal (p * X) =
      Complex.ofReal ((α / 2) * (α / 2 - 1)) * DOZZ.planarGaussConstant k β := by
    have hbalanceReal :=
      Complex.ofReal_injective (by
        exact Eq.trans (congrArg Complex.ofReal hsecond'.symm) (congrArg Complex.ofReal hdecomp))
    calc
      _ = Complex.ofReal (α * (α - 1) / 2 * A - q ^ 2 * m) :=
        congrArg Complex.ofReal (by linear_combination (-1 / 2) * hbalanceReal)
      _ = Complex.ofReal (α * (α - 1) / 2 * A) - Complex.ofReal (q ^ 2 * m) :=
        Complex.ofReal_sub _ _
      _ = Complex.ofReal (α * (α - 1) / 2) * A - Complex.ofReal (q ^ 2 * m) := by
        simp
      _ = Complex.ofReal (α * (α - 1) / 2) * DOZZ.planarGaussConstant k β -
          (α / 2) ^ 2 * DOZZ.planarGaussConstant k β := by rw [hA]
                                                           conv_lhs => arg 2; equals (α / 2) ^ 2 *
                                                             DOZZ.planarGaussConstant k β =>
                                                             simpa [M, m, q, α, norm_one, Real.one_rpow] using hMData.2
      _ = Complex.ofReal (α * (α - 1) / 2) * DOZZ.planarGaussConstant k β -
          Complex.ofReal ((α / 2) ^ 2) * DOZZ.planarGaussConstant k β := by simp
      _ = Complex.ofReal (α * (α - 1) / 2 - (α / 2) ^ 2) *
          DOZZ.planarGaussConstant k β := by
        rw [Complex.ofReal_sub]
        ring
    ring
  conv_lhs => rhs; equals X =>
    refine Eq.trans (Complex.conj_eq_iff_re.mp hWself).symm ?_
    exact congrArg Complex.ofReal (integral_re hWInt).symm
  simpa [p, q, α] using htarget

private theorem planarWirtinger_integral_at_one_value (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβne : β ≠ k + 1) :
    (k / 2) * (k / 2 - 1) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β := by
  rcases lt_or_gt_of_ne hβne with hTaylor | hDifference
  · let A := ∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u
    have hA : A = DOZZ.planarGaussConstant k β := by
      /- Proof of the corrected Taylor integral statement `DOZZ.planar_taylor_integral`. -/
      have planar_taylor_integral :
          ∀ z : ℂ, Integrable (DOZZ.planarTaylorRemainder k β z) volume ∧
            (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u : ℂ) =
              (‖z‖ ^ (2 + k - β) : ℝ) * DOZZ.planarGaussConstant k β := by
        intro z
        refine ⟨integrable_planarTaylorRemainder k β hk hβ hβ₂ hTaylor z, ?_⟩
        rw [integral_complex_ofReal]
        trans Complex.ofReal (‖z‖ ^ (2 + k - β)) *
          Complex.ofReal (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u)
        · refine Eq.trans (congrArg Complex.ofReal (planarTaylorRemainder_integral_scale_norm k β hk hβ hβ₂ z)) ?_
          simp
        rw [planarTaylor_constant_from_discrete_laplacian k β hk hβ hβ₂ hTaylor]
      simpa [A, norm_one, Real.one_rpow, integral_complex_ofReal] using
        ((planar_taylor_integral) 1).2
    have hsecond := planarTaylor_real_second_derivative_relation k β hk hβ hβ₂ hTaylor
    exact planarWirtinger_integral_at_one_from_parent k β hk hβ hβ₂ A hA
      (by assumption)
  · let A := ∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u
    have hsecond := planarDifference_real_second_derivative_relation k β hk
      (by linarith) hβ₂ hDifference
    refine planarWirtinger_integral_at_one_from_parent k β hk hβ hβ₂ A ?_
      (by assumption)
    simpa [A, norm_one, Real.one_rpow, integral_complex_ofReal] using
      ((planar_difference_integral k β hk hDifference hβ₂) 1).2

private theorem planarWirtinger_integral_tendsto_parameter (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) :
    Tendsto (fun b : ℝ => ∫ u : ℂ, DOZZ.planarWirtingerKernel k b 1 u)
      (𝓝 β) (𝓝 (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u)) := by
  let δ : ℝ := min ((β - k) / 2) ((2 - β) / 2)
  let βlo : ℝ := β - δ
  let βhi : ℝ := β + δ
  let B : ℂ → ℝ := fun u =>
    ‖u‖ ^ (-βlo) * ‖u - 1‖ ^ (k - 2) +
      ‖u‖ ^ (-βhi) * ‖u - 1‖ ^ (k - 2)
  have hδ : 0 < δ := by positivity
  have hklo : k < βlo := by
    dsimp [βlo, δ]
    have hmin : min ((β - k) / 2) ((2 - β) / 2) ≤ (β - k) / 2 := min_le_left _ _
    linarith
  have hhi₂ : βhi < 2 := by
    dsimp [βhi, δ]
    have hmin : min ((β - k) / 2) ((2 - β) / 2) ≤ (2 - β) / 2 := min_le_right _ _
    linarith
  have hβlo : βlo < β := by linarith
  have hβhi : β < βhi := by linarith
  have hparam : ∀ᶠ b : ℝ in 𝓝 β, βlo < b ∧ b < βhi := by
    filter_upwards [Ioo_mem_nhds hβlo hβhi] with b hb
    exact ⟨hb.1, hb.2⟩
  have hlowInt := positive_riesz_convolution_integrable k βlo hk hklo
    (by linarith)
    (1 : ℂ) (by norm_num)
  have hhighInt := positive_riesz_convolution_integrable k βhi hk
    (by linarith) hhi₂
    (1 : ℂ) (by norm_num)
  have hBInt := hlowInt.add hhighInt
  have hmeas : ∀ᶠ b : ℝ in 𝓝 β,
      AEStronglyMeasurable (DOZZ.planarWirtingerKernel k b 1) volume := by
    filter_upwards [hparam] with b hb
    exact ((integrable_planarWirtingerKernel_iff k b hk 1 (by norm_num)).2
      ⟨by linarith, by linarith⟩).aestronglyMeasurable
  have hlim : ∀ᵐ u ∂volume, Tendsto
      (DOZZ.planarWirtingerKernel k · 1 u) (𝓝 β)
      (𝓝 (DOZZ.planarWirtingerKernel k β 1 u)) := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume 1] with u hu0 hu1
    have hpow : Tendsto (‖u‖ ^ ·) (𝓝 β) (𝓝 (‖u‖ ^ β)) :=
      (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hu0)).tendsto
    let N : ℂ := (‖u - 1‖ ^ k : ℝ)
    have hkernel : Tendsto
        (fun b : ℝ => N / ((1 - u) ^ 2 * ((‖u‖ ^ b : ℝ) : ℂ)))
        (𝓝 β) (𝓝 (N / ((1 - u) ^ 2 * ((‖u‖ ^ β : ℝ) : ℂ)))) := by
      exact tendsto_const_nhds.div (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hpow)) (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hu1))) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu0) β).ne'))
    simpa [N, DOZZ.planarWirtingerKernel] using hkernel
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B
    hmeas ?_ hBInt hlim
  filter_upwards [hparam] with b hb
  filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume 1] with u hu0 hu1
  have hrpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnorm := norm_planarWirtingerKernel_eq k b 1 u hu0 hu1
  conv_lhs => equals ‖u‖ ^ (-b) * ‖u - 1‖ ^ (k - 2) =>
    rw [hnorm, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg u)]
    ring
  by_cases hrle : ‖u‖ ≤ 1
  · have hpow : ‖u‖ ^ (-b) ≤ ‖u‖ ^ (-βhi) :=
      Real.rpow_le_rpow_of_exponent_ge hrpos hrle (by linarith)
    have hsnonneg : 0 ≤ ‖u - 1‖ ^ (k - 2) := Real.rpow_nonneg (norm_nonneg _) _
    refine le_trans (mul_le_mul_of_nonneg_right hpow hsnonneg) ?_
    bound
  · have hrge : 1 ≤ ‖u‖ := le_of_not_ge hrle
    have hpow : ‖u‖ ^ (-b) ≤ ‖u‖ ^ (-βlo) :=
      Real.rpow_le_rpow_of_exponent_le hrge (by linarith)
    have hsnonneg : 0 ≤ ‖u - 1‖ ^ (k - 2) := Real.rpow_nonneg (norm_nonneg _) _
    refine le_trans (mul_le_mul_of_nonneg_right hpow hsnonneg) ?_
    bound

private theorem planarWirtingerTargetReal_continuousAt (k : ℝ) (hk : 0 < k)
    (hk1 : k < 1) :
    ContinuousAt (planarWirtingerTargetReal k) (k + 1) := by
  let qA : ℝ → ℝ := fun b => (2 + k - b) / 2
  let N : ℝ → ℝ := fun b =>
    Real.Gamma (1 - b / 2) * Real.Gamma (k / 2) * Real.Gamma ((b - k) / 2)
  let D : ℝ → ℝ := fun b =>
    Real.Gamma (b / 2) * Real.Gamma (1 - k / 2) * Real.Gamma (1 + (k - b) / 2)
  have hqA : ContinuousAt qA (k + 1) := by
    fun_prop
  have hqA0 : qA (k + 1) ≠ 0 := by
    conv_lhs => equals 1 / 2 => ring
    norm_num
  have harg1 : ContinuousAt (1 - · / 2) (k + 1) := by fun_prop
  have harg2 : ContinuousAt (· / 2) (k + 1) := by fun_prop
  have harg3 : ContinuousAt (fun b => (b - k) / 2) (k + 1) := by fun_prop
  have harg6 : ContinuousAt (fun b => 1 + (k - b) / 2) (k + 1) := by fun_prop
  have hΓ1 : ContinuousAt (fun b => Real.Gamma (1 - b / 2)) (k + 1) := by
    have hp : 0 < 1 - (k + 1) / 2 := by linarith
    have hcomp := (continuousAt_realGamma_of_pos _ hp).comp_of_eq harg1 (by ring)
    exact hcomp
  have hΓ2 : ContinuousAt (fun b => Real.Gamma (b / 2)) (k + 1) := by
    have hp : 0 < (k + 1) / 2 := by linarith
    have hcomp := (continuousAt_realGamma_of_pos _ hp).comp_of_eq harg2 (by ring)
    exact hcomp
  have hΓ3 : ContinuousAt (fun b => Real.Gamma ((b - k) / 2)) (k + 1) := by
    have hp : 0 < ((k + 1) - k) / 2 := by norm_num
    have hcomp := (continuousAt_realGamma_of_pos _ hp).comp_of_eq harg3 (by ring)
    exact hcomp
  have hΓ6 : ContinuousAt (fun b => Real.Gamma (1 + (k - b) / 2)) (k + 1) := by
    have hp : 0 < 1 + (k - (k + 1)) / 2 := by norm_num
    have hcomp := (continuousAt_realGamma_of_pos _ hp).comp_of_eq harg6 (by ring)
    exact hcomp
  have hN : ContinuousAt N (k + 1) := by
    exact hΓ1.mul continuousAt_const |>.mul hΓ3
  have hD : ContinuousAt D (k + 1) := by
    exact hΓ2.mul continuousAt_const |>.mul hΓ6
  have hDpos : 0 < D (k + 1) := by
    dsimp [D]
    have hp2 : 0 < (k + 1) / 2 := by linarith
    have hp5 : 0 < 1 - k / 2 := by linarith
    have hp6 : 0 < 1 + (k - (k + 1)) / 2 := by norm_num
    exact mul_pos (mul_pos (Real.Gamma_pos_of_pos hp2) (Real.Gamma_pos_of_pos hp5))
      (Real.Gamma_pos_of_pos hp6)
  have hbase : ContinuousAt (fun b => Real.pi * (N b / D b)) (k + 1) :=
    continuousAt_const.mul (hN.div hD hDpos.ne')
  have hfactor : ContinuousAt (fun b => (k / 2) ^ 2 / qA b ^ 2) (k + 1) :=
    continuousAt_const.div (hqA.pow 2) (pow_ne_zero 2 hqA0)
  have hcoeff : ContinuousAt (fun b => qA b * (qA b - 1)) (k + 1) :=
    hqA.mul (hqA.sub continuousAt_const)
  have htarget : ContinuousAt (fun b =>
      qA b * (qA b - 1) * ((k / 2) ^ 2 / qA b ^ 2 * (Real.pi * (N b / D b))))
      (k + 1) := hcoeff.mul (hfactor.mul hbase)
  have hfun : (planarWirtingerTargetReal k) =
      (fun b => qA b * (qA b - 1) *
        ((k / 2) ^ 2 / qA b ^ 2 * (Real.pi * (N b / D b)))) := by
    funext b
    simp only [planarWirtingerTargetReal, planarRieszCoefficientReal, qA, N, D]
    ring
  simpa [hfun] using htarget

private theorem planarWirtingerTargetReal_eq (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) :
    ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β =
      planarWirtingerTargetReal k β := by
  let a := (2 + k - β) / 2
  conv_lhs => lhs; equals Complex.ofReal (a * (a - 1)) =>
    dsimp [a]
    push_cast
    ring
  rw [← positive_riesz_coefficient_eq_planarGaussConstant k β hk hβ hβ₂]
  exact (Complex.ofReal_mul _ _).symm

private theorem planarWirtinger_integral_at_one_value_all (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) :
    (k / 2) * (k / 2 - 1) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) *
        DOZZ.planarGaussConstant k β := by
  by_cases hβne : β ≠ k + 1
  · exact planarWirtinger_integral_at_one_value k β hk hβ hβ₂ hβne
  · have hβeq : β = k + 1 := by
      by_contra h
      exact hβne h
    subst β
    have hk1 : k < 1 := by linarith
    let l := 𝓝[≠] (k + 1)
    let L : ℝ → ℂ := fun b =>
      ((k / 2) * (k / 2 - 1) : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k b 1 u)
    let R : ℝ → ℂ := fun b => planarWirtingerTargetReal k b
    have hleftFull : Tendsto L (𝓝 (k + 1))
        (𝓝 (L (k + 1))) := by
      have hconst : Tendsto (fun _ : ℝ =>
          (((k / 2) * (k / 2 - 1) : ℝ) : ℂ)) (𝓝 (k + 1))
          (𝓝 (((k / 2) * (k / 2 - 1) : ℝ) : ℂ)) := tendsto_const_nhds
      have h := hconst.mul (planarWirtinger_integral_tendsto_parameter k _ hk
        (by linarith) (by linarith))
      simpa [L] using h
    have hleft : Tendsto L l (𝓝 (L (k + 1))) := hleftFull.mono_left nhdsWithin_le_nhds
    have hTcont := planarWirtingerTargetReal_continuousAt k hk hk1
    have hright : Tendsto R l (𝓝 (R (k + 1))) := (Complex.continuous_ofReal.continuousAt.tendsto.comp hTcont.tendsto).mono_left nhdsWithin_le_nhds
    have hinterval : ∀ᶠ b : ℝ in l, k < b ∧ b < 2 := by
      filter_upwards [((eventually_gt_nhds (show k < k + 1 by linarith)).filter_mono nhdsWithin_le_nhds), ((eventually_lt_nhds (show k + 1 < 2 by linarith)).filter_mono nhdsWithin_le_nhds)] with b hb₁ hb₂
      exact ⟨hb₁, hb₂⟩
    have heq : L =ᶠ[l] R := by
      filter_upwards [hinterval, self_mem_nhdsWithin] with b hb hbe
      simpa [L, R] using (planarWirtinger_integral_at_one_value k b hk hb.1 hb.2
        hbe).trans (planarWirtingerTargetReal_eq k b hk hb.1 hb.2)
    refine Eq.trans ?_ (planarWirtingerTargetReal_eq k _ hk
      (by linarith) (by linarith)).symm
    have hh := tendsto_nhds_unique (hleft.congr' heq) hright
    unfold R L at hh
    push_cast at hh
    exact hh

private theorem planarWirtingerKernel_integral_scale (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (ξ z : ℂ) (hξ : ‖ξ‖ = 1) (r : ℝ) (hr : 0 < r)
    (hz : ξ * (r : ℂ) = z) :
    (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =
      (ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) := by
  let g : ℂ → ℂ := fun u => DOZZ.planarWirtingerKernel k β z (ξ * u)
  have hscaling : (∫ u : ℂ, g (r • u)) =
      (r ^ 2)⁻¹ * (∫ u : ℂ, g u) := by
    simpa only [Complex.finrank_real_complex, Complex.real_smul] using Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  have hpoint : (fun u => g (r • u)) = ((ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) *
        DOZZ.planarWirtingerKernel k β 1 ·) := by
    funext u
    unfold g
    by_cases hv0 : u = 0
    · subst u
      simp [DOZZ.planarWirtingerKernel, Real.zero_rpow, ne_of_gt (lt_trans hk hβ)]
    · by_cases hv1 : u = 1
      · subst u
        simp [DOZZ.planarWirtingerKernel, hz, ne_of_gt]
      · have hξ0 : ξ ≠ 0 := by
          intro h
          simp [h] at hξ
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        have hdiff : ξ * (r • u) - ξ * r = ξ * r * (u - 1) := by
          dsimp [HSMul.hSMul]
          ring
        rw [DOZZ.planarWirtingerKernel, DOZZ.planarWirtingerKernel]
        conv_lhs => lhs; rhs; lhs; equals r * ‖u - 1‖ =>
          trans ‖ξ * r * (u - 1)‖
          · refine Eq.trans ?_ (congrArg norm hdiff)
            rw [hz]
          rw [norm_mul, norm_mul, hξ, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr]
        conv_lhs => rhs; rhs; rhs; lhs; rw [norm_mul, hξ, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        conv_lhs => rhs; lhs; equals ξ ^ 2 * r ^ 2 * (1 - u) ^ 2 =>
          trans (ξ * r * (1 - u)) ^ 2
          · rw [hz]
            grind
          ring
        rw [Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg u)]
        field_simp [pow_ne_zero 2 hξ0, pow_ne_zero 2 hr.ne', (Real.rpow_pos_of_pos hr β).ne', (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv0) β).ne', pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hv1)), (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv1)) k).ne']
        rw [show r ^ k = r ^ (k - β - 2) * (r ^ β * r ^ 2) by
          trans r ^ ((k - β - 2) + (β + 2))
          · ring
          rw [Real.rpow_add hr, Real.rpow_add hr β 2]
          simp]
        push_cast
        ring
  rw [hpoint, integral_const_mul] at hscaling
  conv at hscaling => rhs; rhs; equals (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =>
    change (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z (ξ * u)) = _
    let c : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
    simpa only [rotation_apply] using
      (LinearIsometryEquiv.measurePreserving (rotation c)).integral_comp
        (rotation c).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
        _
  have hmul := congrArg (fun x : ℂ => (r ^ 2 : ℝ) * x) hscaling
  have hrpowC : ((r ^ 2 : ℝ) : ℂ) * (r ^ (k - β - 2) : ℝ) =
      (r ^ (k - β) : ℝ) := by
    conv_rhs => arg 1; equals r ^ 2 * r ^ (k - β - 2) =>
      symm
      rw [← Real.rpow_natCast r 2]
      refine Eq.trans (Real.rpow_add hr 2 _).symm ?_
      ring
    exact (Complex.ofReal_mul _ _).symm
  have hleft : (r ^ 2 : ℝ) *
      ((ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u)) =
      (ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) := by
    grind
  have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hr.ne')
  refine Eq.trans ?_ hleft
  refine Eq.trans ?_ hmul.symm
  conv_rhs => equals (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =>
    trans ((r ^ 2 : ℝ) * (r ^ 2)⁻¹) *
      (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u)
    · ac_rfl
    trans ((r ^ 2) * (r ^ 2)⁻¹ : ℝ) *
      (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u)
    · simp
    rw [mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')]
    simp

theorem planar_wirtinger_integral (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) :
    ∀ z : ℂ, z ≠ 0 → Integrable (DOZZ.planarWirtingerKernel k β z) volume ∧
      (k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =
        ((2 + k - β) / 2 : ℝ) * ((2 + k - β) / 2 - 1 : ℝ) *
          (‖z‖ ^ (2 + k - β) : ℝ) / z ^ 2 *
            DOZZ.planarGaussConstant k β := by
  intro z hz
  constructor
  · exact (integrable_planarWirtingerKernel_iff k β hk z hz).2 ⟨hβ, hβ₂⟩
  · let r := ‖z‖
    let ξ := z / r
    have hr : 0 < r := norm_pos_iff.mpr hz
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact div_self (norm_ne_zero_iff.mpr hz)
    have hξ0 : ξ ≠ 0 := by
      intro h
      simp [h] at hξ
    have hξr : ξ * r = z := by
      dsimp [ξ]
      field_simp [hrC]
    have hfactor : (ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) =
        (r ^ (2 + k - β) : ℝ) / z ^ 2 := by
      conv_rhs => arg 1; arg 1; equals r ^ 2 * r ^ (k - β) =>
        rw [← Real.rpow_natCast r 2]
        refine Eq.trans ?_ (Real.rpow_add hr 2 _)
        ring
      conv_rhs => rhs; rw [← hξr]; ring
      field_simp [pow_ne_zero 2 hξ0, pow_ne_zero 2 hrC]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hvalue : (k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =
        ((2 + k - β) / 2 : ℝ) * ((2 + k - β) / 2 - 1 : ℝ) *
          (r ^ (2 + k - β) : ℝ) / z ^ 2 *
            DOZZ.planarGaussConstant k β := by
      calc
        _ = (k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
            ((ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ) *
              (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u)) := by rw [planarWirtingerKernel_integral_scale k β hk hβ
                ξ z hξ r hr hξr]
        _ = ((ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ)) *
            ((k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
              (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u)) := by ring
        _ = ((ξ ^ 2)⁻¹ * (r ^ (k - β) : ℝ)) *
            (((2 + k - β) / 2 : ℝ) * ((2 + k - β) / 2 - 1 : ℝ) *
              DOZZ.planarGaussConstant k β) := by
                push_cast
                rw [planarWirtinger_integral_at_one_value_all k β hk hβ hβ₂]
        _ = _ := by rw [hfactor]; ring
    assumption

end DOZZ.Proofs
