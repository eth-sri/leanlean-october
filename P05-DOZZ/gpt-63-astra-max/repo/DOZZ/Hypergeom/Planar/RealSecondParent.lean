/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.Planar.DifferenceScale
public import DOZZ.Hypergeom.Planar.RieszConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory
open scoped Topology

/-! The complex Wirtinger kernel has the same absolute-value singularities as the real mixed
kernel. These reductions isolate the two-point power-integrability problem used in the sharp
derivative tests. -/

/-- Away from its two singular points, the norm of the Wirtinger kernel is the corresponding
positive two-point power. -/
theorem norm_planarWirtingerKernel_eq (k β : ℝ) (z u : ℂ) (hu : u ≠ 0)
    (huz : u ≠ z) :
    ‖DOZZ.planarWirtingerKernel k β z u‖ =
      ‖u - z‖ ^ (k - 2) / ‖u‖ ^ β := by
  rw [DOZZ.planarWirtingerKernel, norm_div, Complex.norm_real, norm_mul,
    Complex.norm_pow]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  conv_lhs => rhs; lhs; lhs; rw [← norm_neg, neg_sub]
  rw [← Real.rpow_natCast ‖u - z‖ 2, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr huz))]
  ring

/-! Exact integrability tests for the two differentiated planar kernels. -/

private theorem measurable_rpow_of_nonneg_local {f : ℂ → ℝ} (hf : Measurable f)
    (hfn : ∀ u, 0 ≤ f u) (s : ℝ) : Measurable (f · ^ s) := by
  have hrepr : (f · ^ s) =
      fun u => if f u = 0 then 0 ^ s else Real.exp (s * Real.log (f u)) := by
    funext u
    by_cases hu : f u = 0
    · simp [hu]
    · rw [ite_eq_right hu, Real.rpow_def_of_pos (lt_of_le_of_ne (hfn u) (Ne.symm hu))]
      congr 1
      ring
  fun_prop

/-- Exact integrability criterion for the Wirtinger derivative kernel. -/
theorem integrable_planarWirtingerKernel_iff (k β : ℝ) (hk : 0 < k) (z : ℂ) (hz : z ≠ 0) :
    Integrable (DOZZ.planarWirtingerKernel k β z) volume ↔ k < β ∧ β < 2 := by
  have hmeas : Measurable (DOZZ.planarWirtingerKernel k β z) := by
    unfold DOZZ.planarWirtingerKernel
    fun_prop
  rw [← integrable_norm_iff hmeas.aestronglyMeasurable]
  have heq : (‖DOZZ.planarWirtingerKernel k β z ·‖) =ᵐ[volume]
      (fun u => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume z] with u hu0 huz
    refine Eq.trans (norm_planarWirtingerKernel_eq k β z u hu0 huz) ?_
    rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg u)]
    ring
  rw [integrable_congr heq, integrableOn_two_point_rpow_iff (-β) (k - 2) z hz]
  grind

/-! Normalize the Riesz convolution constant to the planar constant `DOZZ.planarGaussConstant`. -/

private theorem lFun_real_argument (x : ℝ) :
    DOZZ.lFun x =
      (Real.Gamma x / Real.Gamma (1 - x) : ℝ) := by
  unfold DOZZ.lFun
  rw [show 1 - x = ((1 - x : ℝ) : ℂ) by
    norm_cast, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_div]

/-- The Riesz convolution coefficient, after the mixed derivative, is the constant
`planarGaussConstant` (erratum K8, see docs/ERRATA-AND-DEVIATIONS.md). -/
theorem positive_riesz_coefficient_eq_planarGaussConstant (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) :
    ((
      ((k / 2) ^ 2 / ((2 + k - β) / 2) ^ 2) * Real.pi *
        (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
          Real.Gamma ((β - k) / 2) /
            (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
              Real.Gamma (1 + (k - β) / 2)))
      : ℝ) : ℂ) =
      DOZZ.planarGaussConstant k β := by
  rw [DOZZ.planarGaussConstant, lFun_real_argument (β / 2), lFun_real_argument (-k / 2), lFun_real_argument (2 - β / 2 + k / 2)]
  norm_cast
  have hb : 0 < k / 2 := by linarith
  have hd : 0 < (β - k) / 2 := by linarith
  have hq : 0 < (2 + k - β) / 2 := by linarith
  have hgNegB : Real.Gamma (1 - k / 2) = (-k / 2) * Real.Gamma (-k / 2) := by
    convert Real.Gamma_add_one (by linarith : -k / 2 ≠ 0) using 1
    ring_nf
  conv_rhs => rhs; rhs; rhs; rhs; equals -((2 + k - β) / 2) => ring
  rw [show 1 + (k - β) / 2 = (2 + k - β) / 2 by ring,
    show 2 - β / 2 + k / 2 = 1 + (2 + k - β) / 2 by ring,
    show 1 - -k / 2 = 1 + k / 2 by ring]
  conv_rhs => rhs; lhs; rhs; rhs; equals (k / 2) * Real.Gamma (k / 2) =>
    conv_lhs => arg 1; equals k / 2 + 1 => ring
    exact Real.Gamma_add_one hb.ne'
  rw [show Real.Gamma (-k / 2) =
    Real.Gamma (1 - k / 2) / (-k / 2) by
    grind]
  conv_rhs => rhs; rhs; lhs; equals ((2 + k - β) / 2) * Real.Gamma ((2 + k - β) / 2) =>
    conv_lhs => arg 1; equals (2 + k - β) / 2 + 1 => ring
    exact Real.Gamma_add_one hq.ne'
  conv_rhs => rhs; rhs; rhs; equals Real.Gamma ((β - k) / 2) / (-((2 + k - β) / 2)) =>
    conv_rhs => arg 1; equals (-((2 + k - β) / 2)) * Real.Gamma (-((2 + k - β) / 2)) =>
      convert Real.Gamma_add_one (by linarith : -((2 + k - β) / 2) ≠ 0) using 1
      ring_nf
    grind
  field_simp

/-- The mixed-kernel integral is the positive Riesz convolution, with its constant normalized to the
coefficient `planarGaussConstant` (erratum K8, see docs/ERRATA-AND-DEVIATIONS.md). -/
theorem planar_mixed_integral (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) :
    ∀ z : ℂ, z ≠ 0 → Integrable (DOZZ.planarMixedKernel k β z) volume ∧
      ((k / 2) ^ 2 * (∫ u : ℂ, DOZZ.planarMixedKernel k β z u) : ℝ) =
        (((2 + k - β) / 2) ^ 2 * ‖z‖ ^ (k - β) : ℝ) *
          DOZZ.planarGaussConstant k β := by
  intro z hz
  have heq : (DOZZ.planarMixedKernel k β z) =ᵐ[volume]
      (fun u => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) := by
    filter_upwards [Measure.ae_ne volume 0] with u hu
    change ‖u - z‖ ^ (k - 2) / ‖u‖ ^ β = _
    rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg u)]
    ring
  have hconv := integral_congr_ae heq ▸ positive_riesz_convolution_integral k β hk hβ hβ₂ z hz
  let q : ℝ := (2 + k - β) / 2
  let C : ℝ := Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
    Real.Gamma ((β - k) / 2) /
      (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
        Real.Gamma (1 + (k - β) / 2)))
  let N : ℝ := ‖z‖ ^ (k - β)
  have hq : 0 < q := by dsimp [q]; linarith
  have halg : (k / 2) ^ 2 * C * N = (q ^ 2 * N) * ((k / 2) ^ 2 / q ^ 2 * C) := by
    field_simp
  refine ⟨?_, ?_⟩
  · rw [integrable_congr heq]
    exact positive_riesz_convolution_integrable k β hk hβ hβ₂ z hz
  rw [← show ((k / 2) ^ 2 / q ^ 2 * C : ℝ) = DOZZ.planarGaussConstant k β by
    refine Eq.trans ?_ (positive_riesz_coefficient_eq_planarGaussConstant k β hk hβ hβ₂)
    grind,
    ← Complex.ofReal_mul]
  grind

/-! The real second derivative is dominated by the positive Riesz kernel. -/

/-- Centered real second difference of the radial power. -/
def normPowerRealSecondDifference (k t : ℝ) (x : ℂ) : ℝ :=
  (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2

/-- The centered second difference of the parent kernel at the normalized center `1`. -/
def planarRealSecondDifferenceQuotient (k β t : ℝ) (u : ℂ) : ℝ :=
  ‖u‖ ^ (-β) * normPowerRealSecondDifference k t (u - 1)

/-- Pointwise limit of the radial real second difference, multiplied by the singular weight. -/
def planarRealSecondDifferenceLimit (k β : ℝ) (u : ℂ) : ℝ :=
  ‖u‖ ^ (-β) *
    ((k / 2) * (k / 2 - 1) * (‖u - 1‖ ^ 2) ^ (k / 2 - 2) *
        (2 * (u - 1).re) ^ 2 +
      (k / 2) * (‖u - 1‖ ^ 2) ^ (k / 2 - 1) * 2)

private theorem measurable_nonneg_rpow {f : ℂ → ℝ} (hf : Measurable f)
    (hfn : ∀ u, 0 ≤ f u) (p : ℝ) : Measurable (f · ^ p) := by
  have hrepr : (f · ^ p) =
      fun u => if f u = 0 then 0 ^ p else Real.exp (p * Real.log (f u)) := by
    funext u
    by_cases hu : f u = 0
    · simp [hu]
    · rw [ite_eq_right hu,
        Real.rpow_def_of_pos (lt_of_le_of_ne (hfn u) (Ne.symm hu))]
      congr 1
      ring
  fun_prop

private theorem measurable_planarRealSecondDifferenceQuotient (k β t : ℝ) :
    Measurable (planarRealSecondDifferenceQuotient k β t) := by
  exact (measurable_nonneg_rpow (by fun_prop) norm_nonneg (-β)).mul
    (by
        unfold normPowerRealSecondDifference
        fun_prop)

/-- A global Riesz majorant for the real second difference at nonzero steps. -/
theorem normPowerRealSecondDifference_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (x : ℂ) (t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    |normPowerRealSecondDifference k t x| ≤
      (2 * (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2))) +
        (3 ^ k + 2 ^ k) * 2 ^ (2 - k))) * ‖x‖ ^ (k - 2) := by
  let C : ℝ := k * (1 + (15 / 4) *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
  let B : ℝ := 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)
  have hglobal := norm_rpow_centered_difference_le_global k hk hk₂ x t hx
  have htNorm : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
    simp
  have ht2 := sq_pos_of_ne_zero ht
  change |(‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k -
    2 * ‖x‖ ^ k) / t ^ 2| ≤ _
  rw [abs_div, abs_of_pos ht2]
  refine le_of_le_of_eq (div_le_div_of_nonneg_right hglobal (le_of_lt ht2)) ?_
  trans (2 * C + B) * ‖x‖ ^ (k - 2)
  · grind
  ring

/-- Integrability of the centered quotient at every step. -/
theorem integrable_planarRealSecondDifferenceQuotient (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (t : ℝ) :
    Integrable (planarRealSecondDifferenceQuotient k β t) volume := by
  by_cases ht : t = 0
  · subst t
    conv_lhs => ext u; simp [planarRealSecondDifferenceQuotient, normPowerRealSecondDifference]
    fun_prop
  · let C := 2 * (k * (1 + (15 / 4) * ((1 - k / 2) *
        (1 / 4) ^ (k / 2 - 2))) + (3 ^ k + 2 ^ k) * 2 ^ (2 - k))
    let bound : ℂ → ℝ := fun u => C * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
    have hC : 0 ≤ C := by
      dsimp [C]
      have hk₂ : 0 < 1 - k / 2 := by linarith
      positivity
    have hRiesz := positive_riesz_convolution_integrable k β hk hβ hβ₂ 1 (by norm_num)
    have hboundInt : Integrable bound volume := by
      fun_prop
    apply hboundInt.mono'
      (measurable_planarRealSecondDifferenceQuotient k β t).aestronglyMeasurable
    filter_upwards [Measure.ae_ne volume 1] with u hu
    have hx := sub_ne_zero.mpr hu
    have hk₂ : k < 2 := by linarith
    have hnorm : 0 ≤ ‖u‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg u) _
    rw [planarRealSecondDifferenceQuotient, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hnorm]
    have hmul := mul_le_mul_of_nonneg_left (normPowerRealSecondDifference_le k hk hk₂ _ t hx ht) hnorm
    exact hmul.trans_eq (by ring)

/-- Dominated convergence for the real second derivative of the normalized parent. -/
theorem planarRealSecondDifferenceQuotient_integral_tendsto (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) :
    Tendsto (fun t => ∫ u : ℂ, planarRealSecondDifferenceQuotient k β t u)
      (𝓝[≠] 0) (𝓝 (∫ u : ℂ, planarRealSecondDifferenceLimit k β u)) := by
  let C := 2 * (k * (1 + (15 / 4) * ((1 - k / 2) *
    (1 / 4) ^ (k / 2 - 2))) + (3 ^ k + 2 ^ k) * 2 ^ (2 - k))
  let bound : ℂ → ℝ := fun u => C * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2))
  have hC : 0 ≤ C := by
    dsimp [C]
    have hk₂ : 0 < 1 - k / 2 := by linarith
    positivity
  have hRiesz := positive_riesz_convolution_integrable k β hk hβ hβ₂ 1 (by norm_num)
  have hboundInt : Integrable bound volume := by
    fun_prop
  have hmeas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (planarRealSecondDifferenceQuotient k β t) volume := by
    filter_upwards [] with t
    exact (integrable_planarRealSecondDifferenceQuotient k β hk hβ hβ₂ t).aestronglyMeasurable
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hmeas ?_ hboundInt (by
      filter_upwards [Measure.ae_ne volume 1] with u hu
      /- Pointwise second derivative limit of the weighted radial kernel. -/
      have hx := sub_ne_zero.mpr hu
      let w := ‖u‖ ^ (-β)
      have hmul : Tendsto
          (w * normPowerRealSecondDifference k · (u - 1))
          (𝓝[≠] 0)
          (𝓝 (w * ((k / 2) * (k / 2 - 1) * (‖u - 1‖ ^ 2) ^ (k / 2 - 2) *
            (2 * (u - 1).re) ^ 2 + (k / 2) * (‖u - 1‖ ^ 2) ^ (k / 2 - 1) * 2))) :=
        tendsto_const_nhds.mul (norm_rpow_real_centered_difference_tendsto k _ hx)
      assumption)
  filter_upwards [self_mem_nhdsWithin] with t ht
  filter_upwards [Measure.ae_ne volume 1] with u hu
  have hx := sub_ne_zero.mpr hu
  have hnorm : 0 ≤ ‖u‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg u) _
  rw [planarRealSecondDifferenceQuotient, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hnorm]
  have hdiff := normPowerRealSecondDifference_le k hk (by linarith) _ t hx ht
  exact (mul_le_mul_of_nonneg_left hdiff hnorm).trans_eq (by ring)

/-! Recover the normalized parent's real second derivative by dominated convergence. -/

/-- Generic real second-derivative identification for a scaled, integrable parent. -/
theorem realSecondDifferenceLimit_integral_eq (k β α A : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (F : ℂ → ℂ → ℝ)
    (hFint : ∀ z : ℂ, Integrable (F z) volume)
    (hFscale : ∀ z : ℂ, (∫ u : ℂ, F z u) = ‖z‖ ^ α * A)
    (hpoint : ∀ t : ℝ, t ≠ 0 → ∀ u : ℂ, u ≠ 0 →
      planarRealSecondDifferenceQuotient k β t u =
        (F (1 + (t : ℂ)) u + F (1 - (t : ℂ)) u - 2 * F 1 u) / t ^ 2) :
    (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) = α * (α - 1) * A := by
  let l := 𝓝[≠] (0 : ℝ)
  let P : ℝ → ℝ := fun t =>
    ((∫ u : ℂ, F (1 + (t : ℂ)) u) + (∫ u : ℂ, F (1 - (t : ℂ)) u) -
      2 * (∫ u : ℂ, F 1 u)) / t ^ 2
  let A₀ := ∫ u : ℂ, F 1 u
  have hA₀ : A₀ = A := by
    simpa using hFscale (1 : ℂ)
  have hParentEq : P =ᶠ[l]
      fun t => A₀ * normPowerRealSecondDifference α t 1 := by
    filter_upwards [] with t
    unfold P
    rw [hFscale, hFscale, hFscale, hA₀]
    simp only [normPowerRealSecondDifference, norm_one, Real.one_rpow]
    ring
  have hRad' : Tendsto (normPowerRealSecondDifference α · 1) l
      (𝓝 (α * (α - 1))) := by
    convert norm_rpow_real_centered_difference_tendsto α (1 : ℂ) (by norm_num) using 1
    · rfl
    · simp [norm_one, Real.one_rpow]
      ring
  have hParentLimit : Tendsto P l (𝓝 (α * (α - 1) * A₀)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (tendsto_const_nhds.mul hRad').congr' hParentEq.symm
  have hDct := planarRealSecondDifferenceQuotient_integral_tendsto k β
    hk hβ hβ₂
  have hQEq :
      (fun t : ℝ => ∫ u : ℂ, planarRealSecondDifferenceQuotient k β t u) =ᶠ[l] P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 := ht
    let N : ℂ → ℝ := fun u => F (1 + (t : ℂ)) u + F (1 - (t : ℂ)) u - 2 * F 1 u
    have hplus := hFint (1 + (t : ℂ))
    have hminus := hFint (1 - (t : ℂ))
    have hsum : (∫ u : ℂ, N u) =
        (∫ u : ℂ, F (1 + (t : ℂ)) u) +
          (∫ u : ℂ, F (1 - (t : ℂ)) u) - 2 * (∫ u : ℂ, F 1 u) := by
      refine Eq.trans (integral_sub (hplus.add hminus) ((hFint 1).const_mul 2)) ?_
      rw [integral_add hplus hminus, integral_const_mul]
    have hIntEq : (∫ u : ℂ, planarRealSecondDifferenceQuotient k β t u) =
        (∫ u : ℂ, N u) / t ^ 2 := by
      rw [integral_congr_ae (by
              filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
              exact hpoint t ht0 u hu), show (N · / t ^ 2) =
              fun u => (t ^ 2)⁻¹ * N u by ac_rfl,
        integral_const_mul]
      ring
    rw [hIntEq, hsum]
  have hlim := tendsto_nhds_unique (hDct.congr' hQEq) hParentLimit
  grind

private def planarTaylorLinearCounterterm (u z : ℂ) : ℝ :=
  (z / u + star z / star u).re

private theorem planarTaylorLinearCounterterm_add (u z w : ℂ) :
    planarTaylorLinearCounterterm u (z + w) =
      planarTaylorLinearCounterterm u z + planarTaylorLinearCounterterm u w := by
  simp only [planarTaylorLinearCounterterm, add_div, star_add, Complex.add_re]
  ring

private theorem planarTaylorLinearCounterterm_centered (u : ℂ) (t : ℝ) :
    planarTaylorLinearCounterterm u (1 + t) +
      planarTaylorLinearCounterterm u (1 - t) -
        2 * planarTaylorLinearCounterterm u 1 = 0 := by
  rw [← planarTaylorLinearCounterterm_add]
  conv_lhs => lhs; rhs; ring
  conv_lhs => lhs; rhs; equals 1 + 1 => norm_num
  rw [planarTaylorLinearCounterterm_add]
  ring

private theorem planarTaylorRealSecondDifference_pointwise (k β t : ℝ) (u : ℂ)
    (hu : u ≠ 0) (ht : t ≠ 0) :
    planarRealSecondDifferenceQuotient k β t u =
      (DOZZ.planarTaylorRemainder k β (1 + t) u +
        DOZZ.planarTaylorRemainder k β (1 - t) u -
        2 * DOZZ.planarTaylorRemainder k β 1 u) / t ^ 2 := by
  have h₁ : u - (1 + t) = (u - 1) - t := by ring
  have h₂ : u - (1 - t) = (u - 1) + t := by ring
  have hnum :
      (‖u - (1 + t)‖ ^ k - ‖u‖ ^ k +
          (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u (1 + t)) +
        (‖u - (1 - t)‖ ^ k - ‖u‖ ^ k +
          (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u (1 - t)) -
        2 * (‖u - 1‖ ^ k - ‖u‖ ^ k +
          (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u 1) =
      ‖(u - 1) + t‖ ^ k + ‖(u - 1) - t‖ ^ k -
        2 * ‖u - 1‖ ^ k := by
    rw [h₁, h₂]
    linear_combination (k / 2 * ‖u‖ ^ k) * (planarTaylorLinearCounterterm_centered u t)
  rw [h₁, h₂] at hnum
  change ‖u‖ ^ (-β) *
      ((‖u - 1 + (t : ℂ)‖ ^ k + ‖u - 1 - (t : ℂ)‖ ^ k -
        2 * ‖u - 1‖ ^ k) / t ^ 2) = _
  rw [Real.rpow_neg (norm_nonneg u) β]
  conv_rhs => arg 1; equals (‖u - 1 + t‖ ^ k + ‖u - 1 - t‖ ^ k -
    2 * ‖u - 1‖ ^ k) / ‖u‖ ^ β =>
    unfold DOZZ.planarTaylorRemainder
    rw [h₁, h₂]
    let Nplus := ‖u - 1 - t‖ ^ k - ‖u‖ ^ k +
      (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u (1 + t)
    let Nminus := ‖u - 1 + t‖ ^ k - ‖u‖ ^ k +
      (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u (1 - t)
    let Nzero := ‖u - 1‖ ^ k - ‖u‖ ^ k +
      (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm u 1
    rw [← add_div, ← mul_div_assoc, ← sub_div]
    congr 1
  field_simp [(Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) β).ne', ht]

theorem planarTaylor_real_second_derivative_relation (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) :
    (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) =
      (2 + k - β) * (1 + k - β) *
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u) := by
  let α := 2 + k - β
  let A := ∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u
  have hFscale (z : ℂ) :
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u) = ‖z‖ ^ α * A := id (planarTaylorRemainder_integral_scale_norm k β hk hβ hβ₂ z)
  have hresult := realSecondDifferenceLimit_integral_eq k β α A hk hβ hβ₂
    _ (integrable_planarTaylorRemainder k β hk hβ hβ₂ hβlin) hFscale (by
      intro t ht u hu
      exact planarTaylorRealSecondDifference_pointwise k β t u hu ht)
  grind

theorem planarDifference_real_second_derivative_relation (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) :
    (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) =
      (2 + k - β) * (1 + k - β) *
        (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u) := by
  let α := 2 + k - β
  let A := ∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u
  have hFscale (z : ℂ) :
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u) = ‖z‖ ^ α * A := id (planarDifferenceKernel_integral_scale_norm k β hk hβ hβ₂ z)
  have hpoint : ∀ t : ℝ, t ≠ 0 → ∀ u : ℂ, u ≠ 0 →
      planarRealSecondDifferenceQuotient k β t u =
        (DOZZ.planarDifferenceKernel k β (1 + t) u +
          DOZZ.planarDifferenceKernel k β (1 - t) u -
          2 * DOZZ.planarDifferenceKernel k β 1 u) / t ^ 2 := by
    intro t ht u hu
    have h₂ : u - (1 - t) = (u - 1) + t := by ring
    change ‖u‖ ^ (-β) *
        ((‖u - 1 + (t : ℂ)‖ ^ k + ‖u - 1 - (t : ℂ)‖ ^ k -
          2 * ‖u - 1‖ ^ k) / t ^ 2) = _
    simp [Real.rpow_neg (norm_nonneg u) β, DOZZ.planarDifferenceKernel]
    rw [show u - (1 + t) = (u - 1) - t by ring, h₂]
    field_simp [(Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) β).ne', ht]
    ring
  have hresult := realSecondDifferenceLimit_integral_eq k β α A hk hβ hβ₂
    _ (integrable_planarDifferenceKernel k β hk hβ hβ₂ hβtail) hFscale hpoint
  grind

end DOZZ.Proofs
