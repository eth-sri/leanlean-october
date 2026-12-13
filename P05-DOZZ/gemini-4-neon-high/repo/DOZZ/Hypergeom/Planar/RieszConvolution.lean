/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import DOZZ.Hypergeom.Planar.Beta
public import DOZZ.Hypergeom.Planar.TwoPointRpow

/-! Gaussian and Laplace foundations for the positive planar Riesz convolution. -/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace DOZZ.Proofs

private lemma lintegral_beta_tail (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫⁻ v : ℝ in Ioi 0, ENNReal.ofReal (v ^ (x - 1) * (1 + v) ^ (-(x + y)))) =
      ENNReal.ofReal (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) := by
  let f : ℝ → ℝ := fun v => v / (1 + v)
  have hImg : f '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨v, hv, rfl⟩
      have hd : 0 < 1 + v := by linarith [mem_Ioi.mp hv]
      exact ⟨div_pos hv hd, (div_lt_one hd).mpr (by linarith)⟩
    · rintro ⟨ht, ht1⟩
      exact ⟨t / (1 - t), div_pos ht (sub_pos.mpr ht1), by dsimp [f]; field_simp; ring⟩
  have hInj : InjOn f (Ioi (0 : ℝ)) := fun v hv w hw h => by
    have hv' : 1 + v ≠ 0 := by linarith [mem_Ioi.mp hv]
    have hw' : 1 + w ≠ 0 := by linarith [mem_Ioi.mp hw]
    nlinarith [(div_eq_div_iff hv' hw').mp h]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt f ((1 + v) ^ 2)⁻¹ (Ioi (0 : ℝ)) v := fun v hv => by
    have hd : (1 + v) ≠ 0 := by linarith [mem_Ioi.mp hv]
    have h := (hasDerivAt_id v).div ((hasDerivAt_id v).const_add 1) hd
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq]; field_simp; ring
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hInj
    (fun t : ℝ => t ^ (x - 1) * (1 - t) ^ (y - 1))
  rw [hImg, setIntegral_congr_set Ioo_ae_eq_Ioc] at hch
  have hval : (∫ v : ℝ in Ioi 0, v ^ (x - 1) * (1 + v) ^ (-(x + y))) =
      Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
    have hbeta : (∫ θ : ℝ in Ioc 0 1, θ ^ (x - 1) * (1 - θ) ^ (y - 1)) =
        Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
      have hC := Complex.betaIntegral_eq_Gamma_mul_div (x : ℂ) (y : ℂ) (by simpa using hx) (by simpa using hy)
      rw [betaIntegral_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal] at hC
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_div] using hC)
    rw [← hbeta, hch]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := hv
    have hd : 0 < 1 + v := by linarith
    have h1f : 1 - f v = 1 / (1 + v) := by dsimp [f]; field_simp; ring
    change v ^ (x - 1) * (1 + v) ^ (-(x + y)) =
      |((1 + v) ^ 2)⁻¹| * (f v ^ (x - 1) * (1 - f v) ^ (y - 1))
    rw [h1f, abs_of_pos (by positivity), ← Real.rpow_natCast (1 + v) 2,
      Real.div_rpow hv0.le hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow, Real.rpow_neg hd.le]
    have hp : (1 + v) ^ (2 : ℝ) * (1 + v) ^ (x - 1) * (1 + v) ^ (y - 1) = (1 + v) ^ (x + y) := by
      rw [← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; ring
    field_simp [(Real.rpow_pos_of_pos hd _).ne']
    rw [← hp]; ring_nf
  have hInt : IntegrableOn (fun v : ℝ => v ^ (x - 1) * (1 + v) ^ (-(x + y))) (Ioi 0) := by
    by_contra hnot
    have hpos : 0 < Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) :=
      div_pos (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy))
        (Real.Gamma_pos_of_pos (add_pos hx hy))
    linarith [integral_undef hnot, hval]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun v : ℝ => v ^ (x - 1) * (1 + v) ^ (-(x + y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (Real.rpow_nonneg hv.out.le _) (Real.rpow_nonneg (by linarith [hv.out]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn, hval]

private lemma lintegral_laplace_power (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(x * t)))) =
      ENNReal.ofReal (Real.Gamma a * x ^ (-a)) := by
  have hInt : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(x * t))) (Ioi 0) := by
    convert integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := x)
      (by linarith) one_pos hx using 1
    ext t; simp only [Real.rpow_one, neg_mul]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t : ℝ => t ^ (a - 1) * Real.exp (-(x * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.out.le _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx,
    one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le, mul_comm]

private lemma lintegral_planar_gaussian_product (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (z : ℂ) :
    (∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / (s + t)) * Real.exp (-(s * t / (s + t)) * ‖z‖ ^ 2)) := by
  set q := s + t
  set c := t / q
  have hq : 0 < q := add_pos hs ht
  have hc : 0 < c := div_pos ht hq
  have hfun (u : ℂ) : Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2) =
      Real.exp (-(s * t / q) * ‖z‖ ^ 2) * Real.exp (-q * ‖u - c • z‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have h1 := norm_sub_sq_real u z
    have h2 := norm_sub_sq_real u (c • z)
    rw [h1, h2, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp [q, c]; field_simp; ring
  have hgauss : ∫ u : ℂ, Real.exp (-q * ‖u‖ ^ 2) = Real.pi / q := by
    simpa [Complex.finrank_real_complex] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hq)
  have hInt : Integrable (fun u : ℂ => Real.exp (-q * ‖u‖ ^ 2)) volume := by
    by_contra h
    linarith [integral_undef h, hgauss, div_pos Real.pi_pos hq]
  have hshift : (∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-q * ‖u - c • z‖ ^ 2))) =
      ENNReal.ofReal (Real.pi / q) := by
    have hmp := (MeasureTheory.measurePreserving_add_right volume (c • z)).lintegral_comp_emb
      (Homeomorph.addRight (c • z)).measurableEmbedding
      (fun u : ℂ => ENNReal.ofReal (Real.exp (-q * ‖u - c • z‖ ^ 2)))
    simp only [add_sub_cancel_right] at hmp
    rw [← hmp, ← ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ fun _ => (Real.exp_pos _).le), hgauss]
  calc (∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2)))
      = ∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-(s * t / q) * ‖z‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-q * ‖u - c • z‖ ^ 2)) :=
        lintegral_congr fun u => by rw [hfun u, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = ENNReal.ofReal (Real.exp (-(s * t / q) * ‖z‖ ^ 2)) *
          ∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-q * ‖u - c • z‖ ^ 2)) :=
        lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal ((Real.pi / q) * Real.exp (-(s * t / q) * ‖z‖ ^ 2)) := by
        rw [hshift, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

private lemma laplace_parameter_lintegral (a b R : ℝ) (ha' : a < 1) (hb' : b < 1)
    (hab : 1 < a + b) (hR : 0 < R) :
    (∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
      ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
        Real.exp (-((t * s / (t + s)) * R ^ (2 : ℝ))))) =
      ENNReal.ofReal (Real.Gamma (a + b - 1) * R ^ (-2 * (a + b - 1)) *
        (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
  let F : ℝ → ℝ → ENNReal := fun t s => ENNReal.ofReal
    (t ^ (a - 1) * s ^ (b - 1) / (t + s) * Real.exp (-((t * s / (t + s)) * R ^ (2 : ℝ))))
  set p := a + b - 1
  have hp : 0 < p := by dsimp [p]; linarith
  have hscale : 0 < Real.Gamma p * R ^ (-2 * p) :=
    mul_pos (Real.Gamma_pos_of_pos hp) (Real.rpow_pos_of_pos hR _)
  have hsc : ∀ t > (0 : ℝ), (∫⁻ s : ℝ in Ioi 0, F t s) =
      ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal t * F t (t * y) := fun t ht => by
    have hImg : (fun y : ℝ => t * y) '' Ioi (0 : ℝ) = Ioi 0 := by
      ext s; constructor
      · rintro ⟨y, hy, rfl⟩; exact mul_pos ht hy
      · intro hs; exact ⟨s / t, div_pos hs ht, by field_simp⟩
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => t * y) t (Ioi (0 : ℝ)) y :=
      fun y _ => (show HasDerivAt (fun y : ℝ => t * y) t y by
        simpa [mul_comm] using (hasDerivAt_id y).const_mul t).hasDerivWithinAt
    have hch := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      measurableSet_Ioi hd (fun _ _ _ _ hxy => mul_le_mul_of_nonneg_left hxy ht.le) (F t)
    rwa [hImg] at hch
  calc (∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, F t s)
      = ∫⁻ t : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal t * F t (t * y) :=
        lintegral_congr_ae <| by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hsc t ht
    _ = ∫⁻ y : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t * F t (t * y) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal (y ^ (b - 1) / (1 + y)) *
          ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
            (t ^ (p - 1) * Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht; have hy0 : 0 < y := hy; have hd : 0 < 1 + y := by linarith
        dsimp [F]
        rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hden : t + t * y = t * (1 + y) := by ring
        have hsum : t ^ (a - 1) * t ^ (b - 1) = t ^ (p - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; dsimp [p]; ring
        have hexp : -((t * (t * y) / (t + t * y)) * R ^ (2 : ℝ)) =
            -((R ^ (2 : ℝ) * y / (1 + y)) * t) := by rw [hden]; field_simp [ht0.ne', hd.ne']
        rw [Real.mul_rpow ht0.le hy0.le, hexp]
        calc t * (t ^ (a - 1) * (t ^ (b - 1) * y ^ (b - 1)) / (t + t * y) *
              Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t)))
            = (t * (t ^ (a - 1) * t ^ (b - 1)) / (t * (1 + y))) * y ^ (b - 1) *
                Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t)) := by rw [hden]; ring
          _ = y ^ (b - 1) / (1 + y) *
                (t ^ (p - 1) * Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t))) := by
              rw [hsum]; field_simp [ht0.ne', hd.ne']
    _ = ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p)) *
          ENNReal.ofReal (y ^ ((1 - a) - 1) * (1 + y) ^ (-((1 - a) + (1 - b)))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := hy; have hd : 0 < 1 + y := by linarith
        rw [lintegral_laplace_power p _ hp (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hscale.le]
        congr 1
        have hfac : (R ^ (2 : ℝ) * y / (1 + y)) ^ (-p) = R ^ (-2 * p) * y ^ (-p) * (1 + y) ^ p := by
          rw [Real.div_rpow (by positivity) hd.le, Real.mul_rpow (Real.rpow_nonneg hR.le _) hy0.le,
            ← Real.rpow_mul hR.le, show (2 : ℝ) * -p = -2 * p by ring, Real.rpow_neg hd.le]
          field_simp
        have hys : y ^ (b - 1) * y ^ (-p) = y ^ ((1 - a) - 1) := by
          rw [← Real.rpow_add hy0]; congr 1; dsimp [p]; ring
        have hds : (1 + y) ^ p / (1 + y) = (1 + y) ^ (-((1 - a) + (1 - b))) := by
          rw [← Real.rpow_sub_one hd.ne']; congr 1; dsimp [p]; ring
        rw [hfac, ← hys, ← hds]; field_simp [hd.ne']
    _ = ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p) *
          (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_beta_tail (1 - a) (1 - b) (by linarith)
          (by linarith), show (1 - a) + (1 - b) = 2 - a - b by ring, ← ENNReal.ofReal_mul hscale.le]

/-- The positive planar Riesz kernel is integrable exactly in the range needed below. -/
theorem positive_riesz_convolution_integrable (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (z : ℂ) (hz : z ≠ 0) :
    Integrable (fun u : ℂ => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) volume := by
  rw [integrableOn_two_point_rpow_iff (-β) (k - 2) z hz]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Positive Riesz convolution on the plane, evaluated by Laplace, Gaussian, and beta integrals.
The variables are the source exponents: `|u|^(-β) |u-z|^(k-2)`. -/
theorem positive_riesz_convolution_integral (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (z : ℂ) (hz : z ≠ 0) :
    (∫ u : ℂ, ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) =
      Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
        Real.Gamma ((β - k) / 2) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β) := by
  set a := β / 2; set b := 1 - k / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b < 1 := by dsimp [b]; linarith
  have hab : 1 < a + b := by dsimp [a, b]; linarith
  have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hCpos : 0 < Real.Gamma a * Real.Gamma b := mul_pos hGa hGb
  let A : ℂ → ℝ → ENNReal := fun u t => ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(‖u‖ ^ 2 * t)))
  let B : ℂ → ℝ → ENNReal := fun u s => ENNReal.ofReal (s ^ (b - 1) * Real.exp (-(‖u - z‖ ^ 2 * s)))
  let F : ℂ → ℝ → ℝ → ENNReal := fun u t s => A u t * B u s
  let C : ENNReal := ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (Real.Gamma b)
  let T : ℝ := Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
    (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))
  have hlap : ∀ c r : ℝ, 0 < c → 0 < r →
      (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (c - 1) * Real.exp (-(r ^ 2 * t)))) =
        ENNReal.ofReal (Real.Gamma c) * ENNReal.ofReal (r ^ (-2 * c)) := fun c r hc hr => by
    rw [lintegral_laplace_power c (r ^ 2) hc (by positivity), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * -c = -2 * c by push_cast; ring,
      ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hc).le]
  have hscaled : C * (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal T := by
    calc C * (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b)))
        = ∫⁻ u : ℂ, C * ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b)) :=
          (lintegral_const_mul C (by fun_prop)).symm
      _ = ∫⁻ u : ℂ, ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, F u t s := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume z] with u hu0 huz
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg u) _)]
          calc C * (ENNReal.ofReal (‖u‖ ^ (-2 * a)) * ENNReal.ofReal (‖u - z‖ ^ (-2 * b)))
              = (ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (‖u‖ ^ (-2 * a))) *
                  (ENNReal.ofReal (Real.Gamma b) * ENNReal.ofReal (‖u - z‖ ^ (-2 * b))) := by
                dsimp [C]; ring
            _ = (∫⁻ t : ℝ in Ioi 0, A u t) * (∫⁻ s : ℝ in Ioi 0, B u s) := by
                rw [hlap a ‖u‖ ha (norm_pos_iff.mpr hu0),
                  hlap b ‖u - z‖ hb (norm_pos_iff.mpr (sub_ne_zero.mpr huz))]
            _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, F u t s :=
                (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).symm
      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ u : ℂ, ∫⁻ s : ℝ in Ioi 0, F u t s :=
          lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, ∫⁻ u : ℂ, F u t s :=
          lintegral_congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
            exact lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
            ENNReal.ofReal Real.pi * ENNReal.ofReal
              (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                Real.exp (-((t * s / (t + s)) * ‖z‖ ^ (2 : ℝ)))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have ht0 : 0 < t := ht; have hs0 : 0 < s := hs
          have hFu : (∫⁻ u : ℂ, F u t s) = ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1)) *
              ∫⁻ u : ℂ, ENNReal.ofReal (Real.exp (-t * ‖u‖ ^ 2) * Real.exp (-s * ‖u - z‖ ^ 2)) := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine lintegral_congr fun u => ?_
            dsimp [F, A, B]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [show -(‖u‖ ^ 2 * t) = -t * ‖u‖ ^ 2 by ring,
              show -(‖u - z‖ ^ 2 * s) = -s * ‖u - z‖ ^ 2 by ring]; ring
          rw [hFu, lintegral_planar_gaussian_product t s ht0 hs0 z,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Real.pi_pos.le]
          congr 1
          rw [← Real.rpow_natCast ‖z‖ 2, show ((2 : ℕ) : ℝ) = 2 by norm_num,
            show -(t * s / (t + s)) * ‖z‖ ^ (2 : ℝ) = -((t * s / (t + s)) * ‖z‖ ^ (2 : ℝ)) by ring]
          ring
      _ = ENNReal.ofReal Real.pi * ENNReal.ofReal T := by
          have hpull : (∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
              ENNReal.ofReal Real.pi * ENNReal.ofReal
                (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                  Real.exp (-((t * s / (t + s)) * ‖z‖ ^ (2 : ℝ))))) =
              ENNReal.ofReal Real.pi * ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
                ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                  Real.exp (-((t * s / (t + s)) * ‖z‖ ^ (2 : ℝ)))) := by
            rw [lintegral_congr fun t => lintegral_const_mul _ (by fun_prop),
              lintegral_const_mul _ (by fun_prop)]
          rw [hpull, laplace_parameter_lintegral a b ‖z‖ ha' hb' hab hR]
  have hInt := positive_riesz_convolution_integrable k β hk hβ hβ₂ z hz
  have hnn : 0 ≤ᵐ[volume] fun u : ℂ => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2) :=
    ae_of_all _ fun u => mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hC0 : C ≠ 0 := mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hGa) (ENNReal.ofReal_ne_zero_iff.mpr hGb)
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hquot : (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2))) =
      ENNReal.ofReal (Real.pi * T / (Real.Gamma a * Real.Gamma b)) := by
    have hEq : (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2))) =
        ∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b)) :=
      lintegral_congr fun u => by
        rw [show -2 * a = -β by dsimp [a]; ring, show -2 * b = k - 2 by dsimp [b]; ring]
    rw [hEq]
    apply (ENNReal.mul_left_inj hC0 hCtop).mp
    rw [mul_comm, hscaled, show C = ENNReal.ofReal (Real.Gamma a * Real.Gamma b) from
      (ENNReal.ofReal_mul hGa.le).symm, ENNReal.ofReal_div_of_pos hCpos,
      ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hCpos) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul Real.pi_pos.le]
  have hform : Real.pi * T / (Real.Gamma a * Real.Gamma b) =
      Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
        Real.Gamma ((β - k) / 2) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β) := by
    dsimp [T, a, b]
    rw [show -2 * (β / 2 + (1 - k / 2) - 1) = k - β by ring,
      show β / 2 + (1 - k / 2) - 1 = (β - k) / 2 by ring,
      show 1 - (1 - k / 2) = k / 2 by ring,
      show 2 - β / 2 - (1 - k / 2) = 1 + (k - β) / 2 by ring]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < β / 2)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - k / 2)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + (k - β) / 2)).ne']
  have hrhs : 0 ≤ Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
      Real.Gamma ((β - k) / 2) /
        (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
          Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - β / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < k / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (β - k) / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < β / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - k / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + (k - β) / 2)
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hrhs).mp <| by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hnn, hquot, hform]

end DOZZ.Proofs
