/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.Planar.RealSecondParent
public import DOZZ.Hypergeom.Planar.TaylorIntegral
public import DOZZ.Hypergeom.Planar.DifferenceIntegral
public import DOZZ.Hypergeom.Planar.RieszNormalization
public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The pure Wirtinger integral follows from the real second derivative and the mixed Riesz
convolution. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace DOZZ.Proofs

private lemma planarRealSecondDifferenceLimit_decompose (k β : ℝ) (u : ℂ)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    planarRealSecondDifferenceLimit k β u =
      2 * ((k / 2) * (k / 2 - 1) * (DOZZ.planarWirtingerKernel k β 1 u).re +
        (k / 2) ^ 2 * DOZZ.planarMixedKernel k β 1 u) := by
  set v : ℂ := u - 1; set s : ℝ := ‖v‖
  have hv : v ≠ 0 := sub_ne_zero.mpr hu1
  have hs : 0 < s := norm_pos_iff.mpr hv
  have hrβ : 0 < ‖u‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.mpr hu0) β
  have hsq : s ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hW : (DOZZ.planarWirtingerKernel k β 1 u).re =
      ‖u‖ ^ (-β) * (s ^ (k - 4) * (2 * v.re ^ 2 - s ^ 2)) := by
    unfold DOZZ.planarWirtingerKernel
    rw [show (1 : ℂ) - u = -v by dsimp [v]; ring, neg_sq,
      show ((s ^ k : ℝ) : ℂ) / (v ^ 2 * ((‖u‖ ^ β : ℝ) : ℂ)) =
        (((s ^ k : ℝ) : ℂ) / v ^ 2) / (‖u‖ ^ β : ℝ) by field_simp [pow_ne_zero 2 hv, hrβ.ne'],
      Complex.div_ofReal_re, Real.rpow_neg (norm_nonneg u), Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
      pow_two, Complex.mul_re, Complex.normSq_eq_norm_sq, norm_mul]
    have h4 : s ^ k / (s * s * (s * s)) = s ^ (k - 4) := by
      rw [show s * s * (s * s) = s ^ (4 : ℝ) by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring, ← Real.rpow_sub hs]
    rw [show v.re * v.re - v.im * v.im = 2 * v.re ^ 2 - s ^ 2 by linear_combination hsq]
    rw [show s ^ k * (2 * v.re ^ 2 - s ^ 2) / (s * s * (s * s)) =
      (s ^ k / (s * s * (s * s))) * (2 * v.re ^ 2 - s ^ 2) by ring, h4]; ring
  have hM : DOZZ.planarMixedKernel k β 1 u = ‖u‖ ^ (-β) * s ^ (k - 2) := by
    unfold DOZZ.planarMixedKernel; rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg u)]; ring
  have hp1 : (s ^ 2) ^ (k / 2 - 2) = s ^ (k - 4) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; congr 1; ring
  have hp2 : (s ^ 2) ^ (k / 2 - 1) = s ^ (k - 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; congr 1; ring
  have hpAdd : s ^ (k - 4) * s ^ 2 = s ^ (k - 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]; congr 1; ring
  rw [planarRealSecondDifferenceLimit, hW, hM, hp1, hp2]
  dsimp [v]
  linear_combination (k / 2) * (k / 2 - 1) * 2 * ‖u‖ ^ (-β) * hpAdd

private lemma planarWirtinger_at_one_ne (k β : ℝ) (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2)
    (hβne : β ≠ k + 1) :
    (k / 2) * (k / 2 - 1) * (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) * DOZZ.planarGaussConstant k β := by
  let W := DOZZ.planarWirtingerKernel k β 1
  let M := DOZZ.planarMixedKernel k β 1
  have hWInt : Integrable W volume :=
    (integrable_planarWirtingerKernel_iff k β hk 1 one_ne_zero).2 ⟨hβ, hβ₂⟩
  have hMData := planar_mixed_integral k β hk hβ hβ₂ 1 one_ne_zero
  have hA : ∃ A : ℝ, (A : ℂ) = DOZZ.planarGaussConstant k β ∧
      (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) = (2 + k - β) * (1 + k - β) * A := by
    rcases lt_or_gt_of_ne hβne with hT | hD
    · exact ⟨∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u,
        by simpa [norm_one, Real.one_rpow, integral_complex_ofReal] using
          ((planar_taylor_integral k β hk hβ hβ₂ hT) 1).2,
        planarTaylor_real_second_derivative_relation k β hk hβ hβ₂ hT⟩
    · exact ⟨∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u,
        by simpa [norm_one, Real.one_rpow, integral_complex_ofReal] using
          ((planar_difference_integral k β hk hD hβ₂) 1).2,
        planarDifference_real_second_derivative_relation k β hk (by linarith) hβ₂ hD⟩
  obtain ⟨A, hA, hsec⟩ := hA
  have hdecomp : (∫ u : ℂ, planarRealSecondDifferenceLimit k β u) =
      2 * ((k / 2) * (k / 2 - 1) * (∫ u : ℂ, (W u).re) + (k / 2) ^ 2 * (∫ u : ℂ, M u)) := by
    have hWre : Integrable (fun u : ℂ => (W u).re) volume := hWInt.re
    rw [integral_congr_ae (by
      filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with u hu0 hu1
      exact planarRealSecondDifferenceLimit_decompose k β u hu0 hu1),
      integral_const_mul, integral_add (hWre.const_mul _) (hMData.1.const_mul _),
      integral_const_mul, integral_const_mul]
  have hWself : star (∫ u : ℂ, W u) = ∫ u : ℂ, W u := by
    have hrefl : ∀ u : ℂ, W (star u) = star (W u) := fun u => by
      simp only [W, DOZZ.planarWirtingerKernel, map_div₀, map_mul, map_pow, map_sub, map_one,
        Complex.conj_ofReal, RCLike.star_def]
      rw [show ‖(starRingEnd ℂ) u - 1‖ = ‖u - 1‖ by
        rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj], Complex.norm_conj]
    have hcomp := (LinearIsometryEquiv.measurePreserving Complex.conjLIE).integral_comp
      Complex.conjLIE.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding W
    have hc : (∫ x : ℂ, star (W x)) = star (∫ x : ℂ, W x) := by
      simpa only [RCLike.star_def] using integral_conj (f := W)
    rw [← hc, ← integral_congr_ae (Eventually.of_forall hrefl)]
    exact hcomp
  have hWreal : (∫ u : ℂ, W u) = ((∫ u : ℂ, (W u).re : ℝ) : ℂ) := by
    rw [show (∫ u : ℂ, (W u).re) = (∫ u : ℂ, W u).re from integral_re hWInt]
    exact (Complex.conj_eq_iff_re.mp hWself).symm
  have hMval : (((k / 2) ^ 2 * ∫ u : ℂ, M u : ℝ) : ℂ) =
      (((2 + k - β) / 2 : ℝ) : ℂ) ^ 2 * DOZZ.planarGaussConstant k β := by
    simpa [M, norm_one, Real.one_rpow] using hMData.2
  have hsolve : (k / 2) * (k / 2 - 1) * (∫ u : ℂ, (W u).re) =
      (2 + k - β) * (1 + k - β) / 2 * A - (k / 2) ^ 2 * (∫ u : ℂ, M u) := by
    linarith [hsec, hdecomp]
  rw [hWreal]
  calc ((k : ℂ) / 2) * ((k : ℂ) / 2 - 1) * ((∫ u : ℂ, (W u).re : ℝ) : ℂ)
      = (((k / 2) * (k / 2 - 1) * (∫ u : ℂ, (W u).re) : ℝ) : ℂ) := by push_cast; ring
    _ = (((2 + k - β) * (1 + k - β) / 2 : ℝ) : ℂ) * (A : ℂ) -
          (((k / 2) ^ 2 * (∫ u : ℂ, M u) : ℝ) : ℂ) := by rw [hsolve]; push_cast; ring
    _ = ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) * DOZZ.planarGaussConstant k β := by
        rw [hA, hMval]; push_cast; ring

private lemma planarWirtinger_at_one (k β : ℝ) (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) :
    (k / 2) * (k / 2 - 1) * (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      ((2 + k - β) / 2) * ((2 + k - β) / 2 - 1) * DOZZ.planarGaussConstant k β := by
  by_cases hβne : β ≠ k + 1
  · exact planarWirtinger_at_one_ne k β hk hβ hβ₂ hβne
  · push Not at hβne; subst hβne
    set δ := min (1 / 2) ((1 - k) / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    set βlo := k + 1 - δ; set βhi := k + 1 + δ
    have hlo : k < βlo := by dsimp [βlo, δ]; linarith [min_le_left (1 / 2) ((1 - k) / 2)]
    have hhi : βhi < 2 := by dsimp [βhi, δ]; linarith [min_le_right (1 / 2) ((1 - k) / 2)]
    let B : ℂ → ℝ := fun u => ‖u‖ ^ (-βlo) * ‖u - 1‖ ^ (k - 2) + ‖u‖ ^ (-βhi) * ‖u - 1‖ ^ (k - 2)
    have hBInt : Integrable B volume :=
      (positive_riesz_convolution_integrable k βlo hk hlo (by linarith) 1 one_ne_zero).add
        (positive_riesz_convolution_integrable k βhi hk (by linarith) hhi 1 one_ne_zero)
    have hparam : ∀ᶠ b in 𝓝 (k + 1), βlo < b ∧ b < βhi :=
      Ioo_mem_nhds (by dsimp [βlo]; linarith) (by dsimp [βhi]; linarith)
    have hDCT : Tendsto (fun b : ℝ => ∫ u : ℂ, DOZZ.planarWirtingerKernel k b 1 u)
        (𝓝 (k + 1)) (𝓝 (∫ u : ℂ, DOZZ.planarWirtingerKernel k (k + 1) 1 u)) := by
      refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hBInt ?_
      · exact hparam.mono fun b hb =>
          ((integrable_planarWirtingerKernel_iff k b hk 1 one_ne_zero).2
            ⟨by linarith [hb.1], by linarith [hb.2]⟩).aestronglyMeasurable
      · filter_upwards [hparam] with b hb
        filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with u hu0 hu1
        rw [norm_planarWirtingerKernel_eq k b 1 u hu0 hu1, div_eq_mul_inv,
          ← Real.rpow_neg (norm_nonneg u), mul_comm]
        have hs0 : 0 ≤ ‖u - 1‖ ^ (k - 2) := Real.rpow_nonneg (norm_nonneg _) _
        by_cases h1 : ‖u‖ ≤ 1
        · exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hu0) h1 (by linarith [hb.2])) hs0).trans
            (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _) hs0))
        · exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) (by linarith [hb.1])) hs0).trans
            (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _) hs0))
      · filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume 1] with u hu0 hu1
        have hden0 : (1 - u) ^ 2 * ((‖u‖ ^ (k + 1) : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hu1.symm))
            (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu0) _).ne')
        exact tendsto_const_nhds.div (tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hu0)).tendsto)) hden0
    let R : ℝ → ℝ := fun b =>
      ((2 + k - b) / 2) * ((2 + k - b) / 2 - 1) *
        (((k / 2) ^ 2 / ((2 + k - b) / 2) ^ 2) * Real.pi *
          (Real.Gamma (1 - b / 2) * Real.Gamma (k / 2) * Real.Gamma ((b - k) / 2) /
            (Real.Gamma (b / 2) * Real.Gamma (1 - k / 2) * Real.Gamma (1 + (k - b) / 2))))
    have hReq : ∀ b, k < b → b < 2 →
        ((2 + k - b) / 2) * ((2 + k - b) / 2 - 1) * DOZZ.planarGaussConstant k b = (R b : ℂ) :=
      fun b hb1 hb2 => by
        rw [← positive_riesz_coefficient_eq_planarGaussConstant k b hk hb1 hb2]
        dsimp [R]; push_cast; ring
    have hGc : ∀ {f : ℝ → ℝ}, ContinuousAt f (k + 1) → 0 < f (k + 1) →
        ContinuousAt (fun b => Real.Gamma (f b)) (k + 1) := fun hf hp =>
      (Real.differentiableAt_Gamma fun m h => by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp hf
    have hRcont : ContinuousAt R (k + 1) := by
      have hD0 : Real.Gamma ((k + 1) / 2) * Real.Gamma (1 - k / 2) * Real.Gamma (1 + (k - (k + 1)) / 2) ≠ 0 :=
        (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
          (Real.Gamma_pos_of_pos (by linarith))).ne'
      have hqA0 : ((2 + k - (k + 1)) / 2 : ℝ) ^ 2 ≠ 0 := by ring_nf; norm_num
      have hN := (hGc (f := fun b => 1 - b / 2) (by fun_prop) (by linarith)).mul
        (continuousAt_const (y := Real.Gamma (k / 2)))
        |>.mul (hGc (f := fun b => (b - k) / 2) (by fun_prop) (by linarith))
      have hD := (hGc (f := fun b => b / 2) (by fun_prop) (by linarith)).mul
        (continuousAt_const (y := Real.Gamma (1 - k / 2)))
        |>.mul (hGc (f := fun b => 1 + (k - b) / 2) (by fun_prop) (by linarith))
      have hqA : ContinuousAt (fun b : ℝ => ((2 + k - b) / 2) ^ 2) (k + 1) := by fun_prop
      exact ((ContinuousAt.mul (by fun_prop) (by fun_prop)).mul
        (((continuousAt_const.div hqA hqA0).mul continuousAt_const).mul (hN.div hD hD0)))
    have heq : (fun b : ℝ => ((k : ℂ) / 2) * ((k : ℂ) / 2 - 1) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k b 1 u)) =ᶠ[𝓝[≠] (k + 1)] fun b => (R b : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : k < k + 1) hβ₂),
        self_mem_nhdsWithin] with b hb hne
      rw [planarWirtinger_at_one_ne k b hk hb.1 hb.2 hne, hReq b hb.1 hb.2]
    rw [hReq (k + 1) (by linarith) hβ₂]
    exact tendsto_nhds_unique
      (((tendsto_const_nhds.mul hDCT).mono_left nhdsWithin_le_nhds).congr' heq)
      ((Complex.continuous_ofReal.continuousAt.comp hRcont).tendsto.mono_left nhdsWithin_le_nhds)

theorem planar_wirtinger_integral (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) :
    ∀ z : ℂ, z ≠ 0 → Integrable (DOZZ.planarWirtingerKernel k β z) volume ∧
      (k / 2 : ℝ) * (k / 2 - 1 : ℝ) *
        (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =
        ((2 + k - β) / 2 : ℝ) * ((2 + k - β) / 2 - 1 : ℝ) *
          (‖z‖ ^ (2 + k - β) : ℝ) / z ^ 2 *
            DOZZ.planarGaussConstant k β := by
  intro z hz
  refine ⟨(integrable_planarWirtingerKernel_iff k β hk z hz).2 ⟨hβ, hβ₂⟩, ?_⟩
  set r : ℝ := ‖z‖
  set ξ : ℂ := z / (r : ℂ)
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξ
  have hξr : ξ * (r : ℂ) = z := div_mul_cancel₀ z hrC
  have hpt : ∀ v : ℂ, DOZZ.planarWirtingerKernel k β z (ξ * (r • v)) =
      (ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) * DOZZ.planarWirtingerKernel k β 1 v := fun v => by
    by_cases hv0 : v = 0
    · subst hv0; simp [DOZZ.planarWirtingerKernel, Real.zero_rpow (lt_trans hk hβ).ne']
    by_cases hv1 : v = 1
    · subst hv1; simp [DOZZ.planarWirtingerKernel, hξr, Real.zero_rpow hk.ne']
    have hnormV : ‖ξ * (r • v)‖ = r * ‖v‖ := by
      rw [norm_mul, hξ, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hnormD : ‖ξ * (r • v) - z‖ = r * ‖v - 1‖ := by
      rw [← hξr, show ξ * (r • v) - ξ * (r : ℂ) = ξ * (r : ℂ) * (v - 1) by
        change ξ * ((r : ℂ) * v) - ξ * (r : ℂ) = _; ring,
        norm_mul, norm_mul, hξ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hden : (z - ξ * (r • v)) ^ 2 = ξ ^ 2 * (r : ℂ) ^ 2 * (1 - v) ^ 2 := by
      rw [← hξr]; change (ξ * (r : ℂ) - ξ * ((r : ℂ) * v)) ^ 2 = _; ring
    have hrpow : r ^ k = r ^ (k - β - 2) * (r ^ β * r ^ 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    rw [DOZZ.planarWirtingerKernel, DOZZ.planarWirtingerKernel, hnormD, hnormV, hden,
      Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg _)]
    field_simp [pow_ne_zero 2 hξ0, pow_ne_zero 2 hr.ne', (Real.rpow_pos_of_pos hr β).ne',
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv0) β).ne',
      pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hv1))]
    rw [hrpow]; push_cast; ring
  let c : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
  have hrot : (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z (ξ * u)) =
      ∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u := by
    simpa only [rotation_apply] using
      (LinearIsometryEquiv.measurePreserving (rotation c)).integral_comp
        (rotation c).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
        (DOZZ.planarWirtingerKernel k β z)
  have hsc : (ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) * (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      (((r ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) := by
    have h := Measure.integral_comp_smul_of_nonneg volume
      (fun u => DOZZ.planarWirtingerKernel k β z (ξ * u)) r (hR := hr.le)
    rw [show (fun x : ℂ => DOZZ.planarWirtingerKernel k β z (ξ * (r • x))) =
        fun x => (ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ) * DOZZ.planarWirtingerKernel k β 1 x from
      funext hpt, integral_const_mul, hrot] at h
    simpa only [Complex.finrank_real_complex, Complex.real_smul] using h
  have hscale : (∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) =
      (r ^ (2 + k - β) : ℝ) / z ^ 2 * (∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) := by
    have h := congrArg (((r ^ 2 : ℝ) : ℂ) * ·) hsc.symm
    have h1 : r ^ 2 * r ^ (k - β - 2) = r ^ (k - β) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; ring
    have h2 : r ^ (2 + k - β) = r ^ 2 * r ^ (k - β) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; ring
    have hleft : ((r ^ 2 : ℝ) : ℂ) * ((((r ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u) = ∫ u : ℂ, DOZZ.planarWirtingerKernel k β z u := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),
        Complex.ofReal_one, one_mul]
    rw [hleft] at h
    rw [h, ← mul_assoc, h2, ← hξr]
    have : ((r ^ 2 : ℝ) : ℂ) * ((ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ)) =
        ((r ^ 2 * r ^ (k - β) : ℝ) : ℂ) / (ξ * (r : ℂ)) ^ 2 := by
      rw [show ((r ^ 2 : ℝ) : ℂ) * ((ξ ^ 2)⁻¹ * (r ^ (k - β - 2) : ℝ)) =
        (ξ ^ 2)⁻¹ * ((r ^ 2 * r ^ (k - β - 2) : ℝ) : ℂ) by push_cast; ring, h1]
      push_cast; field_simp [pow_ne_zero 2 hξ0, hrC]
    rw [this]
  rw [hscale, show ((k / 2 : ℝ) : ℂ) * ((k / 2 - 1 : ℝ) : ℂ) *
      ((r ^ (2 + k - β) : ℝ) / z ^ 2 * ∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) =
      (r ^ (2 + k - β) : ℝ) / z ^ 2 *
        (((k : ℂ) / 2) * ((k : ℂ) / 2 - 1) * ∫ u : ℂ, DOZZ.planarWirtingerKernel k β 1 u) by
    push_cast; ring, planarWirtinger_at_one k β hk hβ hβ₂]
  push_cast; ring

end DOZZ.Proofs
