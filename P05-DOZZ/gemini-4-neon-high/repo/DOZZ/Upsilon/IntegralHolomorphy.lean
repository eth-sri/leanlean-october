/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
public import DOZZ.Upsilon.IntegralBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # DOZZ Upsilon integral holomorphy -/

@[expose] public section

namespace DOZZ.Proofs

noncomputable section

open Set MeasureTheory Filter Topology

private def upsilonLogIntegrandDeriv (γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -2 * ((Q γ / 2 : ℂ) - z) * Complex.exp (-(t : ℂ)) / (t : ℂ) +
    Complex.sinh (((Q γ / 2 : ℂ) - z) * ((t : ℂ) / 2)) *
      Complex.cosh (((Q γ / 2 : ℂ) - z) * ((t : ℂ) / 2)) / (realDenom γ t : ℂ)

private lemma hasDerivAt_upsilonLogIntegrand {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun z : ℂ => upsilonLogIntegrand γ z t) (upsilonLogIntegrandDeriv γ z t) z := by
  have hfun : DifferentiableAt ℂ (fun z : ℂ => upsilonLogIntegrand γ z t) z := by
    unfold upsilonLogIntegrand; fun_prop
  convert hfun.hasDerivAt using 1
  have hS1 : (Real.sinh (t * γ / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (by positivity)).ne'
  have hS2 : (Real.sinh (t / γ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (div_pos ht hγ)).ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  simp (disch := fun_prop) [upsilonLogIntegrand, upsilonLogIntegrandDeriv, realDenom,
    deriv_csinh, Complex.ofReal_exp, Complex.ofReal_neg]
  field_simp [hS1, hS2, htC]; ring

private lemma upsilonLogIntegrandDeriv_norm_le_small {γ t : ℝ} (hγ : 0 < γ) (z : ℂ)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖upsilonLogIntegrandDeriv γ z t‖ ≤
      2 * ‖(Q γ / 2 : ℂ) - z‖ * (1 + (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹) +
        2 * ‖(Q γ / 2 : ℂ) - z‖ ^ 3 * Real.exp ‖(Q γ / 2 : ℂ) - z‖ := by
  set w : ℂ := (Q γ / 2 : ℂ) - z
  have hDen := realDenom_pos hγ ht
  have hDC : (realDenom γ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDen.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hEq : upsilonLogIntegrandDeriv γ z t =
      -2 * w * (((Real.exp (-t) - 1 : ℝ) / t : ℝ) : ℂ) -
      2 * w * (((realDenom γ t - t ^ 2 / 4 : ℝ) / (realDenom γ t * t) : ℝ) : ℂ) +
      (Complex.sinh (w * (t : ℂ)) - w * (t : ℂ)) / (2 * (realDenom γ t : ℂ)) := by
    have h2 : Complex.sinh (w * (t : ℂ)) =
        2 * Complex.sinh (w * ((t : ℂ) / 2)) * Complex.cosh (w * ((t : ℂ) / 2)) := by
      rw [show w * (t : ℂ) = 2 * (w * ((t : ℂ) / 2)) by ring, Complex.sinh_two_mul]
    rw [upsilonLogIntegrandDeriv, show (Q γ / 2 : ℂ) - z = w from rfl, h2]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
    field_simp [hDC, htC]; ring
  have h1 : ‖(((Real.exp (-t) - 1 : ℝ) / t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_one ht, abs_le]
    exact ⟨by linarith [Real.add_one_le_exp (-t)], by linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)]⟩
  have h2 : ‖(((realDenom γ t - t ^ 2 / 4 : ℝ) / (realDenom γ t * t) : ℝ) : ℂ)‖ ≤
      (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact realDenom_sub_div_le hγ ht ht1
  have h3 : ‖(Complex.sinh (w * (t : ℂ)) - w * (t : ℂ)) / (2 * (realDenom γ t : ℂ))‖ ≤
      2 * ‖w‖ ^ 3 * Real.exp ‖w‖ := by
    have hwt : ‖w * (t : ℂ)‖ = ‖w‖ * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hDen, div_le_iff₀ (by positivity)]
    calc ‖Complex.sinh (w * (t : ℂ)) - w * (t : ℂ)‖
        ≤ ‖w * (t : ℂ)‖ ^ 3 * Real.exp ‖w * (t : ℂ)‖ := complex_sinh_sub_norm_le _
      _ = t ^ 2 * (t * (‖w‖ ^ 3 * Real.exp (‖w‖ * t))) := by rw [hwt]; ring
      _ ≤ t ^ 2 * (1 * (‖w‖ ^ 3 * Real.exp ‖w‖)) := mul_le_mul_of_nonneg_left
          (mul_le_mul ht1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [norm_nonneg w]))
            (by positivity)) (by positivity) zero_le_one) (sq_nonneg _)
      _ = (2 * ‖w‖ ^ 3 * Real.exp ‖w‖) * (2 * (t ^ 2 / 4)) := by ring
      _ ≤ (2 * ‖w‖ ^ 3 * Real.exp ‖w‖) * (2 * realDenom γ t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (realDenom_ge_quadratic hγ ht) (by norm_num)) (by positivity)
  rw [hEq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, norm_neg, Complex.norm_ofNat]
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * ‖w‖ by positivity)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ‖w‖ by positivity)
  linarith

private lemma upsilonLogIntegrandDeriv_norm_le_tail {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    ‖upsilonLogIntegrandDeriv γ z t‖ ≤
      2 * ‖(Q γ / 2 : ℂ) - z‖ * Real.exp (-t) +
        (tailConst γ)⁻¹ * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) := by
  set w : ℂ := (Q γ / 2 : ℂ) - z
  set δ : ℝ := Q γ / 2 - |w.re|
  have ht0 : 0 < t := by linarith
  have hdenPos := realDenom_pos hγ ht0
  have hK := tailConst_pos hγ
  have hA : ‖-2 * w * Complex.exp (-(t : ℂ)) / (t : ℂ)‖ ≤ 2 * ‖w‖ * Real.exp (-t) := by
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact div_le_self (by positivity) ht
  have hB : ‖Complex.sinh (w * ((t : ℂ) / 2)) * Complex.cosh (w * ((t : ℂ) / 2)) / (realDenom γ t : ℂ)‖ ≤
      (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos, div_le_iff₀ hdenPos]
    have habs : |(w * ((t : ℂ) / 2)).re| = |w.re| * (t / 2) := by
      simp [Complex.mul_re, abs_mul, abs_of_pos (by positivity : 0 < t / 2)]
    have hprod : ‖Complex.sinh (w * ((t : ℂ) / 2))‖ * ‖Complex.cosh (w * ((t : ℂ) / 2))‖ ≤ Real.exp (|w.re| * t) := by
      calc _ ≤ Real.exp |(w * ((t : ℂ) / 2)).re| * Real.exp |(w * ((t : ℂ) / 2)).re| :=
            mul_le_mul (complex_sinh_norm_le_exp_abs_re _) (complex_cosh_norm_le_exp_abs_re _)
              (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (|w.re| * t) := by rw [← Real.exp_add, habs]; congr 1; ring
    have hEq : Real.exp (|w.re| * t) = (tailConst γ)⁻¹ * Real.exp (-δ * t) * (tailConst γ * Real.exp (Q γ / 2 * t)) := by
      rw [show (tailConst γ)⁻¹ * Real.exp (-δ * t) * (tailConst γ * Real.exp (Q γ / 2 * t)) =
        ((tailConst γ)⁻¹ * tailConst γ) * (Real.exp (-δ * t) * Real.exp (Q γ / 2 * t)) by ring,
        inv_mul_cancel₀ hK.ne', one_mul, ← Real.exp_add]; congr 1; dsimp [δ]; ring
    exact hprod.trans (hEq ▸ mul_le_mul_of_nonneg_left (realDenom_ge_tail_exp hγ ht) (by positivity))
  have hsum := (norm_add_le _ _).trans (add_le_add hA hB)
  simpa [upsilonLogIntegrandDeriv, w, δ, Complex.sub_re, Complex.ofReal_re] using hsum

/-- The logarithm given by the convergent integral is holomorphic on its defining strip. -/
theorem upsilonLog_differentiableOn {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) :
    DifferentiableOn ℂ (fun z => upsilonLog γ z)
      {z | 0 < z.re ∧ z.re < Q γ} := by
  intro z₀ ⟨hz₀, hzQ⟩
  set r : ℝ := min z₀.re (Q γ - z₀.re) / 2
  have hr : 0 < r := by positivity [lt_min hz₀ (sub_pos.2 hzQ)]
  set W : ℝ := ‖(Q γ / 2 : ℂ) - z₀‖ + r
  set C : ℝ := 2 * W * (1 + (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹) + 2 * W ^ 3 * Real.exp W
  set A : ℝ := C * Real.exp 1 + 2 * W
  set B : ℝ := (tailConst γ)⁻¹
  have hB : 0 ≤ B := (inv_pos.2 (tailConst_pos hγ)).le
  set bound : ℝ → ℝ := fun t => A * Real.exp (-t) + B * Real.exp (-r * t)
  have hMeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun t : ℝ => upsilonLogIntegrand γ z t) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun z => (upsilonLogIntegrand_aestronglyMeasurable γ z).restrict
  have hF'meas : AEStronglyMeasurable (fun t : ℝ => upsilonLogIntegrandDeriv γ z₀ t) (volume.restrict (Ioi 0)) := by
    have : Measurable (fun t : ℝ => upsilonLogIntegrandDeriv γ z₀ t) := by
      unfold upsilonLogIntegrandDeriv realDenom; fun_prop
    exact this.aestronglyMeasurable.restrict
  have hBound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.add
      (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 0 (b := 1) one_pos).const_mul A)
      (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 0 (b := r) hr).const_mul B)
  have hparam_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      ‖upsilonLogIntegrandDeriv γ z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hw : ‖(Q γ / 2 : ℂ) - z‖ ≤ W := by
      calc ‖(Q γ / 2 : ℂ) - z‖ = ‖((Q γ / 2 : ℂ) - z₀) - (z - z₀)‖ := by congr 1; ring
        _ ≤ ‖(Q γ / 2 : ℂ) - z₀‖ + ‖z - z₀‖ := norm_sub_le _ _
        _ ≤ W := by linarith
    by_cases ht1 : t ≤ 1
    · have hsmall : ‖upsilonLogIntegrandDeriv γ z t‖ ≤ C := by
        refine (upsilonLogIntegrandDeriv_norm_le_small hγ z ht ht1).trans ?_
        have hK0 : 0 ≤ 1 + (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹ := by positivity
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)) hK0
        have h2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 3) (Real.exp_le_exp.2 hw)
          (Real.exp_pos _).le (by positivity)
        dsimp [C]; linarith
      have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hC0 : 0 ≤ C := by positivity
      have hW0 : 0 ≤ W := by positivity
      have hle : C ≤ A * Real.exp (-t) := by
        dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left hexp hC0, Real.exp_pos (-t)]
      exact hsmall.trans (hle.trans (le_add_of_nonneg_right (mul_nonneg hB (Real.exp_pos _).le)))
    · have ht' : 1 ≤ t := le_of_not_ge ht1
      have hre : |z.re - z₀.re| < r := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - z₀)).trans_lt hdist
      have habs : |Q γ / 2 - z.re| ≤ Q γ / 2 - r := by
        have h1 := (abs_lt.1 hre).1; have h2 := (abs_lt.1 hre).2
        have hm1 : 2 * r ≤ z₀.re := by dsimp [r]; linarith [min_le_left z₀.re (Q γ - z₀.re)]
        have hm2 : 2 * r ≤ Q γ - z₀.re := by dsimp [r]; linarith [min_le_right z₀.re (Q γ - z₀.re)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine (upsilonLogIntegrandDeriv_norm_le_tail hγ z ht').trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hC0 : 0 ≤ C := by positivity
        dsimp [A]; nlinarith [Real.exp_pos (1 : ℝ)]
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hB
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun z : ℂ => upsilonLogIntegrand γ z t) (upsilonLogIntegrandDeriv γ z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    exact hasDerivAt_upsilonLogIntegrand hγ ht z
  obtain ⟨_, hhas⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hMeas (upsilonLogIntegrand_integrableOn hγ hγ2 z₀ hz₀ hzQ) hF'meas hparam_bound hBound_int hdiff
  exact hhas.differentiableAt.differentiableWithinAt

end

end DOZZ.Proofs
