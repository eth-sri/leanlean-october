/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public noncomputable section

section

/-!
# DOZZ Upsilon integral convergence

This module contains the integrand bounds behind the convergence and strip-regularity results
for `upsilonLog`.
-/

namespace DOZZ.Proofs

noncomputable section

open Set MeasureTheory Filter Topology

def complexDenom (γ : ℝ) (t : ℂ) : ℂ :=
  Complex.sinh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ))

def realDenom (γ : ℝ) (t : ℝ) : ℝ :=
  Real.sinh (t * γ / 4) * Real.sinh (t / γ)

private def complexNumerator (γ : ℝ) (z : ℂ) (t : ℂ) : ℂ :=
  ((Q γ : ℂ) / 2 - z) ^ 2 * Complex.exp (-t) * complexDenom γ t -
    Complex.sinh (((Q γ : ℂ) / 2 - z) * (t / 2)) ^ 2

private def complexNumeratorDerivative (γ : ℝ) (z : ℂ) (t : ℂ) : ℂ :=
  let w := (Q γ : ℂ) / 2 - z
  w ^ 2 * Complex.exp (-t) *
      ((γ : ℂ) / 4 * Complex.cosh (t * (γ : ℂ) / 4) * Complex.sinh (t / (γ : ℂ)) +
        (γ : ℂ)⁻¹ * Complex.sinh (t * (γ : ℂ) / 4) * Complex.cosh (t / (γ : ℂ)) -
        complexDenom γ t) -
    w * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))

private def canceledNumerator (γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  complexNumerator γ z (t : ℂ)

private lemma canceledNumerator_eq_source (γ : ℝ) (z : ℂ) (t : ℝ) :
    canceledNumerator γ z t =
      (Q γ / 2 - z) ^ 2 * Real.exp (-t) *
          (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) -
        Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 := by
  simp only [canceledNumerator, complexNumerator, complexDenom,
    Complex.ofReal_sinh, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]

private lemma complexNumerator_contDiff (γ : ℝ) (z : ℂ) :
    ContDiff ℂ 3 (complexNumerator γ z) := by
  change ContDiff ℂ 3 (fun t =>
    (Q γ / 2 - z) ^ 2 * Complex.exp (-t) *
        (Complex.sinh (t * γ / 4) * Complex.sinh (t / γ)) -
      Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2)
  fun_prop

private lemma complexNumerator_deriv_zero (γ : ℝ) (z : ℂ) :
    deriv (complexNumerator γ z) 0 = 0 := by
  change deriv (fun t =>
    (Q γ / 2 - z) ^ 2 * Complex.exp (-t) *
        (Complex.sinh (t * γ / 4) * Complex.sinh (t / γ)) -
      Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2) 0 = 0
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, deriv_div_const, deriv_const', zero_div, sub_self, mul_zero,
    neg_zero, Complex.exp_zero, mul_one, deriv_cexp, deriv_neg'', mul_neg, zero_add, zero_mul,
    Complex.sinh_zero, deriv_csinh, Complex.cosh_zero, deriv_id'', one_mul, add_zero, one_div]

private lemma complexNumerator_deriv_eq (γ : ℝ) (z : ℂ) :
    deriv (complexNumerator γ z) = complexNumeratorDerivative γ z := by
  funext t
  change deriv (fun t =>
    (Q γ / 2 - z) ^ 2 * Complex.exp (-t) *
        (Complex.sinh (t * γ / 4) * Complex.sinh (t / γ)) -
      Complex.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2) t =
    _
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, deriv_div_const, deriv_const', zero_div, sub_self, mul_zero,
    zero_mul, deriv_cexp, deriv_neg'', mul_neg, mul_one, zero_add, neg_mul, deriv_csinh,
    deriv_id'', one_mul, add_zero, one_div, complexNumeratorDerivative, complexDenom]
  ring_nf

private lemma complexNumerator_iteratedDeriv_two_zero (γ : ℝ) (z : ℂ)
    (hγ : 0 < γ) :
    iteratedDeriv 2 (complexNumerator γ z) 0 = 0 := by
  rw [iteratedDeriv_succ]
  conv_lhs => arg 1; equals deriv (complexNumerator γ z) => simp
  rw [complexNumerator_deriv_eq]
  change deriv (fun t =>
    (Q γ / 2 - z) ^ 2 * Complex.exp (-t) *
        (γ / 4 * Complex.cosh (t * γ / 4) * Complex.sinh (t / γ) +
          (γ : ℂ)⁻¹ * Complex.sinh (t * γ / 4) * Complex.cosh (t / γ) -
          (Complex.sinh (t * γ / 4) * Complex.sinh (t / γ))) -
      (Q γ / 2 - z) *
        Complex.sinh ((Q γ / 2 - z) * (t / 2)) *
        Complex.cosh ((Q γ / 2 - z) * (t / 2))) 0 = 0
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, deriv_div_const, deriv_const', zero_div, sub_self, mul_zero,
    neg_zero, Complex.exp_zero, mul_one, deriv_cexp, deriv_neg'', mul_neg, zero_add, zero_mul,
    Complex.cosh_zero, Complex.sinh_zero, add_zero, deriv_fun_add, deriv_ccosh, deriv_id'',
    one_mul, deriv_csinh, one_div, sub_zero]
  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hγ)
  field_simp; ring

private lemma canceledNumerator_contDiff (γ : ℝ) (z : ℂ) :
    ContDiff ℝ 3 (canceledNumerator γ z) := by
  exact ((complexNumerator_contDiff γ z).restrict_scalars ℝ).comp
    Complex.ofRealCLM.contDiff

private lemma canceledNumerator_contDiffOn (γ : ℝ) (z : ℂ) :
    ContDiffOn ℝ 3 (canceledNumerator γ z) (Icc 0 1) := (canceledNumerator_contDiff γ z).contDiffOn.mono (Set.subset_univ _)

private lemma canceledNumerator_zero (γ : ℝ) (z : ℂ) :
    canceledNumerator γ z 0 = 0 := by
  simp only [canceledNumerator, complexNumerator, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero, mul_one, complexDenom, zero_mul, zero_div, Complex.sinh_zero, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self]

private lemma canceledNumerator_deriv_zero (γ : ℝ) (z : ℂ) :
    deriv (canceledNumerator γ z) 0 = 0 := by
  have hF : HasDerivAt (complexNumerator γ z) 0 0 := by
    have hd :=
      ((complexNumerator_contDiff γ z).differentiable (by norm_num) 0).hasDerivAt
    rwa [complexNumerator_deriv_zero] at hd
  exact hF.comp_ofReal.deriv

private lemma deriv_real_restrict (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    deriv (fun t : ℝ => F (t : ℂ)) = fun t : ℝ => deriv F (t : ℂ) := by
  funext t
  exact (hF t).hasDerivAt.comp_ofReal.deriv

private lemma canceledNumerator_iteratedDerivWithin_one_zero (γ : ℝ) (z : ℂ) :
    iteratedDerivWithin 1 (canceledNumerator γ z) (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) ((canceledNumerator_contDiff γ z).contDiffAt.of_le (by norm_num)) (by simp)]
  simpa using canceledNumerator_deriv_zero γ z

private lemma canceledNumerator_iteratedDerivWithin_two_zero (γ : ℝ) (z : ℂ)
    (hγ : 0 < γ) :
    iteratedDerivWithin 2 (canceledNumerator γ z) (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) ((canceledNumerator_contDiff γ z).contDiffAt.of_le (by norm_num)) (by simp)]
  change iteratedDeriv 2 (fun t : ℝ => complexNumerator γ z t) 0 = 0
  rw [iteratedDeriv_succ]
  rw [show iteratedDeriv 1 (fun t : ℝ => complexNumerator γ z (t : ℂ)) =
    fun t : ℝ => deriv (complexNumerator γ z) (t : ℂ) by
    simpa using deriv_real_restrict _ ((complexNumerator_contDiff γ z).differentiable (by norm_num))]
  have hF' := ((complexNumerator_contDiff γ z).of_le (by norm_num)).differentiable_iteratedDeriv' 1
  simp [iteratedDeriv_succ] at hF'
  refine Eq.trans (hF' 0).hasDerivAt.comp_ofReal.deriv ?_
  refine Eq.trans ?_ (complexNumerator_iteratedDeriv_two_zero γ z hγ)
  simp [iteratedDeriv_succ]

private lemma canceledNumerator_taylorWithinEval_zero (γ : ℝ) (z : ℂ)
    (hγ : 0 < γ) (t : ℝ) :
    taylorWithinEval (canceledNumerator γ z) 2 (Icc 0 1) 0 t = 0 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, canceledNumerator_zero, canceledNumerator_iteratedDerivWithin_one_zero, canceledNumerator_iteratedDerivWithin_two_zero γ z hγ]

private lemma exists_canceledNumerator_taylor_bound (γ : ℝ) (z : ℂ)
    (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 1,
      ‖canceledNumerator γ z t‖ ≤ C * t ^ 3 := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound
    (n := 2)
    (by norm_num) ((canceledNumerator_contDiffOn γ z).of_le (by norm_num))
  refine ⟨C, ?_, ?_⟩
  · have h := hC 1 (by norm_num)
    rw [canceledNumerator_taylorWithinEval_zero γ z hγ 1] at h
    exact (norm_nonneg _).trans (by simpa using h)
  · intro t ht
    have h := hC t ht
    rw [canceledNumerator_taylorWithinEval_zero γ z hγ t] at h
    simpa using h

lemma realDenom_ge_quadratic {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    t ^ 2 / 4 ≤ realDenom γ t := by
  refine le_of_eq_of_le ?_ (mul_le_mul ((Real.self_le_sinh_iff).2 (by positivity)) ((Real.self_le_sinh_iff).2 (by positivity)) (by positivity) (by positivity))
  field_simp

lemma realDenom_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    0 < realDenom γ t := by
  unfold realDenom
  positivity

private lemma upsilonLogIntegrand_norm_le_of_taylor {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ t ∈ Icc 0 1, ‖canceledNumerator γ z t‖ ≤ C * t ^ 3)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖upsilonLogIntegrand γ z t‖ ≤ 4 * C := by
  have hDen := realDenom_pos hγ ht
  have hDLower := realDenom_ge_quadratic hγ ht
  have hDt : t ^ 3 / 4 ≤ realDenom γ t * t := by
    nlinarith
  have hDtPos := mul_pos hDen ht
  conv_lhs => rhs; equals canceledNumerator γ z t / (realDenom γ t * t) =>
    rw [upsilonLogIntegrand, canceledNumerator_eq_source]
    have hD :=
      Complex.ofReal_ne_zero.mpr (realDenom_pos hγ ht).ne'
    have hS₁ :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.2 (by positivity)).ne'
    have hS₂ :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.2 (div_pos ht hγ)).ne'
    have htC := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hRD : (realDenom γ t : ℂ) =
        Real.sinh (t * γ / 4) * Real.sinh (t / γ) := by
      simp [realDenom]
    grind
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hDen, abs_of_pos ht]
  exact le_trans (div_le_div_of_nonneg_right (hG t ⟨le_of_lt ht, ht1⟩) (le_of_lt hDtPos)) ((div_le_iff₀ hDtPos).2 <| by
    nlinarith)

private lemma upsilonLogIntegrand_integrableOn_Ioc {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) : IntegrableOn (upsilonLogIntegrand γ z) (Ioc 0 1) := by
  obtain ⟨C, hC, hG⟩ := exists_canceledNumerator_taylor_bound γ z hγ
  have hmeas : AEStronglyMeasurable (upsilonLogIntegrand γ z) volume := by
    have hA : Measurable (fun t => (Q γ / 2 - z) ^ 2 * Real.exp (-t)) := by
      fun_prop
    have ht : Measurable (fun t : ℝ => (t : ℂ)) := by
      fun_prop
    refine ((hA.sub (Measurable.div ?_ (by fun_prop))).div ht).aestronglyMeasurable
    fun_prop
  apply Measure.integrableOn_of_bounded (s := Ioc 0 1) (μ := volume) (by simp) hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact upsilonLogIntegrand_norm_le_of_taylor hγ z C hC hG ht.1 ht.2

def tailConst (γ : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * (γ / 4))) / 2) *
    ((1 - Real.exp (-2 * (1 / γ))) / 2)

lemma tailConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < tailConst γ := by
  have hγ4 : 0 < γ / 4 := by positivity
  have hγinv : 0 < 1 / γ := by positivity
  have h₁ : -2 * (γ / 4) < 0 := by linarith
  have h₂ : -2 * (1 / γ) < 0 := by linarith
  have h₁' :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr h₁)
  have h₂' :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr h₂)
  unfold tailConst
  positivity

private lemma real_sinh_ge_exp {a x : ℝ} (hax : a ≤ x) :
    ((1 - Real.exp (-2 * a)) / 2) * Real.exp x ≤ Real.sinh x := by
  have hexp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmono : Real.exp (-2 * x) ≤ Real.exp (-2 * a) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfactor : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * x) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfactor (le_of_lt (Real.exp_pos x))
  rw [Real.sinh_eq]
  linarith

lemma realDenom_ge_tail_exp {γ t : ℝ} (hγ : 0 < γ) (ht : 1 ≤ t) :
    tailConst γ * Real.exp (Q γ / 2 * t) ≤ realDenom γ t := by
  refine le_of_eq_of_le (b := (((1 - Real.exp (-2 * (γ / 4))) / 2) * Real.exp (t * γ / 4)) *
    (((1 - Real.exp (-2 * (1 / γ))) / 2) * Real.exp (t / γ))) ?_ ?_
  · unfold tailConst
    conv_lhs => rhs; equals Real.exp (t * γ / 4) * Real.exp (t / γ) =>
      rw [← Real.exp_add]
      conv_lhs => arg 1; equals t * γ / 4 + t / γ =>
        unfold Q
        field_simp [ne_of_gt hγ]
        ring
    ring
  refine le_of_le_of_eq (b := Real.sinh (t * γ / 4) * Real.sinh (t / γ)) ?_ ?_
  · refine mul_le_mul (real_sinh_ge_exp (by linarith only [mul_le_mul_of_nonneg_right ht hγ.le])) (real_sinh_ge_exp (div_le_div_of_nonneg_right ht (by positivity))) (le_of_lt (mul_pos ?_ (Real.exp_pos _))) (Real.sinh_pos_iff.mpr (by positivity)).le
    apply div_pos
    · apply sub_pos.mpr
      have hγinv : 0 < 1 / γ := by positivity
      exact Real.exp_lt_one_iff.mpr (by linarith)
    · norm_num
  rfl

lemma complex_sinh_norm_le_exp_abs_re (w : ℂ) :
    ‖Complex.sinh w‖ ≤ Real.exp |w.re| := by
  simp [Complex.sinh]
  trans (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2
  · bound
  simp [Complex.norm_exp]
  have h₁ : Real.exp w.re ≤ Real.exp |w.re| :=
    Real.exp_le_exp.mpr (le_abs_self _)
  have h₂ : Real.exp (-w.re) ≤ Real.exp |w.re| :=
    Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

lemma complex_cosh_norm_le_exp_abs_re (w : ℂ) :
    ‖Complex.cosh w‖ ≤ Real.exp |w.re| := by
  simp [Complex.cosh]
  refine le_trans (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)) ?_
  simp [Complex.norm_exp]
  have h₁ : Real.exp w.re ≤ Real.exp |w.re| :=
    Real.exp_le_exp.mpr (le_abs_self _)
  have h₂ : Real.exp (-w.re) ≤ Real.exp |w.re| :=
    Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

lemma upsilonLogIntegrand_norm_le_tail {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (hz0 : 0 < z.re) (hzQ : z.re < Q γ) {t : ℝ} (ht : 1 ≤ t) :
    ‖upsilonLogIntegrand γ z t‖ ≤
    ‖(Q γ / 2 : ℂ) - z‖ ^ 2 * Real.exp (-t) +
        (tailConst γ)⁻¹ * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) := by
  let w : ℂ := (Q γ / 2) - z
  let δ : ℝ := Q γ / 2 - |w.re|
  have hQpos : 0 < Q γ := by
    unfold Q
    positivity
  have hstrip : |w.re| < Q γ / 2 := by
    apply (abs_lt).2
    constructor <;> dsimp [w] <;> simp <;> linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdenPos := realDenom_pos hγ (by linarith : 0 < t)
  have hK := tailConst_pos hγ
  have hdeltaExp :
      Real.exp (|w.re| * t) / realDenom γ t ≤
        (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    apply (div_le_iff₀ hdenPos).2
    have hfactor : 0 ≤ (tailConst γ)⁻¹ * Real.exp (-δ * t) := by positivity
    have hprod := mul_le_mul_of_nonneg_left (realDenom_ge_tail_exp hγ ht) hfactor
    refine le_of_eq_of_le (Eq.symm ?_) hprod
    trans ((tailConst γ)⁻¹ * tailConst γ) *
      (Real.exp (-δ * t) * Real.exp (Q γ / 2 * t))
    · ring
    rw [inv_mul_cancel₀ hK.ne', ← Real.exp_add]
    grind
  have hB :
      ‖Complex.sinh (w * (t / 2)) ^ 2 / realDenom γ t‖ ≤
        (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos]
    refine le_trans (div_le_div_of_nonneg_right ?_ (le_of_lt hdenPos)) hdeltaExp
    have hre : (w * (t / 2)).re = w.re * (t / 2) := by simp
    have hnorm := complex_sinh_norm_le_exp_abs_re (w * (t / 2))
    refine le_of_le_of_eq (b := Real.exp |(w * (t / 2)).re| ^ 2) ?_ ?_
    · gcongr
    rw [pow_two, ← Real.exp_add, show |(w * (t / 2)).re| = |w.re| * (t / 2) by
      grind]
    congr 1
    ring
  have hbound :
      ‖(w ^ 2 * Complex.exp (-t) -
          Complex.sinh (w * (t / 2)) ^ 2 / realDenom γ t) / t‖ ≤
        ‖w‖ ^ 2 * Real.exp (-t) + (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div]
    conv_lhs => rhs; simp [abs_of_pos (by linarith : 0 < t)]
    trans (‖w ^ 2 * Complex.exp (-t)‖ +
      ‖Complex.sinh (w * (t / 2)) ^ 2 / realDenom γ t‖) / t
    · bound
    conv_lhs => arg 1; arg 1; equals ‖w‖ ^ 2 * Real.exp (-t) => simp [Complex.norm_exp]
    have hsum :
        ‖w‖ ^ 2 * Real.exp (-t) +
          ‖Complex.sinh (w * (t / 2)) ^ 2 / realDenom γ t‖ ≤
        ‖w‖ ^ 2 * Real.exp (-t) + (tailConst γ)⁻¹ * Real.exp (-δ * t) :=
      by
        gcongr
    calc
      _ ≤ _ := div_le_self
        (add_nonneg (by positivity) (by positivity)) ht
      _ ≤ _ := hsum
  simpa [upsilonLogIntegrand, w, δ, realDenom, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_sinh, Complex.ofReal_mul,
    abs_of_pos] using hbound

lemma upsilonLogIntegrand_aestronglyMeasurable (γ : ℝ) (z : ℂ) :
    AEStronglyMeasurable (upsilonLogIntegrand γ z) volume := by
  have hA : Measurable (fun t => (Q γ / 2 - z) ^ 2 * Real.exp (-t)) := by
    fun_prop
  refine ((hA.sub (Measurable.div ?_ (by fun_prop))).div (by fun_prop)).aestronglyMeasurable
  fun_prop

theorem upsilonLogIntegrand_integrableOn {γ : ℝ} (hγ : 0 < γ)
    (_hγ2 : γ < 2) (z : ℂ) (hz0 : 0 < z.re) (hzQ : z.re < Q γ) :
    IntegrableOn (upsilonLogIntegrand γ z) (Ioi 0) := by
  have upsilonLogIntegrand_integrableOn_Ioi_one : IntegrableOn (upsilonLogIntegrand γ z) (Ioi 1) := by
    let w := (Q γ / 2) - z
    let δ := Q γ / 2 - |w.re|
    let A := ‖(Q γ / 2) - z‖ ^ 2
    let B := (tailConst γ)⁻¹
    have hQpos : 0 < Q γ := by unfold Q; positivity
    have hstrip : |w.re| < Q γ / 2 := by
      apply (abs_lt).2
      constructor <;> dsimp [w] <;> simp <;> linarith
    have hmajor1 := (exp_neg_integrableOn_Ioi 1 (b := 1) (by norm_num)).const_mul A
    simp [mul_comm] at hmajor1
    rw [← MeasureTheory.IntegrableOn] at hmajor1
    have hmajor2 : IntegrableOn (fun t => B * Real.exp (-δ * t)) (Ioi 1) := by
      unfold MeasureTheory.IntegrableOn
      simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 (by dsimp [δ]; linarith)).const_mul B
    apply Integrable.mono' (hmajor1.add hmajor2)
      (upsilonLogIntegrand_aestronglyMeasurable γ z).restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [w, δ, A, B, tailConst, mul_comm] using upsilonLogIntegrand_norm_le_tail hγ z hz0 hzQ ht.le
  conv => arg 2; equals Ioc 0 1 ∪ Ioi 1 =>
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · grind
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [integrableOn_union]
  exact ⟨upsilonLogIntegrand_integrableOn_Ioc hγ z,
    upsilonLogIntegrand_integrableOn_Ioi_one⟩

end

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Complex MeasureTheory Set

/-!
# DOZZ — elementary strip identities for the defining Υ integral

These lemmas concern the literal integral definition on the strip. They do not
use or assert an entire continuation.
-/

/-- At the midpoint, the defining integrand vanishes pointwise. -/
theorem upsilonLog_center (γ : ℝ) :
    upsilonLog γ (Q γ / 2) = 0 := by
  simp [upsilonLog, upsilonLogIntegrand]

/-- Literal reflection of the logarithmic integral across the strip midpoint. -/
theorem upsilonLog_reflect (γ : ℝ) (z : ℂ)
    (_hz₀ : 0 < z.re) (_hzQ : z.re < Q γ) :
    upsilonLog γ (Q γ - z) = upsilonLog γ z := by
  have hcenter :
      (Q γ / 2) - (Q γ - z) = -((Q γ / 2) - z) := by
    ring
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [upsilonLogIntegrand, hcenter, neg_sq, neg_mul, Complex.sinh_neg]

end DOZZ.Proofs

section

/-!
# Uniqueness of the entire Upsilon continuation
-/

open Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

private theorem openStrip_mem_nhds (q : ℝ) (hq : 0 < q) :
    {z : ℂ | 0 < z.re ∧ z.re < q} ∈ 𝓝 ((q : ℂ) / 2) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < q}
  let c : ℂ := q / 2
  have hc : c ∈ S := by
    dsimp [c, S]
    simp only [Complex.div_ofNat_re, Complex.ofReal_re]
    constructor <;> linarith
  exact (IsOpen.preimage Complex.continuous_re isOpen_Ioo).mem_nhds hc

/-- Uniqueness of `Υ_{γ/2}` (identity theorem on the strip). -/
theorem _root_.DOZZ.IsUpsilon.unique {U V : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U)
    (hV : IsUpsilon γ V) : U = V := by
  have hQ : 0 < Q γ := by
    unfold Q
    positivity
  let c : ℂ := Q γ / 2
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < Q γ}
  have hS : S ∈ 𝓝 c := by
    exact openStrip_mem_nhds _ hQ
  have hEq : U =ᶠ[𝓝 c] V := by
    filter_upwards [hS] with z hz
    dsimp [S] at hz
    exact (hU.2 z hz.1 hz.2).trans (hV.2 z hz.1 hz.2).symm
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hU.1.analyticAt z) (fun z _ => hV.1.analyticAt z) hEq

/-- Reflection symmetry `Υ(Q - z) = Υ(z)`. -/
theorem IsUpsilon.reflect {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) :
    U (Q γ - z) = U z := by
  have hratio : γ / 2 < 2 / γ := by
    apply (div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
    conv_rhs => equals 4 / γ => ring
    apply (lt_div_iff₀ hγ).2
    have h1 : 0 < 2 - γ := by linarith
    have h2 : 0 < 2 + γ := by linarith
    nlinarith
  have hγQ : γ < Q γ := by
    unfold Q
    linarith
  have hQ : 0 < Q γ := by linarith
  let S : Set ℂ := {w | 0 < w.re ∧ w.re < Q γ}
  have hS : S ∈ 𝓝 ((Q γ : ℂ) / 2) := by
    exact openStrip_mem_nhds _ hQ
  have hEq : (fun w => U (Q γ - w)) =ᶠ[𝓝 ((Q γ : ℂ) / 2)] U := by
    filter_upwards [hS] with w hw
    dsimp [S] at hw
    have hw' : 0 < (Q γ - w).re ∧ (Q γ - w).re < Q γ := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      constructor <;> linarith
    rw [hU.2 (Q γ - w) hw'.1 hw'.2, upsilonLog_reflect γ w hw.1 hw.2]
    exact (hU.2 w hw.1 hw.2).symm
  have hVdiff : Differentiable ℂ (fun w => U (Q γ - w)) := by
    apply hU.1.comp
    fun_prop
  have hFunext := AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => hVdiff.analyticAt w) (fun w _ => hU.1.analyticAt w) hEq
  exact congrFun hFunext z

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory Set Topology

/-!
# Malmsten representation and Gamma identification
-/

private def malmstenRealNumerator (x u : ℝ) : ℝ :=
  (x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) +
    Real.exp (-x * u) - Real.exp (-u)

def malmstenRealIntegrand (x u : ℝ) : ℝ :=
  ((x - 1) * Real.exp (-u) +
    (Real.exp (-x * u) - Real.exp (-u)) / (1 - Real.exp (-u))) / u

private lemma malmstenRealIntegrand_eq_num {x u : ℝ} (hu : 0 < u) :
    malmstenRealIntegrand x u =
      malmstenRealNumerator x u / (u * (1 - Real.exp (-u))) := by
  rw [malmstenRealIntegrand, malmstenRealNumerator]
  have hden : 1 - Real.exp (-u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  grind

private lemma malmstenRealNumerator_contDiff (x : ℝ) :
    ContDiff ℝ 2 (malmstenRealNumerator x) := by
  unfold malmstenRealNumerator
  fun_prop

private lemma malmstenRealNumerator_zero (x : ℝ) : malmstenRealNumerator x 0 = 0 := by
  simp [malmstenRealNumerator]

private lemma malmstenRealNumerator_iteratedDerivWithin_one_zero (x : ℝ) :
    iteratedDerivWithin 1 (malmstenRealNumerator x) (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) ((malmstenRealNumerator_contDiff x).contDiffAt.of_le (by norm_num)) (by simp)]
  simpa using (by
      unfold malmstenRealNumerator
      simp (disch := fun_prop)
      ring)

private lemma malmstenRealNumerator_taylorWithinEval_zero (x u : ℝ) :
    taylorWithinEval (malmstenRealNumerator x) 1 (Icc 0 1) 0 u = 0 := by
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, malmstenRealNumerator_zero, malmstenRealNumerator_iteratedDerivWithin_one_zero]

private lemma exists_malmstenRealNumerator_taylor_bound (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 1,
      |malmstenRealNumerator x u| ≤ C * u ^ 2 := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound
    (f := malmstenRealNumerator x) (a := 0) (b := 1) (n := 1) (by norm_num) ((malmstenRealNumerator_contDiff x).contDiffOn.mono (Set.subset_univ _))
  refine ⟨C, ?_, ?_⟩
  · have h := hC 1 (by norm_num)
    rw [malmstenRealNumerator_taylorWithinEval_zero x 1] at h
    have h' : |malmstenRealNumerator x 1| ≤ C := by simpa using h
    grind
  · intro u hu
    have h := hC u hu
    rw [malmstenRealNumerator_taylorWithinEval_zero x u] at h
    simpa using h

private lemma malmstenRealIntegrand_norm_le_local {x u C : ℝ}
    (hC : 0 ≤ C)
    (hTaylor : ∀ u ∈ Icc 0 1, |malmstenRealNumerator x u| ≤ C * u ^ 2)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    |malmstenRealIntegrand x u| ≤ C / (1 - Real.exp (-1)) := by
  have hc : 0 < 1 - Real.exp (-1) := by
    norm_num
  have hden : 0 < u * (1 - Real.exp (-u)) := by
    apply mul_pos hu
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdenLower : (1 - Real.exp (-1)) * u ^ 2 ≤ u * (1 - Real.exp (-u)) := by
    have one_sub_exp_neg_ge_linear : (1 - Real.exp (-1)) * u ≤ 1 - Real.exp (-u) := by
      have hchord : Real.exp (-u) ≤ (1 - u) * Real.exp 0 + u * Real.exp (-1) := by
        simpa using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1))
          (by positivity) hu.le (by ring)
      refine le_of_eq_of_le ?_ (sub_le_sub_left hchord 1)
      simp [Real.exp_zero]
      ring
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (one_sub_exp_neg_ge_linear) hu.le)
    ring
  rw [malmstenRealIntegrand_eq_num hu, abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  refine le_trans (hTaylor u ⟨hu.le, hu1⟩) ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hdenLower (by positivity))
  field_simp

private lemma malmstenRealIntegrand_measurable (x : ℝ) :
    Measurable (malmstenRealIntegrand x) := by
  unfold malmstenRealIntegrand
  fun_prop

private lemma malmstenRealIntegrand_aestronglyMeasurable (x : ℝ) :
    AEStronglyMeasurable (malmstenRealIntegrand x) volume :=
  (malmstenRealIntegrand_measurable x).aestronglyMeasurable

private lemma malmstenRealIntegrand_norm_le_tail {x u : ℝ} (_hx : 0 < x)
    (hu : 1 ≤ u) :
    |malmstenRealIntegrand x u| ≤
      ((|x - 1| + 1) / (1 - Real.exp (-1))) * Real.exp (-u) +
        (1 / (1 - Real.exp (-1))) * Real.exp (-x * u) := by
  have hc : 0 < 1 - Real.exp (-1) := by
    norm_num
  have huPos : 0 < u := by linarith
  have hexp : Real.exp (-u) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hden : 1 - Real.exp (-1) ≤ 1 - Real.exp (-u) := by linarith
  have hden' : 0 < u * (1 - Real.exp (-u)) := by
    apply mul_pos huPos
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdenLower : 1 - Real.exp (-1) ≤ u * (1 - Real.exp (-u)) := by
    nlinarith
  have hfac' : 1 - Real.exp (-u) ≤ 1 := by
    linarith [Real.exp_pos (-u)]
  have hnum :
      |malmstenRealNumerator x u| ≤
        (|x - 1| + 1) * Real.exp (-u) + Real.exp (-x * u) := by
    unfold malmstenRealNumerator
    have ha :
        |(x - 1) * Real.exp (-u) * (1 - Real.exp (-u))| =
          |x - 1| * Real.exp (-u) * (1 - Real.exp (-u)) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    have hb :
        |Real.exp (-x * u) - Real.exp (-u)| ≤ Real.exp (-x * u) + Real.exp (-u) := by
      simpa [abs_of_pos (Real.exp_pos _)] using
        (abs_sub_le (Real.exp (-x * u)) 0 (Real.exp (-u)))
    trans |(x - 1) * Real.exp (-u) * (1 - Real.exp (-u))| +
      |Real.exp (-x * u) - Real.exp (-u)|
    · refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring
    trans |x - 1| * Real.exp (-u) * (1 - Real.exp (-u)) +
      Real.exp (-x * u) + Real.exp (-u)
    · linarith
    have hp : 0 ≤ |x - 1| * Real.exp (-u) :=
      mul_nonneg (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    have hq : 0 ≤ 1 - (1 - Real.exp (-u)) := by linarith
    nlinarith [mul_nonneg hp hq]
  rw [malmstenRealIntegrand_eq_num huPos, abs_div, abs_of_pos hden']
  refine le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hden')) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hden' hc).2 hdenLower) (by positivity)) ?_
  ring

private lemma malmstenRealIntegrand_integrableOn_Ioi_one {x : ℝ} (hx : 0 < x) :
    IntegrableOn (malmstenRealIntegrand x) (Ioi 1) := by
  let A := (|x - 1| + 1) / (1 - Real.exp (-1))
  let B := 1 / (1 - Real.exp (-1))
  have hmajor1 : IntegrableOn (fun u => A * Real.exp (-u)) (Ioi 1) := by
    unfold MeasureTheory.IntegrableOn
    simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 (b := 1) (by norm_num)).const_mul A
  have hmajor2 : IntegrableOn (fun u => B * Real.exp (-x * u)) (Ioi 1) := by
    unfold MeasureTheory.IntegrableOn
    simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 hx).const_mul B
  apply Integrable.mono' (hmajor1.add hmajor2) (malmstenRealIntegrand_aestronglyMeasurable x).restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hbound := malmstenRealIntegrand_norm_le_tail hx hu.le
  assumption

theorem malmstenRealIntegrand_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (malmstenRealIntegrand x) (Ioi 0) := by
  have malmstenRealIntegrand_integrableOn_Ioc : IntegrableOn (malmstenRealIntegrand x) (Ioc 0 1) := by
    obtain ⟨C, hC, hTaylor⟩ := exists_malmstenRealNumerator_taylor_bound x
    apply Measure.integrableOn_of_bounded (s := Ioc 0 1) (μ := volume) (by simp) (malmstenRealIntegrand_aestronglyMeasurable x)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa [Real.norm_eq_abs] using malmstenRealIntegrand_norm_le_local hC hTaylor hu.1 hu.2
  conv => arg 2; equals Ioc 0 1 ∪ Ioi 1 =>
    ext u
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · grind
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · linarith
  rw [integrableOn_union]
  exact ⟨malmstenRealIntegrand_integrableOn_Ioc,
    malmstenRealIntegrand_integrableOn_Ioi_one hx⟩

def malmstenRealH (x : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), malmstenRealIntegrand x u

private lemma malmstenRealIntegrand_convex_inequality {x y a b u : ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    malmstenRealIntegrand (a * x + b * y) u ≤
      a * malmstenRealIntegrand x u + b * malmstenRealIntegrand y u := by
  have hexp : Real.exp (-(a * x + b * y) * u) ≤
      a * Real.exp (-x * u) + b * Real.exp (-y * u) := by
    convert convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab using 1; ring_nf
  have hnum :
    malmstenRealNumerator (a * x + b * y) u ≤
        a * malmstenRealNumerator x u + b * malmstenRealNumerator y u := by
    unfold malmstenRealNumerator
    have hcoeff : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      grind
    have hlinear :
        (a * x + b * y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) -
            Real.exp (-u) =
          a * ((x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) +
            b * ((y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) := by
      linear_combination
        (Real.exp (-u) * (1 - Real.exp (-u))) * hcoeff +
          Real.exp (-u) * hab
    calc
      _ = ((a * x + b * y) - 1) * Real.exp (-u) * (1 - Real.exp (-u)) -
          Real.exp (-u) + Real.exp (-(a * x + b * y) * u) := by ring
      _ = Real.exp (-(a * x + b * y) * u) +
          ((a * x + b * y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) := by ring
      _ ≤ (a * Real.exp (-x * u) + b * Real.exp (-y * u)) +
          ((a * x + b * y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) := by
            gcongr
      _ = a * malmstenRealNumerator x u + b * malmstenRealNumerator y u := by
            unfold malmstenRealNumerator
            linear_combination hlinear
  rw [malmstenRealIntegrand_eq_num hu, malmstenRealIntegrand_eq_num hu,
    malmstenRealIntegrand_eq_num hu]
  refine le_of_le_of_eq (div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hu (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))))) ?_
  ring

private lemma malmstenRealH_convexOn : ConvexOn ℝ (Ioi 0) malmstenRealH := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 0 < a * x + b * y := by
    rcases le_total x y with hxy | hyx
    · have hmul := mul_le_mul_of_nonneg_left hxy hb
      have hle : x ≤ a * x + b * y := by
        calc
          x = (a + b) * x := by rw [hab]; ring
          _ = a * x + b * x := by ring
        linarith
      exact lt_of_lt_of_le hx hle
    · have hmul := mul_le_mul_of_nonneg_left hyx ha
      have hle : y ≤ a * x + b * y := by
        calc
          y = (a + b) * y := by rw [hab]; ring
          _ = a * y + b * y := by ring
        linarith
      exact lt_of_lt_of_le hy hle
  have hix := malmstenRealIntegrand_integrableOn hx
  have hiy := malmstenRealIntegrand_integrableOn hy
  have hiR : IntegrableOn
      (fun u => a * malmstenRealIntegrand x u + b * malmstenRealIntegrand y u)
      (Ioi 0) := by
    exact (Integrable.const_mul hix a).add (hiy.const_mul b)
  have hle := integral_mono_ae (malmstenRealIntegrand_integrableOn hz) hiR (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact malmstenRealIntegrand_convex_inequality hu ha hb hab)
  rw [integral_add (hix.const_mul a) (hiy.const_mul b), integral_const_mul,
    integral_const_mul] at hle
  assumption

theorem malmstenRealIntegrand_add_one_sub {x u : ℝ} (hu : 0 < u) :
    malmstenRealIntegrand (x + 1) u - malmstenRealIntegrand x u =
      u⁻¹ * (Real.exp (-u) - Real.exp (-x * u)) := by
  simp only [malmstenRealIntegrand_eq_num hu, malmstenRealNumerator]
  have hden : 1 - Real.exp (-u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  rw [show -(x + 1) * u = -u + -(x * u) by ring, Real.exp_add]
  grind

private lemma malmstenRealH_add_one {x : ℝ} (hx : 0 < x) :
    malmstenRealH (x + 1) = malmstenRealH x + Real.log x := by
  have hix1 := malmstenRealIntegrand_integrableOn (add_pos hx one_pos)
  have hix := malmstenRealIntegrand_integrableOn hx
  have hpoint : ∀ u ∈ Ioi 0,
      malmstenRealIntegrand (x + 1) u - malmstenRealIntegrand x u =
        u⁻¹ * (Real.exp (-u) - Real.exp (-x * u)) := by
    intro u hu
    exact malmstenRealIntegrand_add_one_sub hu
  have hint : IntegrableOn
      (fun u => u⁻¹ * (Real.exp (-u) - Real.exp (-x * u))) (Ioi 0) := by
    apply (hix1.sub hix).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpoint u hu
  have hfr := Frullani.integral_Ioi_eq (by
    have hcont : Continuous (fun u => Real.exp (-u)) := by fun_prop
    exact hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi) one_pos hx (by
    have hcont : ContinuousAt (fun u => Real.exp (-u)) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) Real.tendsto_exp_neg_atTop_nhds_zero (by simpa using hint)
  have hsubEval :
      ∫ u in Ioi 0,
          (malmstenRealIntegrand (x + 1) u - malmstenRealIntegrand x u) = Real.log x := by
    trans ∫ u in Ioi 0, u⁻¹ * (Real.exp (-u) - Real.exp (-x * u))
    · apply setIntegral_congr_fun measurableSet_Ioi
      exact hpoint
    simpa using hfr
  have hsubEq :
      (∫ u in Ioi 0, malmstenRealIntegrand (x + 1) u) -
        ∫ u in Ioi 0, malmstenRealIntegrand x u =
      ∫ u in Ioi 0,
        (malmstenRealIntegrand (x + 1) u - malmstenRealIntegrand x u) := by
    rw [integral_sub hix1 hix]
  unfold malmstenRealH
  linarith

private lemma malmstenRealH_one : malmstenRealH 1 = 0 := by
  unfold malmstenRealH malmstenRealIntegrand
  simp

private def malmstenRealExp (x : ℝ) : ℝ := Real.exp (malmstenRealH x)

theorem malmstenRealH_exp_eq_Gamma {x : ℝ} (hx : 0 < x) :
    Real.exp (malmstenRealH x) = Real.Gamma x := (Real.eq_Gamma_of_log_convex (by
    rw [show (Real.log ∘ malmstenRealExp) = malmstenRealH by
      funext y
      simp [Function.comp_apply, malmstenRealExp, Real.log_exp]]
    exact malmstenRealH_convexOn) (by
    intro y hy
    rw [malmstenRealExp, malmstenRealExp, malmstenRealH_add_one hy,
      Real.exp_add, Real.exp_log hy]
    ring) (by
    intro y hy
    exact Real.exp_pos _) (by rw [malmstenRealExp, malmstenRealH_one, Real.exp_zero])) hx

end DOZZ.Proofs
