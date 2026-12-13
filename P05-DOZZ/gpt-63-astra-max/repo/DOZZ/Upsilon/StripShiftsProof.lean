/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Upsilon.IntegralBounds
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section

section

/-!
# DOZZ Upsilon integral holomorphy

Differentiation under the defining integral on its strip of convergence.
-/

namespace DOZZ.Proofs

noncomputable section

open Set MeasureTheory Filter Topology

private lemma deriv_real_restrict (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    deriv (fun t : ℝ => F (t : ℂ)) = fun t : ℝ => deriv F (t : ℂ) := by
  funext t
  exact (hF t).hasDerivAt.comp_ofReal.deriv

private def zDerivNumComplex (γ : ℝ) (w t : ℂ) : ℂ :=
  -2 * w * Complex.exp (-t) * complexDenom γ t +
    t * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))

private def zDerivNum (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  zDerivNumComplex γ w (t : ℂ)

private def zDerivNumJoint (γ : ℝ) (p : ℂ × ℝ) : ℂ :=
  zDerivNum γ p.1 p.2

private lemma zDerivNumJoint_contDiff (γ : ℝ) :
    ContDiff ℝ 3 (zDerivNumJoint γ) := by
  have hF : ContDiff ℂ 3 (fun q : ℂ × ℂ => zDerivNumComplex γ q.1 q.2) := by
    fun_prop [zDerivNumComplex, complexDenom]
  have hF' : ContDiff ℝ 3 (fun q : ℂ × ℂ => zDerivNumComplex γ q.1 q.2) :=
    hF.restrict_scalars ℝ
  have hPair : ContDiff ℝ 3 (fun p : ℂ × ℝ => (p.1, (p.2 : ℂ))) := by
    exact contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  change ContDiff ℝ 3 ((fun q => zDerivNumComplex γ q.1 q.2) ∘
    fun p : ℂ × ℝ => (p.1, (p.2 : ℂ)))
  fun_prop

private lemma zDerivNum_third_continuous (γ : ℝ) :
    Continuous (fun p : ℂ × ℝ =>
      iteratedDeriv 3 (zDerivNum γ p.1) p.2) := by
  have hJ := zDerivNumJoint_contDiff γ
  have hEq : (fun p =>
      iteratedDeriv 3 (zDerivNum γ p.1) p.2) =
    (fun p =>
      iteratedFDeriv ℝ 3 (zDerivNumJoint γ) p
        (fun _ => (0, 1))) := by
    funext p
    let line : ℝ → ℂ × ℝ := fun t => (p.1, t)
    have hlineD : deriv line = fun _ => (0, 1) := by
      funext t
      exact ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)).deriv
    have hline3 : iteratedDeriv 3 line p.2 = 0 := by
      rw [iteratedDeriv_succ]
      rw [show iteratedDeriv 2 line = fun _ => 0 by
        funext t
        rw [iteratedDeriv_succ]
        simp
        rw [hlineD]
        simp]
      simp
    have hcomp := iteratedDeriv_vcomp_three
      (hg := hJ.contDiffAt)
      (hf := (by fun_prop : ContDiffAt ℝ 3 line p.2))
    rw [show iteratedDeriv 2 line p.2 = 0 by
      rw [iteratedDeriv_succ]
      simp
      rw [hlineD]
      simp,
      hline3] at hcomp
    simp only [line, hlineD] at hcomp
    conv at hcomp => rhs; lhs; lhs; rhs; equals 0 =>
      apply ContinuousMultilinearMap.map_coord_zero _ 0
      simp
    conv at hcomp => rhs; lhs; rhs; rhs; equals 0 =>
      apply ContinuousMultilinearMap.map_coord_zero _ 1
      simp
    simpa [line, Function.comp_def, zDerivNumJoint] using hcomp
  rw [hEq]
  fun_prop

private lemma zDerivNumComplex_deriv_eq (γ : ℝ) (w : ℂ) :
    deriv (zDerivNumComplex γ w) = fun t =>
      -2 * w * Complex.exp (-t) *
          (γ / 4 * Complex.cosh (t * γ / 4) * Complex.sinh (t / γ) +
            (γ : ℂ)⁻¹ * Complex.sinh (t * γ / 4) * Complex.cosh (t / γ)) +
        2 * w * Complex.exp (-t) * complexDenom γ t +
    Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2)) +
        t * w / 2 * (Complex.cosh (w * (t / 2)) ^ 2 + Complex.sinh (w * (t / 2)) ^ 2) := by
  funext t
  change deriv (fun t =>
      -2 * w * Complex.exp (-t) *
          (Complex.sinh (t * γ / 4) * Complex.sinh (t / γ)) +
        t * Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))) t = _
  simp (disch := fun_prop) [complexDenom, deriv_csinh, deriv_ccosh, deriv_cexp]
  ring_nf

private lemma zDerivNumContDiff (γ : ℝ) (w : ℂ) :
    ContDiff ℝ 3 (zDerivNum γ w) := by
  have hC : ContDiff ℂ 3 (zDerivNumComplex γ w) := by
    fun_prop [zDerivNumComplex, complexDenom]
  exact hC.restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff

private lemma zDerivNum_zero (γ : ℝ) (w : ℂ) : zDerivNum γ w 0 = 0 := by
  simp [zDerivNum, zDerivNumComplex, complexDenom]

private lemma zDerivNum_deriv_zero (γ : ℝ) (w : ℂ) : deriv (zDerivNum γ w) 0 = 0 := by
  erw [deriv_real_restrict _ ((by fun_prop [zDerivNumComplex, complexDenom] : ContDiff ℂ 1 (zDerivNumComplex γ w)).differentiable
    (by norm_num))]
  simp [zDerivNumComplex_deriv_eq, complexDenom]

private lemma zDerivNum_iteratedDerivWithin_one_zero (γ : ℝ) (w : ℂ) :
    iteratedDerivWithin 1 (zDerivNum γ w) (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) ((zDerivNumContDiff γ w).contDiffAt.of_le (by norm_num)) (by simp)]
  simpa using zDerivNum_deriv_zero γ w

private lemma zDerivNum_iteratedDerivWithin_two_zero {γ : ℝ} (hγ : 0 < γ)
    (w : ℂ) : iteratedDerivWithin 2 (zDerivNum γ w) (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) ((zDerivNumContDiff γ w).contDiffAt.of_le (by norm_num)) (by simp)]
  have zDerivNumComplex_iteratedDeriv_two_zero : iteratedDeriv 2 (zDerivNumComplex γ w) 0 = 0 := by
    rw [iteratedDeriv_succ]
    conv_lhs => arg 1; equals deriv (zDerivNumComplex γ w) => simp
    rw [zDerivNumComplex_deriv_eq]
    simp (disch := fun_prop) [complexDenom, deriv_csinh, deriv_ccosh, deriv_cexp]
    have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hγ)
    field_simp; ring
  change iteratedDeriv 2 (fun t : ℝ => zDerivNumComplex γ w t) 0 = 0
  rw [iteratedDeriv_succ]
  have hF :=
    (by fun_prop [zDerivNumComplex, complexDenom] : ContDiff ℂ 1 (zDerivNumComplex γ w)).differentiable
      (by norm_num)
  rw [show iteratedDeriv 1 (fun t : ℝ => zDerivNumComplex γ w (t : ℂ)) =
    fun t : ℝ => deriv (zDerivNumComplex γ w) (t : ℂ) by
    simpa using deriv_real_restrict _ hF]
  have hF' : Differentiable ℂ (deriv (zDerivNumComplex γ w)) := by
    fun_prop
  have hsecond := (hF' 0).hasDerivAt.comp_ofReal.deriv
  refine Eq.trans hsecond ?_
  refine Eq.trans ?_ (zDerivNumComplex_iteratedDeriv_two_zero)
  simp [iteratedDeriv_succ]

private lemma exists_zDerivNum_taylor_bound {γ : ℝ} (hγ : 0 < γ)
    (w₀ : ℂ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Metric.closedBall w₀ r, ∀ t ∈ Icc 0 1,
      ‖zDerivNum γ w t‖ ≤ C * t ^ 3 := by
  let K : Set (ℂ × ℝ) := Metric.closedBall w₀ r ×ˢ Icc 0 1
  let derivativeNorm : ℂ × ℝ → ℝ := fun p =>
    ‖iteratedDeriv 3 (zDerivNum γ p.1) p.2‖
  have hK : IsCompact K := IsCompact.prod (isCompact_closedBall w₀ r) isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image (zDerivNum_third_continuous γ).norm.continuousOn
  let C := max C₀ 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro w hw t ht
  have hderiv : ∀ y ∈ Icc 0 1,
      ‖iteratedDerivWithin 3 (zDerivNum γ w) (Icc 0 1) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
      ((zDerivNumContDiff γ w).contDiffAt) hy]
    apply le_trans _ (le_max_left C₀ 0)
    have hp : (w, y) ∈ K := ⟨hw, hy⟩
    exact hC₀ ⟨(w, y), hp, rfl⟩
  have hTaylor := taylor_mean_remainder_bound
   
    (by norm_num) (zDerivNumContDiff γ w).contDiffOn
    ht hderiv
  conv at hTaylor => lhs; rhs; rhs; rw [taylor_within_apply]; simp [Finset.sum_range_succ, zDerivNum_zero, zDerivNum_iteratedDerivWithin_one_zero, zDerivNum_iteratedDerivWithin_two_zero hγ w]
  norm_num at hTaylor
  have ht0 := ht.1
  have hnonneg : 0 ≤ C * t ^ 3 := mul_nonneg (le_max_right _ _)
    (pow_nonneg ht0 _)
  linarith

private def upsilonLogIntegrandDeriv (γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  zDerivNum γ ((Q γ / 2 : ℂ) - z) t /
    ((realDenom γ t : ℂ) * (t : ℂ))

private lemma deriv_upsilonLogIntegrand {γ : ℝ} {t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) (z : ℂ) :
    deriv (upsilonLogIntegrand γ · t) z =
      upsilonLogIntegrandDeriv γ z t := by
  have hD := Complex.ofReal_ne_zero.mpr (realDenom_pos hγ ht).ne'
  have htC := Complex.ofReal_ne_zero.mpr ht.ne'
  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hγ)
  have hS₁ : Complex.sinh (t * γ / 4) ≠ 0 := by
    conv_lhs => arg 1; equals ((t * γ / 4 : ℝ) : ℂ) => push_cast; ring
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.2 (by positivity)).ne'
  have hS₂ : Complex.sinh (t / γ) ≠ 0 := by
    conv_lhs => arg 1; equals ((t / γ : ℝ) : ℂ) => simp
    simpa using Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.2 (div_pos ht hγ)).ne'
  simp (disch := fun_prop) [upsilonLogIntegrand, upsilonLogIntegrandDeriv,
    zDerivNum, zDerivNumComplex, realDenom, complexDenom,
    deriv_csinh, deriv_cexp]
  grind

private lemma upsilonLogIntegrandDeriv_norm_le_of_taylor {γ : ℝ}
    (hγ : 0 < γ) (z : ℂ) (C : ℝ) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (_ht1 : t ≤ 1)
    (hTaylor : ‖zDerivNum γ ((Q γ / 2) - z) t‖ ≤ C * t ^ 3) :
    ‖upsilonLogIntegrandDeriv γ z t‖ ≤ 4 * C := by
  have hdenPos := realDenom_pos hγ ht
  have hdenQuad := realDenom_ge_quadratic hγ ht
  have hdenTLower : t ^ 3 / 4 ≤ realDenom γ t * t := by
    nlinarith
  rw [upsilonLogIntegrandDeriv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hdenPos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [div_le_iff₀ (mul_pos hdenPos ht)]
  nlinarith

private lemma upsilonLogIntegrandDeriv_norm_le_tail {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (hz0 : 0 < z.re) (hzQ : z.re < Q γ) {t : ℝ} (ht : 1 ≤ t) :
    ‖upsilonLogIntegrandDeriv γ z t‖ ≤
      2 * ‖(Q γ / 2 : ℂ) - z‖ * Real.exp (-t) +
        (tailConst γ)⁻¹ * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) := by
  let w : ℂ := (Q γ / 2 : ℂ) - z
  let δ : ℝ := Q γ / 2 - |w.re|
  have hQpos : 0 < Q γ := by unfold Q; positivity
  have hstrip : |w.re| < Q γ / 2 := by
    apply (abs_lt).2
    constructor <;> dsimp [w] <;> simp <;> linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdenPos := realDenom_pos hγ (by linarith : 0 < t)
  have hdenLower := realDenom_ge_tail_exp hγ ht
  have hK : 0 < tailConst γ := tailConst_pos hγ
  have hcomplexDenomNorm : ‖complexDenom γ t‖ = realDenom γ t := by
    rw [show complexDenom γ t = realDenom γ t by
      simp [complexDenom, realDenom],
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos]
  have hlinear :
      ‖-2 * w * Complex.exp (-t) * complexDenom γ t /
          (realDenom γ t * t)‖ ≤
        2 * ‖w‖ * Real.exp (-t) := by
    have hexp : ‖Complex.exp (-t)‖ = Real.exp (-t) := by
      simp [Complex.norm_exp]
    refine le_of_eq_of_le (b := (2 * ‖w‖ * Real.exp (-t) * realDenom γ t) /
      (realDenom γ t * t)) ?_ ?_
    · rw [norm_div]
      conv_lhs => rhs; rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hdenPos, abs_of_pos (by linarith : 0 < t)]
      simp [hcomplexDenomNorm, hexp]
    have htpos : 0 < t := by linarith
    have hcoef : 0 ≤ 2 * ‖w‖ * Real.exp (-t) := by positivity
    have hDt : realDenom γ t ≤ realDenom γ t * t := by
      simpa using mul_le_mul_of_nonneg_left ht hdenPos.le
    rw [div_le_iff₀ (mul_pos hdenPos htpos)]
    gcongr
  have hnonzero : (realDenom γ t : ℂ) * t ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdenPos.ne')
      (Complex.ofReal_ne_zero.mpr (by linarith))
  have hnonlinear :
      ‖(Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))) /
          realDenom γ t‖ ≤
        (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos]
    have hSinh : ‖Complex.sinh (w * (t / 2))‖ ≤ Real.exp (|w.re| * (t / 2)) := by
      refine le_of_le_of_eq (complex_sinh_norm_le_exp_abs_re _) ?_
      have hre : (w * (t / 2)).re = w.re * (t / 2) := by simp
      grind
    have hCosh : ‖Complex.cosh (w * (t / 2))‖ ≤ Real.exp (|w.re| * (t / 2)) := by
      refine le_of_le_of_eq (complex_cosh_norm_le_exp_abs_re _) ?_
      have hre : (w * (t / 2)).re = w.re * (t / 2) := by simp
      grind
    have hprod :
        ‖Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2))‖ ≤
          Real.exp (|w.re| * t) := by
      rw [norm_mul _ _]
      refine le_of_le_of_eq (mul_le_mul hSinh hCosh (norm_nonneg _) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      congr 1
      ring
    have hden :
        (tailConst γ)⁻¹ * Real.exp (-δ * t) * realDenom γ t ≥
          Real.exp (|w.re| * t) := by
      have hfactor :
          (tailConst γ)⁻¹ * Real.exp (-δ * t) *
              (tailConst γ * Real.exp (Q γ / 2 * t)) = Real.exp (|w.re| * t) := by
        trans ((tailConst γ)⁻¹ * tailConst γ) *
          (Real.exp (-δ * t) * Real.exp (Q γ / 2 * t))
        · ring
        rw [inv_mul_cancel₀ hK.ne', ← Real.exp_add]
        grind
      calc
        _ ≥ (tailConst γ)⁻¹ * Real.exp (-δ * t) *
            (tailConst γ * Real.exp (Q γ / 2 * t)) :=
              mul_le_mul_of_nonneg_left hdenLower (by positivity)
        _ = _ := hfactor
    have hdiv :
        Real.exp (|w.re| * t) / realDenom γ t ≤
          (tailConst γ)⁻¹ * Real.exp (-δ * t) :=
      (div_le_iff₀ hdenPos).2 hden
    refine le_of_eq_of_le rfl ?_
    exact le_trans (div_le_div_of_nonneg_right hprod hdenPos.le) hdiv
  have hsum := norm_add_le
    (-2 * w * Complex.exp (-(t : ℂ)) * complexDenom γ t /
      (realDenom γ t * t))
    (Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2)) /
      (realDenom γ t : ℂ))
  conv_lhs => rhs; equals (-2 * w * Complex.exp (-t) * complexDenom γ t /
      (realDenom γ t * t)) +
    (Complex.sinh (w * (t / 2)) * Complex.cosh (w * (t / 2)) /
      realDenom γ t) =>
    rw [upsilonLogIntegrandDeriv, zDerivNum, zDerivNumComplex]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hDC : (realDenom γ t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hdenPos.ne'
    field_simp [htC, hDC]
    have hqw : Q γ - 2 * z = 2 * w := by
      ring
    rw [hqw]
    have harg : (2 * w) * t / 2 ^ 2 = t * w / 2 := by ring
    ring
  calc
    _ ≤ 2 * ‖w‖ * Real.exp (-t) +
        (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
          linarith
    _ = _ := by simp [w, δ]

private lemma upsilonLogIntegrandDeriv_aestronglyMeasurable (γ : ℝ) (z : ℂ) :
    AEStronglyMeasurable (upsilonLogIntegrandDeriv γ z) volume := by
  refine (Measurable.div ?_ (by fun_prop [realDenom])).aestronglyMeasurable
  fun_prop [zDerivNum, zDerivNumComplex, complexDenom]

private lemma upsilonLog_hasDerivAt {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (z₀ : ℂ) (hz₀ : 0 < z₀.re) (hzQ : z₀.re < Q γ) :
    HasDerivAt (upsilonLog γ)
      (∫ t in Ioi 0, upsilonLogIntegrandDeriv γ z₀ t) z₀ := by
  let margin : ℝ := min z₀.re (Q γ - z₀.re)
  let r : ℝ := margin / 2
  let q : ℂ := Q γ / 2
  let w₀ : ℂ := q - z₀
  let W : ℝ := ‖w₀‖ + r
  let B : ℝ := (tailConst γ)⁻¹
  have hmargin : 0 < margin := by
    exact lt_min hz₀ (sub_pos.mpr hzQ)
  have hr : 0 < r := by positivity
  have hQpos : 0 < Q γ := by unfold Q; positivity
  have hqre : q.re = Q γ / 2 := by simp [q]
  have hWnonneg : 0 ≤ W := by positivity
  have hB_nonneg : 0 ≤ B := by
    exact le_of_lt (inv_pos.mpr (tailConst_pos hγ))
  obtain ⟨C, hC, hTaylor⟩ := exists_zDerivNum_taylor_bound hγ w₀ r
  let A : ℝ := 4 * C * Real.exp 1 + 2 * W
  let bound : ℝ → ℝ := fun t => A * Real.exp (-t) + B * Real.exp (-r * t)
  have hA_nonneg : 0 ≤ A := by positivity
  have hA_lower : 2 * W ≤ A := by
    linarith only [mul_nonneg hC (Real.exp_pos 1).le]
  have hs : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hz_near (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      |z.re - z₀.re| < r := by
    have hdist : dist z z₀ < r := Metric.mem_ball.mp hz
    have hre := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by
      simpa [dist_eq_norm] using hdist)
    simpa [Complex.sub_re] using hre
  have hz_real_bounds (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      r < z.re ∧ z.re < Q γ - r := by
    have hc := hz_near z hz
    have hc' := abs_lt.mp hc
    have hmleft : margin ≤ z₀.re := min_le_left _ _
    have hmright : margin ≤ Q γ - z₀.re := min_le_right _ _
    constructor
    · dsimp [r] at hc' ⊢
      linarith
    · dsimp [r] at hc' ⊢
      linarith
  have hw_re_margin (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      |Q γ / 2 - z.re| ≤ Q γ / 2 - r := by
    obtain ⟨hzlow, hzhigh⟩ := hz_real_bounds z hz
    apply abs_le.mpr
    constructor <;> linarith
  have hw_norm_bound (z : ℂ) (hz : z ∈ Metric.ball z₀ r) :
      ‖(Q γ / 2) - z‖ ≤ W := by
    have hdist : dist z z₀ < r := Metric.mem_ball.mp hz
    have hdiff : dist ((Q γ / 2) - z) w₀ = dist z z₀ := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : ((Q γ / 2) - z) - w₀ = z₀ - z := by ring
      simp [heq, norm_sub_rev]
    dsimp [W, w₀]
    trans ‖w₀‖ + ‖z₀ - z‖
    · refine le_of_eq_of_le (b := ‖w₀ + (z₀ - z)‖) ?_ ?_
      · congr 1
        ring
      exact norm_add_le _ _
    refine le_of_eq_of_le (b := ‖w₀‖ + dist z z₀) ?_ ?_
    · simp [dist_eq_norm, norm_sub_rev]
    linarith
  have hTaylor_local {z : ℂ} (hz : z ∈ Metric.ball z₀ r)
      {t : ℝ} (ht : t ∈ Icc 0 1) :
      ‖zDerivNum γ ((Q γ / 2) - z) t‖ ≤ C * t ^ 3 := by
    apply hTaylor
    · have hdist : dist ((Q γ / 2) - z) w₀ ≤ r := by
        rw [dist_eq_norm]
        conv_lhs => rhs; equals z₀ - z => ring
        have hdz : dist z z₀ < r := Metric.mem_ball.mp hz
        simpa [dist_eq_norm, norm_sub_rev] using hdz.le
      exact Metric.mem_closedBall.mpr hdist
    · exact ht
  have hparam_bound : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∀ z ∈ Metric.ball z₀ r,
        ‖upsilonLogIntegrandDeriv γ z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    by_cases ht1 : t ≤ 1
    · have hTaylor' := hTaylor_local hz ⟨le_of_lt ht, ht1⟩
      have hsmall := upsilonLogIntegrandDeriv_norm_le_of_taylor hγ z C hC ht ht1 hTaylor'
      have hexp : 1 ≤ Real.exp (1 - t) := by
        exact Real.one_le_exp_iff.mpr (by linarith)
      have hcoeff : 4 * C ≤ A * Real.exp (-t) := by
        dsimp [A]
        have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * C)
        conv at h => rhs; rhs; equals Real.exp 1 * Real.exp (-t) =>
          rw [← Real.exp_add]
          congr 1
        linarith only [h, mul_nonneg hWnonneg (Real.exp_pos (-t)).le]
      refine le_trans hsmall ?_
      refine le_trans hcoeff ?_
      bound
    · have ht' : 1 ≤ t := le_of_not_ge ht1
      obtain ⟨hzlow, hzhigh⟩ := hz_real_bounds z hz
      have hzQ' : z.re < Q γ := lt_of_lt_of_le hzhigh (by linarith)
      have htail := upsilonLogIntegrandDeriv_norm_le_tail hγ z (lt_trans hr hzlow) hzQ' ht'
      have hδ : r ≤ Q γ / 2 - |Q γ / 2 - z.re| := by
        have habs := hw_re_margin z hz
        linarith
      have hfirst :
          2 * ‖(Q γ / 2) - z‖ * Real.exp (-t) ≤ A * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (by
          grind) (Real.exp_pos _).le
      have hsecond :
          B * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) ≤
            B * Real.exp (-r * t) := by
        apply mul_le_mul_of_nonneg_left _ hB_nonneg
        apply Real.exp_le_exp.mpr
        have ht0 : 0 ≤ t := by linarith
        have hmul := mul_le_mul_of_nonneg_right hδ ht0
        linarith only [hmul]
      have htail' := add_le_add hfirst hsecond
      bound
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (upsilonLogIntegrand γ z)
        (volume.restrict (Ioi 0)) := by
    filter_upwards [] with z
    exact (upsilonLogIntegrand_aestronglyMeasurable γ z).restrict
  have hF_int : Integrable (upsilonLogIntegrand γ z₀)
      (volume.restrict (Ioi 0)) := by
    exact upsilonLogIntegrand_integrableOn hγ hγ2 z₀ hz₀ hzQ
  have hF'_meas : AEStronglyMeasurable
      (upsilonLogIntegrandDeriv γ z₀)
      (volume.restrict (Ioi 0)) :=
    (upsilonLogIntegrandDeriv_aestronglyMeasurable γ z₀).restrict
  have hBound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h₁ : IntegrableOn (fun t => A * Real.exp (-t)) (Ioi 0) := by
      unfold MeasureTheory.IntegrableOn
      simpa [mul_comm] using
        (exp_neg_integrableOn_Ioi 0 (b := 1) (by norm_num)).const_mul A
    have h₂ : IntegrableOn (fun t => B * Real.exp (-r * t)) (Ioi 0) := by
      unfold MeasureTheory.IntegrableOn
      simpa [mul_comm] using
        (exp_neg_integrableOn_Ioi 0 hr).const_mul B
    exact h₁.add h₂
  obtain ⟨_, hhas⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas hparam_bound hBound_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      have hfun : DifferentiableAt ℂ (upsilonLogIntegrand γ · t) z := by
        fun_prop [upsilonLogIntegrand]
      simpa [deriv_upsilonLogIntegrand hγ ht z] using hfun.hasDerivAt)
  assumption

/-- The logarithm given by the convergent integral is holomorphic on its defining strip. -/
theorem upsilonLog_differentiableOn {γ : ℝ}
    (hγ : 0 < γ) (_hγ2 : γ < 2) :
    DifferentiableOn ℂ (upsilonLog γ)
      {z | 0 < z.re ∧ z.re < Q γ} := by
  intro z hz
  exact (upsilonLog_hasDerivAt hγ _hγ2 z hz.1 hz.2).differentiableAt.differentiableWithinAt

end

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Complex Filter MeasureTheory Set Topology

/-!
# DOZZ Upsilon shifts on the defining strip

The strip overlap equations are proved from the defining integral, before using
its entire continuation.
-/

private def upsilonRealIntegrand (γ z t : ℝ) : ℝ :=
  ((Q γ / 2 - z) ^ 2 * Real.exp (-t) -
      Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 /
        (Real.sinh (t * γ / 4) * Real.sinh (t / γ))) / t

private lemma upsilonLogIntegrand_real (γ z t : ℝ) :
    upsilonLogIntegrand γ z t = upsilonRealIntegrand γ z t := by
  simp [upsilonLogIntegrand, upsilonRealIntegrand]

private lemma Q_eq_b_add_inv_b {γ : ℝ} (hγ : 0 < γ) :
    Q γ = γ / 2 + (γ / 2)⁻¹ := by
  have hg := ne_of_gt hγ
  unfold Q
  ring

private lemma real_sinh_quotient_normalized {γ z t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 /
        (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) =
      (Real.exp (-z * t) + Real.exp (-(Q γ - z) * t) -
          2 * Real.exp (-(Q γ / 2) * t)) /
        ((1 - Real.exp (-(γ / 2) * t)) *
          (1 - Real.exp (-t / (γ / 2)))) := by
  let b : ℝ := γ / 2
  have hb : 0 < b := by positivity
  have hbne := ne_of_gt hb
  have hQ := Q_eq_b_add_inv_b hγ
  have hden₁ : Real.sinh (t * γ / 4) ≠ 0 := by
    refine (Real.sinh_pos_iff.2 ?_).ne'
    positivity
  have hden₂ : Real.sinh (t / γ) ≠ 0 := by
    positivity
  have hP₁ : 1 - Real.exp (-b * t) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    simpa only [neg_mul] using neg_lt_zero.mpr (mul_pos hb ht)
  have hP₂ : 1 - Real.exp (-t / b) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    simpa only [neg_div] using neg_lt_zero.mpr (div_pos ht hb)
  have hSinh1 : Real.sinh (b * t / 2) =
      Real.exp (b * t / 2) * (1 - Real.exp (-b * t)) / 2 := by
    rw [Real.sinh_eq]
    conv_lhs => lhs; rhs; equals Real.exp (b * t / 2) * Real.exp (-b * t) =>
      rw [← Real.exp_add]
      congr 1
      ring
    ring
  have hSinh2 : Real.sinh (t / (2 * b)) =
      Real.exp (t / (2 * b)) * (1 - Real.exp (-t / b)) / 2 := by
    rw [Real.sinh_eq]
    conv_lhs => lhs; rhs; equals Real.exp (t / (2 * b)) * Real.exp (-t / b) =>
      rw [← Real.exp_add]
      congr 1
      field_simp [hbne]
      ring
    ring
  have hSinhNum : Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 =
      (Real.exp ((Q γ / 2 - z) * t) - 2 +
        Real.exp (-((Q γ / 2 - z) * t))) / 4 := by
    rw [Real.sinh_eq]
    have hmul : Real.exp ((Q γ / 2 - z) * (t / 2)) *
        Real.exp ((Q γ / 2 - z) * (t / 2)) =
        Real.exp ((Q γ / 2 - z) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hmul' : Real.exp (-((Q γ / 2 - z) * (t / 2))) *
        Real.exp (-((Q γ / 2 - z) * (t / 2))) =
        Real.exp (-((Q γ / 2 - z) * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcross₁ : Real.exp ((Q γ / 2 - z) * (t / 2)) *
        Real.exp (-((Q γ / 2 - z) * (t / 2))) = 1 := by
      simp [← Real.exp_add]
    have hcross₂ : Real.exp (-((Q γ / 2 - z) * (t / 2))) *
        Real.exp ((Q γ / 2 - z) * (t / 2)) = 1 := by
      simp [← Real.exp_add]
    trans (Real.exp ((Q γ / 2 - z) * (t / 2)) -
      Real.exp (-((Q γ / 2 - z) * (t / 2)))) ^ 2 / 4
    · ring
    trans (Real.exp ((Q γ / 2 - z) * (t / 2)) ^ 2 -
      2 * Real.exp ((Q γ / 2 - z) * (t / 2)) *
        Real.exp (-((Q γ / 2 - z) * (t / 2))) +
      Real.exp (-((Q γ / 2 - z) * (t / 2))) ^ 2) / 4
    · ring
    linarith
  have hscale : Real.exp (b * t / 2) * Real.exp (t / (2 * b)) =
      Real.exp ((b + b⁻¹) * t / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hbne]
  have he₁ : Real.exp ((b + b⁻¹) * t / 2) *
      Real.exp (-((b + b⁻¹) / 2 * t)) = 1 := by
    rw [← Real.exp_add]
    conv_lhs => arg 1; equals 0 => ring
    rw [Real.exp_zero]
  have he₂ : Real.exp ((b + b⁻¹) * t / 2) *
      Real.exp (-z * t) =
        Real.exp (((b + b⁻¹) / 2 - z) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring_nf
  have he₃ : Real.exp ((b + b⁻¹) * t / 2) *
      Real.exp (-(b + b⁻¹ - z) * t) =
        Real.exp (-(((b + b⁻¹) / 2 - z) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring_nf
  have hdenom :
      Real.exp (b * t / 2) * (1 - Real.exp (-b * t)) / 2 *
        (Real.exp (t / (2 * b)) * (1 - Real.exp (-t / b)) / 2) =
      Real.exp ((b + b⁻¹) * t / 2) *
        ((1 - Real.exp (-b * t)) * (1 - Real.exp (-t / b))) / 4 := by
    grind
  grind

private def realKernel (γ z t : ℝ) : ℝ :=
  (Real.exp (-z * t) + Real.exp (-(Q γ - z) * t) -
      2 * Real.exp (-(Q γ / 2) * t)) /
    ((1 - Real.exp (-(γ / 2) * t)) * (1 - Real.exp (-t / (γ / 2))))

private lemma realKernel_shift_b {γ z t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    realKernel γ (z + γ / 2) t - realKernel γ z t =
      (Real.exp (-((γ / 2)⁻¹ - z) * t) - Real.exp (-z * t)) /
        (1 - Real.exp (-t / (γ / 2))) := by
  let b := γ / 2
  have hb : 0 < b := by positivity
  have hQ := Q_eq_b_add_inv_b hγ
  have hP₁ : 1 - Real.exp (-b * t) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    simpa only [neg_mul] using neg_lt_zero.mpr (mul_pos hb ht)
  have hP₂ : 1 - Real.exp (-t / b) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    simpa only [neg_div] using neg_lt_zero.mpr (div_pos ht hb)
  unfold realKernel
  rw [show γ / 2 = b by rfl, show -(z + b) * t = (-z * t) + (-b * t) by ring, Real.exp_add]
  conv_lhs => lhs; lhs; lhs; rhs; equals Real.exp (-(b⁻¹ - z) * t) =>
    rw [hQ]
    congr 1
    ring
  conv_lhs => rhs; lhs; lhs; rhs; rw [hQ, show -(b + b⁻¹ - z) * t = (-(b⁻¹ - z) * t) + (-b * t) by ring,
    Real.exp_add]
  rw [hQ]
  grind

private lemma upsilonRealIntegrand_eq_kernel {γ z t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) :
    upsilonRealIntegrand γ z t =
      ((Q γ / 2 - z) ^ 2 * Real.exp (-t) - realKernel γ z t) / t := by
  have real_sinh_quotient_eq_realKernel :
      Real.sinh ((Q γ / 2 - z) * (t / 2)) ^ 2 /
        (Real.sinh (t * γ / 4) * Real.sinh (t / γ)) = realKernel γ z t := real_sinh_quotient_normalized hγ ht
  rw [upsilonRealIntegrand, real_sinh_quotient_eq_realKernel]

private lemma upsilonRealIntegrand_shift_b_pointwise {γ z t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) :
    upsilonRealIntegrand γ (z + γ / 2) t - upsilonRealIntegrand γ z t =
      ((2 * (γ / 2) * z - 1) * Real.exp (-t) +
        (Real.exp (-z * t) - Real.exp (-((γ / 2)⁻¹ - z) * t)) /
          (1 - Real.exp (-t / (γ / 2)))) / t := by
  rw [upsilonRealIntegrand_eq_kernel hγ ht,
    upsilonRealIntegrand_eq_kernel (γ := γ) (z := z) (t := t) hγ ht]
  conv_lhs => equals (((Q γ / 2 - (z + γ / 2)) ^ 2 - (Q γ / 2 - z) ^ 2) * Real.exp (-t) -
    (realKernel γ (z + γ / 2) t - realKernel γ z t)) / t =>
    field_simp [ne_of_gt ht]
    ring
  conv_lhs => lhs; lhs; lhs; equals 2 * (γ / 2) * z - 1 =>
    rw [Q_eq_b_add_inv_b hγ]
    field_simp [show γ / 2 ≠ 0 by positivity]
    ring
  rw [realKernel_shift_b hγ ht]
  ring

private lemma upsilonRealIntegrand_integrableOn_of_complex {γ x : ℝ}
    (hComplex : IntegrableOn (upsilonLogIntegrand γ (x : ℂ))
      (Ioi 0)) : IntegrableOn (upsilonRealIntegrand γ x) (Ioi 0) := by
  exact (IntegrableOn.iff_ofReal).2 (by
    apply hComplex.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact upsilonLogIntegrand_real γ x t)

private lemma upsilonLog_real_integral (γ x : ℝ) :
    upsilonLog γ x =
      ∫ t in Ioi 0, upsilonRealIntegrand γ x t ∂volume := by
  unfold DOZZ.upsilonLog
  refine Eq.trans ?_ integral_ofReal
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact upsilonLogIntegrand_real γ x t

private def upsilonScaledShiftKernel (b z u : ℝ) : ℝ :=
  ((2 * b * z - 1) * Real.exp (-b * u) +
    (Real.exp (-(b * z) * u) - Real.exp (-(1 - b * z) * u)) /
      (1 - Real.exp (-u))) / u

private lemma upsilonRealIntegrand_shift_b_scaled {γ z u : ℝ}
    (hγ : 0 < γ) (hu : 0 < u) :
    (γ / 2) * (upsilonRealIntegrand γ (z + γ / 2) ((γ / 2) * u) -
      upsilonRealIntegrand γ z ((γ / 2) * u)) =
      upsilonScaledShiftKernel (γ / 2) z u := by
  let b := γ / 2
  have hb : 0 < b := by positivity
  have hbne := ne_of_gt hb
  have hdenom : 1 - Real.exp (-(b * u) / b) = 1 - Real.exp (-u) := by
    congr 1
    field_simp [hbne]
  rw [upsilonRealIntegrand_shift_b_pointwise hγ (mul_pos hb hu)]
  simp_rw [show γ / 2 = b by rfl]
  rw [show Real.exp (-z * (b * u)) = Real.exp (-(b * z) * u) by
    congr 1
    ring, show Real.exp (-(b⁻¹ - z) * (b * u)) =
      Real.exp (-(1 - b * z) * u) by
    congr 1
    field_simp [hbne],
    hdenom]
  unfold upsilonScaledShiftKernel
  field_simp

private lemma exp_frullani_integrableOn {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u => u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)))
      (Ioi 0) := by
  apply ((malmstenRealIntegrand_integrableOn (add_pos hb one_pos)).sub (malmstenRealIntegrand_integrableOn hb)).neg.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change -(malmstenRealIntegrand (b + 1) u - malmstenRealIntegrand b u) = _
  rw [malmstenRealIntegrand_add_one_sub hu]
  ring

private lemma exp_frullani_integral {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi 0, u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)) ∂volume =
      -Real.log b := by
  have hfr := Frullani.integral_Ioi_eq (by
    have hcont : Continuous (fun u => Real.exp (-u)) := by fun_prop
    exact hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi) hb one_pos (by
    have hcont : ContinuousAt (fun u => Real.exp (-u)) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) Real.tendsto_exp_neg_atTop_nhds_zero (by simpa using exp_frullani_integrableOn hb)
  conv_lhs => equals Real.log (1 / b) => simpa using hfr
  simp

private lemma upsilonScaledShiftKernel_eq_malmsten {b z u : ℝ} (hu : 0 < u) :
    upsilonScaledShiftKernel b z u =
      malmstenRealIntegrand (b * z) u - malmstenRealIntegrand (1 - b * z) u +
        (2 * b * z - 1) * (u⁻¹ * (Real.exp (-b * u) - Real.exp (-u))) := by
  have hden : 1 - Real.exp (-u) ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold upsilonScaledShiftKernel malmstenRealIntegrand
  ring

private lemma upsilonRealIntegral_shift_b {γ z : ℝ}
    (hγ : 0 < γ) (hz0 : 0 < z) (hzQ : z < 2 / γ)
    (hI₀ : IntegrableOn (upsilonRealIntegrand γ z) (Ioi 0))
    (hI₁ : IntegrableOn (upsilonRealIntegrand γ (z + γ / 2)) (Ioi 0)) :
    (∫ t in Ioi 0, upsilonRealIntegrand γ (z + γ / 2) t ∂volume) -
        ∫ t in Ioi 0, upsilonRealIntegrand γ z t ∂volume =
      malmstenRealH ((γ / 2) * z) - malmstenRealH (1 - (γ / 2) * z) +
        (1 - 2 * (γ / 2) * z) * Real.log (γ / 2) := by
  let b := γ / 2
  have hb : 0 < b := by positivity
  have hQ := Q_eq_b_add_inv_b hγ
  have hx1 : 0 < 1 - b * z := by
    have hmul := mul_lt_mul_of_pos_left (by
      rw [show 2 / γ = b⁻¹ by
        dsimp [b]
        field_simp [hγ.ne']] at hzQ
      exact hzQ) hb
    rw [mul_inv_cancel₀ (ne_of_gt hb)] at hmul
    linarith
  have hscaled :
      (∫ t in Ioi 0,
          upsilonRealIntegrand γ (z + γ / 2) t - upsilonRealIntegrand γ z t ∂volume) =
        ∫ u in Ioi 0, upsilonScaledShiftKernel b z u ∂volume := by
    trans ∫ u in Ioi 0,
      b * (upsilonRealIntegrand γ (z + γ / 2) (b * u) -
        upsilonRealIntegrand γ z (b * u)) ∂volume
    · rw [integral_const_mul]
      simpa using (integral_comp_mul_left_Ioi'
        (fun t => upsilonRealIntegrand γ (z + γ / 2) t -
          upsilonRealIntegrand γ z t) 0 hb).symm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simpa [b] using
      (upsilonRealIntegrand_shift_b_scaled hγ hu)
  have hxI := malmstenRealIntegrand_integrableOn (mul_pos hb hz0)
  have hyI := malmstenRealIntegrand_integrableOn hx1
  rw [← integral_sub hI₁ hI₀, hscaled]
  conv_lhs => equals malmstenRealH (b * z) - malmstenRealH (1 - b * z) +
    (2 * b * z - 1) *
      (∫ u in Ioi 0, u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)) ∂volume) =>
    trans ∫ u in Ioi 0,
      (malmstenRealIntegrand (b * z) u - malmstenRealIntegrand (1 - b * z) u +
        (2 * b * z - 1) * (u⁻¹ * (Real.exp (-b * u) - Real.exp (-u)))) ∂volume
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact upsilonScaledShiftKernel_eq_malmsten hu
    erw [integral_add (hxI.sub hyI) ((exp_frullani_integrableOn hb).const_mul (2 * b * z - 1))]
    change (∫ u in Ioi (0 : ℝ),
        malmstenRealIntegrand (b * z) u - malmstenRealIntegrand (1 - b * z) u) +
      ∫ u in Ioi (0 : ℝ),
        (2 * b * z - 1) * (u⁻¹ * (Real.exp (-b * u) - Real.exp (-u))) = _
    rw [integral_sub hxI hyI, integral_const_mul, exp_frullani_integral hb]
    rfl
  rw [exp_frullani_integral hb]
  ring

private lemma exp_upsilonLog_shift_b_real {γ : ℝ} (hγ : 0 < γ)
    {z : ℝ} (hz0 : 0 < z) (hzQ : z < 2 / γ)
    (hI₀ : IntegrableOn (upsilonRealIntegrand γ z) (Ioi 0))
    (hI₁ : IntegrableOn (upsilonRealIntegrand γ (z + γ / 2)) (Ioi 0)) :
    Complex.exp (upsilonLog γ ((z + γ / 2 : ℝ) : ℂ)) =
      lFun ((γ / 2 : ℂ) * (z : ℂ)) *
        ((γ / 2 : ℝ) : ℂ) ^ ((1 - γ * z : ℝ) : ℂ) *
        Complex.exp (upsilonLog γ (z : ℂ)) := by
  let b : ℝ := γ / 2
  let x : ℝ := b * z
  have hb : 0 < b := by positivity
  have hx1 : 0 < 1 - x := by
    dsimp [x, b]
    have hmul := mul_lt_mul_of_pos_left hzQ (by positivity : 0 < γ / 2)
    conv at hmul => rhs; equals 1 => field_simp
    linarith
  have hlogDiff :
      upsilonLog γ ((z + γ / 2 : ℝ) : ℂ) - upsilonLog γ (z : ℂ) =
        ((malmstenRealH x - malmstenRealH (1 - x) +
          (1 - 2 * x) * Real.log b : ℝ) : ℂ) := by
    rw [upsilonLog_real_integral, upsilonLog_real_integral]
    exact_mod_cast by convert upsilonRealIntegral_shift_b hγ hz0 hzQ hI₀ hI₁ using 1; ring
  have hgamma₁ := malmstenRealH_exp_eq_Gamma (mul_pos hb hz0)
  have hgamma₂ := malmstenRealH_exp_eq_Gamma hx1
  have harg₂ : 1 - x = ((1 - x : ℝ) : ℂ) := by
    push_cast
    ring
  calc
    Complex.exp (upsilonLog γ ((z + γ / 2 : ℝ) : ℂ)) =
        Complex.exp (((malmstenRealH x - malmstenRealH (1 - x) +
          (1 - 2 * x) * Real.log b : ℝ) : ℂ) + upsilonLog γ (z : ℂ)) := by
            congr 1
            linear_combination hlogDiff
    _ = Complex.exp (malmstenRealH x - malmstenRealH (1 - x) +
          (1 - 2 * x) * Real.log b : ℝ) *
          Complex.exp (upsilonLog γ z) := by rw [Complex.exp_add]
    _ = _ := by rw [← Complex.ofReal_exp]
                conv_rhs => arg 1; equals ((Real.exp (malmstenRealH x - malmstenRealH (1 - x) +
                  (1 - 2 * x) * Real.log b) : ℝ) : ℂ) =>
                  conv_lhs => lhs; equals (Real.Gamma x / Real.Gamma (1 - x) : ℝ) =>
                    unfold lFun
                    rw [show (γ / 2 : ℂ) * z = x by
                      dsimp [x, b]
                      push_cast
                      ring, harg₂,
                      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.ofReal_div]
                  conv_lhs => rhs; equals ((b ^ (1 - 2 * x) : ℝ) : ℂ) =>
                    rw [show (γ / 2) = b by rfl]
                    conv_lhs => arg 2; arg 1; equals 1 - 2 * x => ring
                    exact (Complex.ofReal_cpow (le_of_lt hb) _).symm
                  rw [← Complex.ofReal_mul]
                  refine (congrArg Complex.ofReal ?_).symm
                  rw [Real.exp_add, Real.exp_sub, hgamma₁, hgamma₂]
                  congr 1
                  rw [mul_comm, ← Real.rpow_def_of_pos hb]

private def upsilonBForwardFactor (γ : ℝ) (z : ℂ) : ℂ :=
  lFun ((γ / 2 : ℂ) * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z)

private lemma upsilonBForwardFactor_differentiableAt {γ : ℝ} (hγ : 0 < γ)
    {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonBForwardFactor γ) z := by
  let b : ℂ := γ / 2
  have hbR : 0 < γ / 2 := by positivity
  have hbzre : (b * z).re = (γ / 2) * z.re := by
    simp [b, Complex.mul_re]
  have hArgRe := hbzre ▸ mul_pos hbR hz
  have hbDiff : DifferentiableAt ℂ (b * ·) z := by fun_prop
  have hOneMinusDiff : DifferentiableAt ℂ (1 - b * ·) z := by fun_prop
  have hGamma :=
    Complex.differentiableAt_Gamma _ (by
      intro n hn
      have hzero := Eq.symm hn ▸ Gamma_neg_nat_eq_zero n
      exact (Complex.Gamma_ne_zero_of_re_pos hArgRe) hzero)
  have hGammaComp : DifferentiableAt ℂ
      (fun w => Complex.Gamma (b * w)) z := by
    fun_prop
  have hInvGammaComp := DifferentiableAt.fun_comp' z (f := (1 - b * ·))
    
    Complex.differentiable_one_div_Gamma.differentiableAt hOneMinusDiff
  have hPow : DifferentiableAt ℂ
      (fun w : ℂ => ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * w)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    · exact Or.inl (by
        apply Complex.ofReal_ne_zero.mpr
        positivity)
  change DifferentiableAt ℂ
    (fun w => Complex.Gamma (b * w) * (Complex.Gamma (1 - b * w))⁻¹ *
      (γ / 2 : ℝ) ^ (1 - γ * w)) z
  fun_prop

/-- Forward strip shift from the defining integral, assuming the source integral and its
derivative are available on the full strip. This form also applies to the dual parameter. -/
theorem exp_upsilonLog_shift_b_of_integrable {γ : ℝ} (hγ : 0 < γ)
    (hDiff : DifferentiableOn ℂ (upsilonLog γ)
      {z | 0 < z.re ∧ z.re < Q γ})
    (hInt : ∀ x : ℝ, 0 < x → x < Q γ →
      IntegrableOn (fun t : ℝ => upsilonLogIntegrand γ (x : ℂ) t) (Ioi 0))
    {z : ℂ} (hz0 : 0 < z.re) (hzQ : z.re < 2 / γ) :
    Complex.exp (upsilonLog γ (z + (γ / 2 : ℂ))) =
      lFun ((γ / 2 : ℂ) * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - (γ : ℂ) * z) *
        Complex.exp (upsilonLog γ z) := by
  let O : Set ℂ := {w | 0 < w.re ∧ w.re < 2 / γ}
  let T : Set ℂ := {w | 0 < w.re ∧ w.re < Q γ}
  let bC := (γ / 2 : ℂ)
  let f : ℂ → ℂ := fun w => Complex.exp (upsilonLog γ (w + bC))
  let g : ℂ → ℂ := fun w => upsilonBForwardFactor γ w *
    Complex.exp (upsilonLog γ w)
  have hb : 0 < γ / 2 := by positivity
  have hrecip : 2 / γ = (γ / 2)⁻¹ := by ring
  have hQ := Q_eq_b_add_inv_b hγ
  have hupper : 2 / γ < Q γ := by
    linarith
  have hOOpen : IsOpen O := by
    exact (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)
  have hOsubT : O ⊆ T := by
    intro w hw
    exact ⟨hw.1, lt_trans hw.2 hupper⟩
  have htrans : DifferentiableOn ℂ (fun w : ℂ => w + bC) O := by
    intro w hw
    fun_prop
  have hf : DifferentiableOn ℂ f O := by
    intro w hw
    refine differentiable_exp.differentiableAt.comp_differentiableWithinAt w
      (hDiff.fun_comp htrans ?_ w hw)
    intro w hw
    change _ ∧ _ at hw
    simp [bC]
    constructor
    · linarith
    · linarith
  have hg : DifferentiableOn ℂ g O := by
    intro w hw
    have hexp := differentiable_exp.differentiableAt.comp_differentiableWithinAt w ((hDiff w (hOsubT hw)).mono hOsubT)
    exact (upsilonBForwardFactor_differentiableAt hγ hw.1).differentiableWithinAt.mul hexp
  let x₀ := 1 / γ
  let w₀ := (x₀ : ℂ)
  have hw₀ : w₀ ∈ O := by
    change _ ∧ _
    simp only [w₀, Complex.ofReal_re]
    exact ⟨(by dsimp [x₀]; positivity), (by
      exact div_lt_div_of_pos_right (by norm_num) hγ)⟩
  have hrealEq : ∀ r : ℝ, 0 < r → r < 2 / γ → f r = g r := by
    intro r hr0 hrUpper
    have hI₀ := upsilonRealIntegrand_integrableOn_of_complex (hInt r hr0 (lt_trans hrUpper hupper))
    have hI₁ := upsilonRealIntegrand_integrableOn_of_complex
      (hInt (r + γ / 2) (by positivity) (by
        rw [hQ]
        have hrUpper' : r < (γ / 2)⁻¹ := by
          linarith
        linarith))
    simpa [f, g, upsilonBForwardFactor, bC] using exp_upsilonLog_shift_b_real hγ hr0 hrUpper hI₀ hI₁
  have hclosure : w₀ ∈ closure ({w | f w = g w} \ {w₀}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let d := min (ε / 2) (1 / (2 * γ))
    let r := x₀ + d
    have hd : 0 < d := lt_min (by linarith) (by positivity)
    refine ⟨(r : ℂ), ⟨hrealEq r (by positivity) ?_, (by
      intro heq
      have hreal : r = x₀ := Complex.ofReal_inj.mp (by assumption)
      exact (ne_of_gt hd) (by linarith))⟩, ?_⟩
    · have hdle : d ≤ 1 / (2 * γ) := min_le_right _ _
      dsimp [r, x₀]
      have hγ0 : 0 < 1 / γ := by positivity
      calc
        1 / γ + d ≤ 1 / γ + 1 / (2 * γ) := by
          gcongr
        _ = 1 / γ + (1 / 2) * (1 / γ) := by conv_lhs => arg 2; equals (1 / 2) * (1 / γ) => ring
        _ = (3 / 2) / γ := by ring
      exact div_lt_div_of_pos_right (by norm_num) hγ
    rw [dist_comm]
    rw [dist_eq_norm, ← Complex.ofReal_sub]
    simp [Complex.norm_real, Real.norm_eq_abs, show r - x₀ = d by ring, abs_of_pos hd]
    have hdε : d ≤ ε / 2 := min_le_left _ _
    linarith
  have hEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure
    (hf.analyticOnNhd hOOpen) (hg.analyticOnNhd hOOpen) ((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_re_lt _)).isPreconnected hw₀ hclosure
  exact hEqOn ⟨hz0, hzQ⟩

/-- Forward strip shift, using the convergence and holomorphy results for `upsilonLog` on the
defining strip. -/
theorem exp_upsilonLog_shift_b {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {z : ℂ} (hz0 : 0 < z.re) (hzQ : z.re < 2 / γ) :
    Complex.exp (upsilonLog γ (z + (γ / 2))) =
      lFun ((γ / 2) * z) * (γ / 2 : ℝ) ^ (1 - γ * z) *
        Complex.exp (upsilonLog γ z) := exp_upsilonLog_shift_b_of_integrable hγ (upsilonLog_differentiableOn hγ hγ2) (by
    intro x hx0 hxQ
    exact upsilonLogIntegrand_integrableOn hγ hγ2 _ (hx0)
      (hxQ)) hz0 hzQ

end DOZZ.Proofs
