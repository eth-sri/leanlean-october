/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # DOZZ Upsilon integral convergence -/

@[expose] public section

namespace DOZZ.Proofs

noncomputable section

open Set MeasureTheory Filter Topology

def realDenom (γ : ℝ) (t : ℝ) : ℝ :=
  Real.sinh (t * γ / 4) * Real.sinh (t / γ)

def tailConst (γ : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * (γ / 4))) / 2) * ((1 - Real.exp (-2 * (1 / γ))) / 2)

lemma realDenom_ge_quadratic {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    t ^ 2 / 4 ≤ realDenom γ t := by
  calc t ^ 2 / 4 = (t * γ / 4) * (t / γ) := by field_simp [hγ.ne']
    _ ≤ realDenom γ t := mul_le_mul (Real.self_le_sinh_iff.2 (by positivity))
      (Real.self_le_sinh_iff.2 (by positivity)) (by positivity) (by positivity)

lemma realDenom_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) : 0 < realDenom γ t :=
  mul_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.sinh_pos_iff.2 (div_pos ht hγ))

lemma tailConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < tailConst γ := by
  have h1 : 0 < 1 - Real.exp (-2 * (γ / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h2 : 0 < 1 - Real.exp (-2 * (1 / γ)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [div_pos one_pos hγ]))
  unfold tailConst; positivity

lemma realDenom_ge_tail_exp {γ t : ℝ} (hγ : 0 < γ) (ht : 1 ≤ t) :
    tailConst γ * Real.exp (Q γ / 2 * t) ≤ realDenom γ t := by
  have hsinh : ∀ {a x : ℝ}, a ≤ x → ((1 - Real.exp (-2 * a)) / 2) * Real.exp x ≤ Real.sinh x := fun {a x} hax => by
    have hm : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * x) := by linarith [Real.exp_le_exp.2 (show -2 * x ≤ -2 * a by linarith)]
    calc ((1 - Real.exp (-2 * a)) / 2) * Real.exp x ≤ ((1 - Real.exp (-2 * x)) / 2) * Real.exp x := by
          linarith [mul_le_mul_of_nonneg_right hm (Real.exp_pos x).le]
      _ = Real.sinh x := by
          rw [Real.sinh_eq, show (1 - Real.exp (-2 * x)) / 2 * Real.exp x = (Real.exp x - Real.exp x * Real.exp (-2 * x)) / 2 by ring,
            ← Real.exp_add, show x + -2 * x = -x by ring]
  have hq : Real.exp (Q γ / 2 * t) = Real.exp (t * γ / 4) * Real.exp (t / γ) := by
    rw [← Real.exp_add]; congr 1; unfold Q; field_simp [hγ.ne']; ring
  have hc2 : 0 < 1 - Real.exp (-2 * (1 / γ)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [div_pos one_pos hγ]))
  calc tailConst γ * Real.exp (Q γ / 2 * t)
      = (((1 - Real.exp (-2 * (γ / 4))) / 2) * Real.exp (t * γ / 4)) *
        (((1 - Real.exp (-2 * (1 / γ))) / 2) * Real.exp (t / γ)) := by unfold tailConst; rw [hq]; ring
    _ ≤ realDenom γ t := mul_le_mul (hsinh (by nlinarith)) (hsinh (div_le_div_of_nonneg_right ht hγ.le))
        (by positivity) (Real.sinh_pos_iff.2 (by positivity)).le

lemma complex_sinh_norm_le_exp_abs_re (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.exp |w.re| := by
  rw [Complex.sinh, norm_div, Complex.norm_ofNat]
  calc ‖Complex.exp w - Complex.exp (-w)‖ / 2 ≤ (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ Real.exp |w.re| := by
        simp only [Complex.norm_exp, Complex.neg_re]
        linarith [Real.exp_le_exp.2 (le_abs_self w.re), Real.exp_le_exp.2 (neg_le_abs w.re)]

lemma complex_cosh_norm_le_exp_abs_re (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.exp |w.re| := by
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  calc ‖Complex.exp w + Complex.exp (-w)‖ / 2 ≤ (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ Real.exp |w.re| := by
        simp only [Complex.norm_exp, Complex.neg_re]
        linarith [Real.exp_le_exp.2 (le_abs_self w.re), Real.exp_le_exp.2 (neg_le_abs w.re)]

lemma complex_sinh_sub_norm_le (u : ℂ) :
    ‖Complex.sinh u - u‖ ≤ ‖u‖ ^ 3 * Real.exp ‖u‖ := by
  have step : ∀ {f g : ℝ → ℂ} {C : ℝ}, 0 ≤ C → f 0 = 0 → (∀ s, HasDerivAt f (g s) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ C) → ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C := fun hC h0 hd hb s hs => by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hd x).differentiableAt) (fun x hx => by rw [(hd x).deriv]; exact hb x hx)
      (left_mem_Icc.2 zero_le_one) hs
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h
    exact h.trans (mul_le_of_le_one_right hC hs.2)
  have hlin : ∀ s : ℂ, HasDerivAt (fun x : ℂ => u * x) u s := fun s => by
    simpa using (hasDerivAt_id s).const_mul u
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖Complex.sinh (u * (s : ℂ))‖ ≤ ‖u‖ * Real.exp ‖u‖ :=
    step (by positivity) (by simp)
      (fun s => by simpa [mul_comm] using ((Complex.hasDerivAt_sinh _).comp (s : ℂ) (hlin s)).comp_ofReal)
      (fun s hs => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((complex_cosh_norm_le_exp_abs_re _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
        calc |(u * (s : ℂ)).re| = |u.re| * s := by simp [Complex.mul_re, abs_mul, abs_of_nonneg hs.1]
          _ ≤ ‖u‖ * 1 := mul_le_mul (Complex.abs_re_le_norm u) hs.2 hs.1 (norm_nonneg _)
          _ = ‖u‖ := mul_one _)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, ‖Complex.cosh (u * (s : ℂ)) - 1‖ ≤ ‖u‖ ^ 2 * Real.exp ‖u‖ :=
    step (by positivity) (by simp)
      (fun s => by simpa [mul_comm] using (((Complex.hasDerivAt_cosh _).comp (s : ℂ) (hlin s)).sub_const 1).comp_ofReal)
      (fun s hs => by rw [norm_mul, sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 s hs) (norm_nonneg _))
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, ‖Complex.sinh (u * (s : ℂ)) - u * (s : ℂ)‖ ≤ ‖u‖ ^ 3 * Real.exp ‖u‖ :=
    step (by positivity) (by simp)
      (fun s => by
        simpa [mul_sub, mul_comm] using (((Complex.hasDerivAt_sinh _).comp (s : ℂ) (hlin s)).sub (hlin s)).comp_ofReal)
      (fun s hs => by
        rw [show u * Complex.cosh (u * (s : ℂ)) - u = u * (Complex.cosh (u * (s : ℂ)) - 1) by ring,
          norm_mul, show ‖u‖ ^ 3 * Real.exp ‖u‖ = ‖u‖ * (‖u‖ ^ 2 * Real.exp ‖u‖) by ring]
        exact mul_le_mul_of_nonneg_left (h2 s hs) (norm_nonneg _))
  simpa using h3 1 (right_mem_Icc.2 zero_le_one)

lemma realDenom_sub_div_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (ht1 : t ≤ 1) :
    |(realDenom γ t - t ^ 2 / 4) / (realDenom γ t * t)| ≤
      (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹ := by
  have hsinh : ∀ {x : ℝ}, 0 < x → (Real.sinh x - x) / Real.sinh x ≤ x ^ 2 * Real.exp x := fun {x} hx => by
    have hsp : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
    have hsub : Real.sinh x - x ≤ x ^ 3 * Real.exp x := by
      have hc := complex_sinh_sub_norm_le (x : ℂ)
      rw [← Complex.ofReal_sinh, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.self_le_sinh_iff.2 hx.le)),
        abs_of_pos hx] at hc
      exact hc
    rw [div_le_iff₀ hsp]
    calc Real.sinh x - x ≤ x ^ 2 * Real.exp x * x := by linarith [show x ^ 2 * Real.exp x * x = x ^ 3 * Real.exp x by ring]
      _ ≤ x ^ 2 * Real.exp x * Real.sinh x := mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.2 hx.le) (by positivity)
  set a := t * γ / 4; set b := t / γ
  have ha : 0 < a := by positivity
  have hb : 0 < b := div_pos ht hγ
  have hDen := realDenom_pos hγ ht
  have hnn : 0 ≤ (realDenom γ t - t ^ 2 / 4) / (realDenom γ t * t) :=
    div_nonneg (sub_nonneg.2 (realDenom_ge_quadratic hγ ht)) (mul_pos hDen ht).le
  rw [abs_of_nonneg hnn]
  have hSa : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.2 ha).ne'
  have hSb : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.2 hb).ne'
  have hEq : (realDenom γ t - t ^ 2 / 4) / (realDenom γ t * t) =
      (Real.sinh a - a) / Real.sinh a / t + (a / Real.sinh a) * ((Real.sinh b - b) / Real.sinh b / t) := by
    have hab : t ^ 2 / 4 = a * b := by dsimp [a, b]; field_simp [hγ.ne']
    rw [realDenom, hab]; field_simp [hSa, hSb, ht.ne']; ring
  rw [hEq]
  have hA : (Real.sinh a - a) / Real.sinh a / t ≤ (γ / 4) ^ 2 * Real.exp (γ / 4) := by
    calc (Real.sinh a - a) / Real.sinh a / t ≤ a ^ 2 * Real.exp a / t := div_le_div_of_nonneg_right (hsinh ha) ht.le
      _ = t * ((γ / 4) ^ 2 * Real.exp a) := by dsimp [a]; field_simp [ht.ne']
      _ ≤ 1 * ((γ / 4) ^ 2 * Real.exp (γ / 4)) := mul_le_mul ht1
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by dsimp [a]; nlinarith)) (sq_nonneg _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hB : (Real.sinh b - b) / Real.sinh b / t ≤ γ⁻¹ ^ 2 * Real.exp γ⁻¹ := by
    calc (Real.sinh b - b) / Real.sinh b / t ≤ b ^ 2 * Real.exp b / t := div_le_div_of_nonneg_right (hsinh hb) ht.le
      _ = t * (γ⁻¹ ^ 2 * Real.exp b) := by dsimp [b]; field_simp [ht.ne', hγ.ne']
      _ ≤ 1 * (γ⁻¹ ^ 2 * Real.exp γ⁻¹) := mul_le_mul ht1
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by dsimp [b]; rw [div_eq_mul_inv]; nlinarith [inv_pos.2 hγ])) (sq_nonneg _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have ha1 : a / Real.sinh a ≤ 1 := (div_le_one (Real.sinh_pos_iff.2 ha)).2 (Real.self_le_sinh_iff.2 ha.le)
  have hB0 : 0 ≤ (Real.sinh b - b) / Real.sinh b / t :=
    div_nonneg (div_nonneg (sub_nonneg.2 (Real.self_le_sinh_iff.2 hb.le)) (Real.sinh_pos_iff.2 hb).le) ht.le
  nlinarith [mul_le_mul ha1 hB hB0 zero_le_one]

lemma upsilonLogIntegrand_norm_le_small {γ t : ℝ} (hγ : 0 < γ) (z : ℂ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖upsilonLogIntegrand γ z t‖ ≤
      ‖(Q γ / 2 : ℂ) - z‖ ^ 2 * (1 + (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹) +
        ‖(Q γ / 2 : ℂ) - z‖ ^ 3 * Real.exp ‖(Q γ / 2 : ℂ) - z‖ := by
  set w : ℂ := (Q γ / 2 : ℂ) - z
  set u : ℂ := w * ((t : ℂ) / 2)
  have hDen := realDenom_pos hγ ht
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hEq : upsilonLogIntegrand γ z t =
      w ^ 2 * (((Real.exp (-t) - 1 : ℝ) / t : ℝ) : ℂ) +
      w ^ 2 * (((realDenom γ t - t ^ 2 / 4 : ℝ) / (realDenom γ t * t) : ℝ) : ℂ) -
      (Complex.sinh u ^ 2 - u ^ 2) / ((realDenom γ t : ℂ) * (t : ℂ)) := by
    have hS1 : (Real.sinh (t * γ / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (by positivity)).ne'
    have hS2 : (Real.sinh (t / γ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (div_pos ht hγ)).ne'
    unfold upsilonLogIntegrand
    rw [show (Q γ / 2 : ℂ) - z = w from rfl]
    simp only [realDenom, u, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp [hS1, hS2, htC]; ring
  have h1 : ‖(((Real.exp (-t) - 1 : ℝ) / t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_one ht, abs_le]
    exact ⟨by linarith [Real.add_one_le_exp (-t)], by linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)]⟩
  have h2 : ‖(((realDenom γ t - t ^ 2 / 4 : ℝ) / (realDenom γ t * t) : ℝ) : ℂ)‖ ≤
      (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact realDenom_sub_div_le hγ ht ht1
  have h3 : ‖(Complex.sinh u ^ 2 - u ^ 2) / ((realDenom γ t : ℂ) * (t : ℂ))‖ ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ := by
    have hu : ‖u‖ = ‖w‖ * (t / 2) := by
      simp [u, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hsu : ‖Complex.sinh u + u‖ ≤ 2 * Real.exp ‖u‖ := by
      have hre : Real.exp |u.re| ≤ Real.exp ‖u‖ := Real.exp_le_exp.2 (Complex.abs_re_le_norm u)
      linarith [norm_add_le (Complex.sinh u) u, complex_sinh_norm_le_exp_abs_re u, Real.add_one_le_exp ‖u‖]
    have hnum : ‖Complex.sinh u ^ 2 - u ^ 2‖ ≤ t ^ 3 / 4 * (‖w‖ ^ 3 * Real.exp ‖w‖) := by
      rw [show Complex.sinh u ^ 2 - u ^ 2 = (Complex.sinh u - u) * (Complex.sinh u + u) by ring, norm_mul]
      calc ‖Complex.sinh u - u‖ * ‖Complex.sinh u + u‖
          ≤ (‖u‖ ^ 3 * Real.exp ‖u‖) * (2 * Real.exp ‖u‖) :=
            mul_le_mul (complex_sinh_sub_norm_le u) hsu (norm_nonneg _) (by positivity)
        _ = t ^ 3 / 4 * (‖w‖ ^ 3 * Real.exp (‖w‖ * t)) := by
            rw [hu, show (‖w‖ * (t / 2)) ^ 3 * Real.exp (‖w‖ * (t / 2)) * (2 * Real.exp (‖w‖ * (t / 2))) =
              t ^ 3 / 4 * (‖w‖ ^ 3 * (Real.exp (‖w‖ * (t / 2)) * Real.exp (‖w‖ * (t / 2)))) by ring,
              ← Real.exp_add]; ring_nf
        _ ≤ t ^ 3 / 4 * (‖w‖ ^ 3 * Real.exp ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (by nlinarith [norm_nonneg w])) (by positivity)) (by positivity)
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hDen, abs_of_pos ht, div_le_iff₀ (mul_pos hDen ht)]
    have hdt : t ^ 3 / 4 ≤ realDenom γ t * t := by
      nlinarith [realDenom_ge_quadratic hγ ht]
    calc ‖Complex.sinh u ^ 2 - u ^ 2‖ ≤ t ^ 3 / 4 * (‖w‖ ^ 3 * Real.exp ‖w‖) := hnum
      _ ≤ realDenom γ t * t * (‖w‖ ^ 3 * Real.exp ‖w‖) := mul_le_mul_of_nonneg_right hdt (by positivity)
      _ = ‖w‖ ^ 3 * Real.exp ‖w‖ * (realDenom γ t * t) := mul_comm _ _
  rw [hEq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, norm_pow]
  have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)
  have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖w‖)
  linarith

lemma upsilonLogIntegrand_norm_le_tail {γ : ℝ} (hγ : 0 < γ)
    (z : ℂ) (_hz0 : 0 < z.re) (_hzQ : z.re < Q γ) {t : ℝ} (ht : 1 ≤ t) :
    ‖upsilonLogIntegrand γ z t‖ ≤
    ‖(Q γ / 2 : ℂ) - z‖ ^ 2 * Real.exp (-t) +
        (tailConst γ)⁻¹ * Real.exp (-(Q γ / 2 - |Q γ / 2 - z.re|) * t) := by
  set w : ℂ := (Q γ / 2 : ℂ) - z
  set δ : ℝ := Q γ / 2 - |w.re|
  have ht0 : 0 < t := by linarith
  have hdenPos := realDenom_pos hγ ht0
  have hK := tailConst_pos hγ
  have hB : ‖Complex.sinh (w * (t / 2)) ^ 2 / (realDenom γ t : ℂ)‖ ≤ (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenPos, div_le_iff₀ hdenPos]
    have hS : ‖Complex.sinh (w * (t / 2))‖ ^ 2 ≤ Real.exp (|w.re| * t) := by
      have habs : |(w * (t / 2)).re| = |w.re| * (t / 2) := by
        simp [Complex.mul_re, abs_mul, abs_of_pos (by positivity : 0 < t / 2)]
      calc ‖Complex.sinh (w * (t / 2))‖ ^ 2 ≤ Real.exp |(w * (t / 2)).re| ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (complex_sinh_norm_le_exp_abs_re _) 2
        _ = Real.exp (|w.re| * t) := by rw [sq, ← Real.exp_add, habs]; congr 1; ring
    have hEq : Real.exp (|w.re| * t) = (tailConst γ)⁻¹ * Real.exp (-δ * t) * (tailConst γ * Real.exp (Q γ / 2 * t)) := by
      rw [show (tailConst γ)⁻¹ * Real.exp (-δ * t) * (tailConst γ * Real.exp (Q γ / 2 * t)) =
        ((tailConst γ)⁻¹ * tailConst γ) * (Real.exp (-δ * t) * Real.exp (Q γ / 2 * t)) by ring,
        inv_mul_cancel₀ hK.ne', one_mul, ← Real.exp_add]; congr 1; dsimp [δ]; ring
    exact hS.trans (hEq ▸ mul_le_mul_of_nonneg_left (realDenom_ge_tail_exp hγ ht) (by positivity))
  have hA : ‖w ^ 2 * Complex.exp (-(t : ℂ))‖ = ‖w‖ ^ 2 * Real.exp (-t) := by simp [Complex.norm_exp]
  have hbound : ‖(w ^ 2 * Complex.exp (-(t : ℂ)) - Complex.sinh (w * (t / 2)) ^ 2 / (realDenom γ t : ℂ)) / (t : ℂ)‖ ≤
      ‖w‖ ^ 2 * Real.exp (-t) + (tailConst γ)⁻¹ * Real.exp (-δ * t) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact (div_le_div_of_nonneg_right (norm_sub_le _ _) ht0.le).trans
      ((div_le_self (by positivity) ht).trans (by rw [hA]; linarith))
  simpa [upsilonLogIntegrand, w, δ, realDenom, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_sinh, Complex.ofReal_mul] using hbound

lemma upsilonLogIntegrand_aestronglyMeasurable (γ : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => upsilonLogIntegrand γ z t) volume := by
  have : Measurable (fun t : ℝ => upsilonLogIntegrand γ z t) := by unfold upsilonLogIntegrand; fun_prop
  exact this.aestronglyMeasurable

theorem upsilonLogIntegrand_integrableOn {γ : ℝ} (hγ : 0 < γ)
    (_hγ2 : γ < 2) (z : ℂ) (hz0 : 0 < z.re) (hzQ : z.re < Q γ) :
    IntegrableOn (fun t : ℝ => upsilonLogIntegrand γ z t) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => by by_cases h1 : t ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (lt_of_not_ge h1)],
      fun h => by rcases h with ⟨h, _⟩ | h <;> linarith⟩
  rw [hsplit, integrableOn_union]
  refine ⟨Measure.integrableOn_of_bounded (s := Ioc 0 1) (by simp)
      (upsilonLogIntegrand_aestronglyMeasurable γ z)
      (M := ‖(Q γ / 2 : ℂ) - z‖ ^ 2 * (1 + (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹) +
        ‖(Q γ / 2 : ℂ) - z‖ ^ 3 * Real.exp ‖(Q γ / 2 : ℂ) - z‖) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact upsilonLogIntegrand_norm_le_small hγ z ht.1 ht.2
  · set δ : ℝ := Q γ / 2 - |Q γ / 2 - z.re|
    have hδ : 0 < δ := by
      have : |Q γ / 2 - z.re| < Q γ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      dsimp [δ]; linarith
    have hmaj : IntegrableOn (fun t : ℝ => ‖(Q γ / 2 : ℂ) - z‖ ^ 2 * Real.exp (-t) + (tailConst γ)⁻¹ * Real.exp (-δ * t)) (Ioi 1) :=
      Integrable.add
        (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 (b := 1) one_pos).const_mul (‖(Q γ / 2 : ℂ) - z‖ ^ 2))
        (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 (b := δ) hδ).const_mul (tailConst γ)⁻¹)
    refine hmaj.mono' (upsilonLogIntegrand_aestronglyMeasurable γ z).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact upsilonLogIntegrand_norm_le_tail hγ z hz0 hzQ ht.le

end

end DOZZ.Proofs
