module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex MeasureTheory Set Filter
open scoped ContDiff

namespace MathCollab.Density.Stronger.Atkinson

theorem norm_phaseIntegral_le_of_negative_slope {φ : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 φ x)
    (hslope : ∀ x ∈ Icc a b, deriv φ x ≤ -lam)
    (hmono : AntitoneOn (deriv φ) (Icc a b)) :
    ‖∫ x in a..b, Complex.exp (2 * Real.pi * I * (φ x : ℂ))‖ ≤ 1 / (lam * Real.pi) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp; positivity
  let c : ℂ := 2 * Real.pi * I
  have hc_ne : c ≠ 0 := by simp [c, Real.pi_ne_zero, I_ne_zero]
  have hc_norm : ‖c‖ = 2 * Real.pi := by simp [c, abs_of_pos Real.pi_pos]
  have hφ'cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (deriv φ) x := fun x hx =>
    (hφ x hx).derivWithin (m := 1) (by norm_num)
  have hφ1 : ∀ x ∈ Icc a b, HasDerivAt φ (deriv φ x) x := fun x hx =>
    ((hφ x hx).differentiableAt (by norm_num)).hasDerivAt
  have hφ2 : ∀ x ∈ Icc a b, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x hx =>
    ((hφ'cd x hx).differentiableAt (by norm_num)).hasDerivAt
  have hφ'cont : ContinuousOn (deriv φ) (Icc a b) := fun x hx =>
    (hφ'cd x hx).continuousAt.continuousWithinAt
  have hφ''cont : ContinuousOn (deriv (deriv φ)) (Icc a b) := fun x hx =>
    ((hφ'cd x hx).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hφcont : ContinuousOn φ (Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hne : ∀ x ∈ Icc a b, deriv φ x ≠ 0 := fun x hx => by linarith [hslope x hx]
  have hneg : ∀ x ∈ Icc a b, deriv φ x < 0 := fun x hx => by linarith [hslope x hx]
  let g : ℝ → ℝ := fun x => (deriv φ x)⁻¹
  let g' : ℝ → ℝ := fun x => -deriv (deriv φ) x / (deriv φ x) ^ 2
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := fun x hx => by
    rw [uIcc_of_le hab] at hx
    exact (hφ2 x hx).inv (hne x hx)
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    hφ''cont.neg.div (hφ'cont.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have hg'_nonneg : ∀ x ∈ Ioo a b, 0 ≤ g' x := fun x hx => by
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hd2 : deriv (deriv φ) x ≤ 0 := by
      have ht := (hφ2 x hx').tendsto_slope_zero_right
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
        (sub_nonpos.mpr (hmono hx' ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])))
    dsimp [g']; exact div_nonneg (neg_nonneg.mpr hd2) (sq_nonneg _)
  let u : ℝ → ℂ := fun x => (g x : ℂ) / c
  let u' : ℝ → ℂ := fun x => (g' x : ℂ) / c
  let v : ℝ → ℂ := fun x => Complex.exp (c * (φ x : ℂ))
  let v' : ℝ → ℂ := fun x => c * ((deriv φ x : ℝ) : ℂ) * v x
  have hu_deriv : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x := fun x hx =>
    (hg_deriv x hx).ofReal_comp.div_const c
  have hv_deriv : ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x := fun x hx => by
    rw [uIcc_of_le hab] at hx
    have h1 := ((hφ1 x hx).ofReal_comp.const_mul c).cexp
    convert h1 using 1; dsimp [v, v']; ring
  have hv_norm : ∀ x, ‖v x‖ = 1 := fun x => by
    dsimp [v, c]
    rw [Complex.norm_exp]
    simp
  have huv : ∀ x ∈ Icc a b, u x * v' x = v x := fun x hx => by
    dsimp [u, v', g]
    have hneC : ((deriv φ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne x hx)
    push_cast
    field_simp [hc_ne, hneC]
  have hu'_int : IntervalIntegrable u' volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).div_const c).intervalIntegrable_of_Icc hab
  have hv'_int : IntervalIntegrable v' volume a b := by
    have hvc : ContinuousOn v (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφcont))
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'cont)).mul hvc).intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : ∫ x in a..b, v x = ∫ x in a..b, u x * v' x :=
    intervalIntegral.integral_congr (fun x hx => by rw [uIcc_of_le hab] at hx; exact (huv x hx).symm)
  change ‖∫ x in a..b, v x‖ ≤ _
  rw [hlhs, hibp]
  have h1 : ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖ ≤
      ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hbu : ∀ x ∈ Icc a b, ‖u x * v x‖ = 1 / (2 * Real.pi * (-deriv φ x)) := fun x hx => by
    rw [norm_mul, hv_norm, mul_one]
    dsimp [u, g]
    rw [norm_div, hc_norm, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_neg (hneg x hx)]
    field_simp
  have hint_bound : ‖∫ x in a..b, u' x * v x‖ ≤ (g b - g a) / (2 * Real.pi) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable_of_Icc hab)
    calc ‖∫ x in a..b, u' x * v x‖
        ≤ ∫ x in a..b, ‖u' x * v x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, g' x / (2 * Real.pi) := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne_b : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
          filter_upwards [hne_b] with x hbne hx
          have hxoo : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hbne⟩
          rw [norm_mul, hv_norm, mul_one]
          dsimp [u']
          rw [norm_div, hc_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg'_nonneg x hxoo)]
      _ = (∫ x in a..b, g' x) / (2 * Real.pi) := intervalIntegral.integral_div _ _
      _ = (g b - g a) / (2 * Real.pi) := by rw [hftc]
  have hga : g a = -(1 / (-deriv φ a)) := by dsimp [g]; field_simp [hne a ⟨le_rfl, hab⟩]
  have hgb : g b = -(1 / (-deriv φ b)) := by dsimp [g]; field_simp [hne b ⟨hab, le_rfl⟩]
  have htotal : ‖u b * v b‖ + ‖u a * v a‖ + (g b - g a) / (2 * Real.pi) = 1 / (Real.pi * (-deriv φ a)) := by
    rw [hbu b ⟨hab, le_rfl⟩, hbu a ⟨le_rfl, hab⟩, hga, hgb]
    have hneA : -deriv φ a ≠ 0 := by linarith [hneg a ⟨le_rfl, hab⟩]
    have hneB : -deriv φ b ≠ 0 := by linarith [hneg b ⟨hab, le_rfl⟩]
    field_simp [Real.pi_ne_zero, hneA, hneB]
    ring
  have hfinal : 1 / (Real.pi * (-deriv φ a)) ≤ 1 / (lam * Real.pi) := by
    have hpa : lam ≤ -deriv φ a := by linarith [hslope a ⟨le_rfl, hab⟩]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
  linarith

theorem norm_phaseIntegral_le_of_positive_slope {φ : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 φ x)
    (hslope : ∀ x ∈ Icc a b, lam ≤ deriv φ x)
    (hmono : AntitoneOn (deriv φ) (Icc a b)) :
    ‖∫ x in a..b, Complex.exp (2 * Real.pi * I * (φ x : ℂ))‖ ≤ 1 / (lam * Real.pi) := by
  have hmem (x : ℝ) (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd (x : ℝ) (hx : x ∈ Icc (-b) (-a)) : deriv (fun y => φ (-y)) x = -deriv φ (-x) := by
    have h := (((hφ (-x) (hmem x hx)).differentiableAt (by norm_num)).hasDerivAt.comp
      x (hasDerivAt_neg x)).deriv
    simpa only [mul_neg_one, Function.comp_def] using! h
  have h := norm_phaseIntegral_le_of_negative_slope
    (φ := fun y => φ (-y)) (by linarith : -b ≤ -a) hlam
    (fun x hx => (hφ (-x) (hmem x hx)).comp x contDiff_neg.contDiffAt)
    (fun x hx => by rw [hd x hx]; exact neg_le_neg (hslope (-x) (hmem x hx)))
    (fun x hx y hy hxy => by rw [hd x hx, hd y hy]; exact neg_le_neg (hmono (hmem y hy) (hmem x hx) (by linarith)))
  rw [intervalIntegral.integral_comp_neg (f := fun x => Complex.exp (2 * Real.pi * I * (φ x : ℂ)))] at h
  simpa only [neg_neg] using h

end MathCollab.Density.Stronger.Atkinson
