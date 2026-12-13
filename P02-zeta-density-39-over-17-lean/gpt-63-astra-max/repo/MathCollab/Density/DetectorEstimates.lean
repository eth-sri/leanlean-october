module
public import MathCollab.Density.DetectorMellin
public import MathCollab.Density.DetectorGamma
public import MathCollab.Density.AbelZetaGrowth
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density

/-- A coarse bound uniform in the imaginary part, adequate for contour limits. -/
theorem norm_zetaMollifier_le_cutoff (X : ℝ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖zetaMollifier X s‖ ≤ (⌊X⌋₊ : ℝ) := by
  unfold zetaMollifier
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
        ‖(ArithmeticFunction.moebius d : ℂ)*(d : ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := Finset.sum_le_sum fun d hd => by
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
      have hm : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hdpos, Complex.neg_re]
      have hp : (d : ℝ)^(-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdreal (by linarith)
      exact (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (by positivity) _)).trans (by simpa using hp)
    _ = _ := by simp

/-- Actual zeta has a global linear majorant on the critical line. This is
coarse growth for contour convergence, not a Weyl estimate. -/
theorem norm_riemannZeta_critical_le_linear (t : ℝ) :
    ‖riemannZeta ((1/2 : ℂ)+(t : ℂ)*I)‖ ≤ 4*(1+|t|) := by
  let s : ℂ := (1/2 : ℂ)+(t : ℂ)*I
  have hre : s.re = 1/2 := by simp [s]
  have hs : s ≠ 1 := by intro h; have he := congrArg Complex.re h; simp [hre] at he
  have hden : (1/2 : ℝ) ≤ ‖s-1‖ := by
    have h := Complex.abs_re_le_norm (s-1)
    norm_num [hre] at h ⊢
    exact h
  have hr := ZetaGrowth.norm_abelZetaRemainder_le (s := s) (by rw [hre]; norm_num)
  rw [hre] at hr
  norm_num at hr
  have hsn : ‖s‖ ≤ 1+|t| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    norm_num [s] at h
    linarith
  change ‖riemannZeta s‖ ≤ _
  rw [ZetaGrowth.riemannZeta_eq_abel (by rw [hre]; norm_num) hs]
  calc
    _ ≤ ‖s/(s-1)‖ + ‖s*ZetaGrowth.abelZetaRemainder s‖ := norm_sub_le _ _
    _ = ‖s‖/‖s-1‖ + ‖s‖*‖ZetaGrowth.abelZetaRemainder s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖/(1/2)+‖s‖*2 := add_le_add
      (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden)
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    _ ≤ _ := by linarith

/-- One ordinate-independent horizontal majorant for arbitrary fixed X,Y,rho. -/
theorem norm_detectorKernel_horizontal {ρ : ℂ} {X Y u t : ℝ}
    (hY : 1 ≤ Y) (hβ' : ρ.re ≤ 1)
    (hu : 1/2-ρ.re ≤ u) (hu' : u ≤ 1/2) (ht : |ρ.im|+1 ≤ |t|) :
    ‖detectorKernel ρ X Y ((u : ℂ)+(t : ℂ)*I)‖ ≤
      (60*Y^(1/2 : ℝ)*(⌊X⌋₊ : ℝ)*(2+|ρ.im|)) * (1+|t|)^3*Real.exp (-|t|) := by
  let s : ℂ := (u : ℂ)+(t : ℂ)*I
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hure : (ρ+s).re = ρ.re+u := by simp [s]
  have huim : (ρ+s).im = ρ.im+t := by simp [s]
  have him : 1 ≤ |(ρ+s).im| := by
    rw [huim]
    have h := abs_add_le (ρ.im+t) (-ρ.im)
    have he : ρ.im+t+-ρ.im = t := by ring
    rw [he, abs_neg] at h
    linarith
  have hz := ZetaGrowth.norm_riemannZeta_le_five_mul_norm
    (s := ρ+s) (by rw [hure]; linarith) him
  have hnorm : ‖ρ+s‖ ≤ 2+|ρ.im|+|t| := by
    have h := Complex.norm_le_abs_re_add_abs_im (ρ+s)
    rw [hure, huim, abs_of_nonneg (show 0 ≤ ρ.re+u by linarith)] at h
    have hh := abs_add_le ρ.im t
    linarith
  have hz' : ‖riemannZeta (ρ+s)‖ ≤ 5*(2+|ρ.im|)*(1+|t|) := by
    nlinarith [mul_nonneg (abs_nonneg ρ.im) (abs_nonneg t), abs_nonneg t]
  have hm := norm_zetaMollifier_le_cutoff X (s := ρ+s) (by rw [hure]; linarith)
  have hg := norm_Gamma_contour_strip (a := u) (t := t)
    (by linarith) (by linarith) (by linarith [abs_nonneg ρ.im])
  have hp : ‖(Y : ℂ)^s‖ ≤ Y^(1/2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
    exact Real.rpow_le_rpow_of_exponent_le hY (by simpa [s] using hu')
  change ‖(Y : ℂ)^s * Complex.Gamma s * zetaMollifier X (ρ+s) * riemannZeta (ρ+s)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ Y^(1/2 : ℝ)*(12*(1+|t|)^2*Real.exp (-|t|))*(⌊X⌋₊ : ℝ)*
        (5*(2+|ρ.im|)*(1+|t|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hp hg (norm_nonneg _) (by positivity)) (norm_nonneg _)) hz'
        (norm_nonneg _) (by positivity) |>.trans (by gcongr)
    _ = _ := by ring

theorem tendsto_detector_horizontal_majorant (C : ℝ) :
    Tendsto (fun R : ℝ => C*(1+R)^3*Real.exp (-R)) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h := (((h0.add (h1.const_mul 3)).add (h2.const_mul 3)).add h3).const_mul C
  convert h using 1
  · funext R
    ring
  · simp

end MathCollab.Density
