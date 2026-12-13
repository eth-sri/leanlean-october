/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ParameterSeriesDerivativeBounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Topology.NhdsWithin

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter Topology

/-! Local value and derivative data of the ordinary hypergeometric series. -/

/-- The ordinary Gauss series has positive convergence radius whenever its denominator parameter
is not a nonpositive integer. -/
theorem ordinaryHypergeometricSeries_radius_pos (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) :
    0 < (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ n : ℕ, a = -n
  · obtain ⟨n, hn⟩ := ha
    have htop := hn ▸ ordinaryHypergeometric_radius_top_of_neg_nat₁ ℂ b c
    exact htop ▸ ENNReal.zero_lt_top
  · by_cases hb : ∃ n : ℕ, b = -n
    · obtain ⟨n, hn⟩ := hb
      have htop : (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ := by
        rw [ordinaryHypergeometricSeries_symm, hn]
        exact ordinaryHypergeometric_radius_top_of_neg_nat₁ ℂ a c
      exact htop ▸ ENNReal.zero_lt_top
    · have ha' : ∀ n : ℕ, n ≠ -a := by
        intro n hn
        apply ha
        refine ⟨n, ?_⟩
        rw [hn]
        ring
      have hb' : ∀ n : ℕ, n ≠ -b := by
        intro n hn
        apply hb
        refine ⟨n, ?_⟩
        rw [hn]
        ring
      have hc' : ∀ n : ℕ, n ≠ -c := by
        intro n hn
        apply hc n
        rw [hn]
        ring
      rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c (fun n => ⟨ha' n, hb' n, hc' n⟩)]
      norm_num

/-- The ordinary Gauss power series converges throughout the open unit disk whenever its
denominator parameter is not a nonpositive integer. Terminating numerator parameters have
infinite radius; otherwise the radius is exactly one. -/
theorem ordinaryHypergeometricSeries_one_le_radius (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) :
    1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ n : ℕ, a = -n
  · obtain ⟨n, hn⟩ := ha
    have htop := hn ▸ ordinaryHypergeometric_radius_top_of_neg_nat₁ ℂ b c
    exact htop ▸ le_top
  · by_cases hb : ∃ n : ℕ, b = -n
    · obtain ⟨n, hn⟩ := hb
      have htop : (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ := by
        rw [ordinaryHypergeometricSeries_symm, hn]
        exact ordinaryHypergeometric_radius_top_of_neg_nat₁ ℂ a c
      exact htop ▸ le_top
    · have ha' : ∀ n : ℕ, n ≠ -a := by
        intro n hn
        apply ha
        refine ⟨n, ?_⟩
        rw [hn]
        ring
      have hb' : ∀ n : ℕ, n ≠ -b := by
        intro n hn
        apply hb
        refine ⟨n, ?_⟩
        rw [hn]
        ring
      have hc' : ∀ n : ℕ, n ≠ -c := by
        intro n hn
        apply hc n
        rw [hn]
        ring
      rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c
        (fun n => ⟨ha' n, hb' n, hc' n⟩)]

/-! Holomorphy of the four transformed local Gauss basis functions. -/

theorem gaussCutPlane_subset_gaussSlitPlane :
    gaussCutPlane ⊆ gaussSlitPlane := by
  intro z hz
  change _ ∨ _
  change _ ∨ _ at hz
  grind

theorem gaussCutPlane_subset_Complex_slitPlane :
    gaussCutPlane ⊆ Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff]
  change _ ∨ _ at hz
  grind

private theorem one_sub_gaussCutPlane_subset_gaussSlitPlane :
    (1 - ·) ⁻¹' gaussSlitPlane ⊇ gaussCutPlane := by
  intro z hz
  change _ ∨ _ at hz
  rcases hz with him | ⟨_, hlt⟩
  · left
    have him' : (1 - z).im = -z.im := by simp
    simpa using neg_ne_zero.mpr him
  · right
    have hre : (1 - z).re = 1 - z.re := by simp
    linarith

private theorem one_sub_gaussCutPlane_subset_Complex_slitPlane :
    (1 - ·) ⁻¹' Complex.slitPlane ⊇ gaussCutPlane := by
  intro z hz
  change 1 - z ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  change _ ∨ _ at hz
  rcases hz with him | ⟨hpos, hlt⟩
  · exact Or.inr (by simpa using neg_ne_zero.mpr him)
  · left
    have hre : (1 - z).re = 1 - z.re := by simp
    linarith

/-- Reflection across `1/2` preserves the common Gauss cut plane. -/
theorem one_sub_gaussCutPlane_subset_gaussCutPlane :
    (1 - ·) ⁻¹' gaussCutPlane ⊇ gaussCutPlane := by
  intro z hz
  change _ ∨ _ at hz
  rcases hz with him | ⟨hpos, hlt⟩
  · left
    have him' : (1 - z).im = -z.im := by simp
    simpa using neg_ne_zero.mpr him
  · right
    rw [show (1 - z).re = 1 - z.re by simp]
    constructor <;> linarith

theorem two_sub_parameter_ne_nat_neg {c : ℂ}
    (hc : ∀ n : ℤ, c ≠ n) : ∀ n : ℕ, 2 - c ≠ -n := by
  intro n heq
  apply hc (n + 2)
  exact_mod_cast by grind

theorem one_add_a_add_b_sub_c_ne_nat_neg {a b c : ℂ}
    (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∀ n : ℕ, 1 + a + b - c ≠ -n := by
  intro n heq
  apply hδ (n + 1)
  exact_mod_cast by grind

/-- The first local solution at zero inherits holomorphy from the defining family. -/
theorem gaussFMinus_differentiableOn_cutPlane
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    DifferentiableOn ℂ (gaussFMinus H a b c) gaussCutPlane := by
  exact ((hH a b c (by
      intro n heq
      apply hc (-n)
      exact heq.trans (by simp))).1).mono
    gaussCutPlane_subset_gaussSlitPlane

/-- The powered second local solution at zero is holomorphic on the common cut plane. -/
theorem gaussFPlus_differentiableOn_cutPlane
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℤ, c ≠ n) :
    DifferentiableOn ℂ (gaussFPlus H a b c) gaussCutPlane := by
  have hpow : DifferentiableOn ℂ (· ^ (1 - c)) gaussCutPlane :=
    differentiableOn_id.cpow_const (fun z hz => gaussCutPlane_subset_Complex_slitPlane hz)
  have htransOn :=
    (hH (a - c + 1) (b - c + 1) (2 - c)
      (two_sub_parameter_ne_nat_neg hc)).1.mono gaussCutPlane_subset_gaussSlitPlane
  unfold DOZZ.gaussFPlus
  fun_prop

/-- The first local solution at one is holomorphic on the common cut plane. -/
theorem gaussGMinus_differentiableOn_cutPlane
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    DifferentiableOn ℂ (gaussGMinus H a b c) gaussCutPlane := by
  have htransOn :=
    (hH a b (1 + a + b - c)
      (one_add_a_add_b_sub_c_ne_nat_neg hδ)).1.comp (by fun_prop) one_sub_gaussCutPlane_subset_gaussSlitPlane
  assumption

/-- The powered second local solution at one is holomorphic on the common cut plane. -/
theorem gaussGPlus_differentiableOn_cutPlane
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    DifferentiableOn ℂ (gaussGPlus H a b c) gaussCutPlane := by
  have one_add_c_sub_a_sub_b_ne_nat_neg : ∀ n : ℕ, 1 + c - a - b ≠ -n := by
    intro n heq
    apply hδ (-(n + 1))
    have hcast : c - a - b = -(n + 1) := by
      grind
    exact_mod_cast hcast
  have harg : DifferentiableOn ℂ (1 - ·) gaussCutPlane := by
    fun_prop
  exact (harg.cpow_const one_sub_gaussCutPlane_subset_Complex_slitPlane).mul ((hH (c - b) (c - a) (1 + c - a - b)
    (one_add_c_sub_a_sub_b_ne_nat_neg)).1.comp harg one_sub_gaussCutPlane_subset_gaussSlitPlane)

end DOZZ.Proofs

section

/-! First-order calculus rules for the Wirtinger derivative. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- The Wirtinger derivative obeys the ordinary product rule for real-differentiable
complex-valued functions. -/
theorem wirtingerZ_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w => f w * g w) z =
      f z * wirtingerZ g z + g z * wirtingerZ f z := by
  simp only [wirtingerZ, fderiv_fun_mul hf hg, add_apply, smul_apply]
  ring

/-- The Wirtinger derivative is additive on functions differentiable at the point. -/
theorem wirtingerZ_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w => f w + g w) z = wirtingerZ f z + wirtingerZ g z := by
  have hfd : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_add hf hg
  simp [wirtingerZ, hfd, add_apply]
  ring

/-- On a complex-differentiable function, the Wirtinger derivative is the ordinary complex
derivative. -/
theorem wirtingerZ_eq_deriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    wirtingerZ f z = deriv f z := by
  have hfR := hf.restrictScalars ℝ
  have hCR := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  have hI : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := hCR
  rw [wirtingerZ, hI, complexOfReal_deriv hfR hCR, ← mul_assoc, Complex.I_mul_I]
  ring

/-- The Wirtinger derivative annihilates the conjugate of a holomorphic function. -/
theorem wirtingerZ_star_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    wirtingerZ (fun w => star (f w)) z = 0 := by
  have hfR := hf.restrictScalars ℝ
  have hCR := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  have hI : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := hCR
  simp only [wirtingerZ, fderiv_star, ContinuousLinearMap.comp_apply]
  change (star (fderiv ℝ f z 1) -
      Complex.I * star (fderiv ℝ f z Complex.I)) / 2 = 0
  rw [hI, star_mul]
  simp only [Complex.star_def, Complex.conj_I]
  ring_nf
  simp

/-- A holomorphic times antiholomorphic tensor has the expected `z`-derivative. -/
theorem wirtingerZ_mul_star_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    wirtingerZ (fun w => f w * star (g w)) z =
      star (g z) * deriv f z := by
  rw [wirtingerZ_mul (hf.restrictScalars ℝ) (hg.restrictScalars ℝ).star,
    wirtingerZ_star_eq_zero_of_differentiableAt hg,
    wirtingerZ_eq_deriv_of_differentiableAt hf]
  simp

/-- The Wirtinger derivative is unchanged when two functions agree near the evaluation point. -/
theorem wirtingerZ_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hfg : f =ᶠ[𝓝 z] g) :
    wirtingerZ f z = wirtingerZ g z := by
  have hfd : fderiv ℝ f z = fderiv ℝ g z := by
    exact (hfg.hasFDerivAt_iff.mp hf.hasFDerivAt).unique hg.hasFDerivAt
  simp [wirtingerZ, hfd]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-! First-order regularity and Cauchy--Riemann consequences for the Wirtinger operator. -/

/-- The Wirtinger derivative of a twice continuously real-differentiable function is
once continuously real-differentiable. -/
theorem differentiableAt_wirtingerZ_of_contDiffAt_two
    {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fun w => wirtingerZ f w) z := by
  have hfd :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hnum : ContDiffAt ℝ 1
      (fun w => fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I) z := by
    fun_prop
  exact (hnum.div_const 2).differentiableAt (by norm_num)

/-- If the `∂z` derivative of a real-differentiable complex-valued function vanishes,
then its complex conjugate is complex-differentiable at that point. -/
theorem differentiableAt_star_of_wirtingerZ_eq_zero
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hzero : wirtingerZ f z = 0) :
    DifferentiableAt ℂ (fun w => star (f w)) z := by
  apply (differentiableAt_complex_iff_differentiableAt_real).2
  refine ⟨hf.star, ?_⟩
  have hzero' :
      (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2 = 0 := hzero
  have hrel : fderiv ℝ f z Complex.I = -Complex.I * fderiv ℝ f z 1 := by
    have hsub : fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I = 0 := by
      linear_combination (congrArg (· * 2) hzero')
    have hsub' :=
      sub_eq_zero.mp hsub
    trans -(Complex.I * Complex.I) *
      fderiv ℝ f z Complex.I
    · simp
    trans -Complex.I * (Complex.I * fderiv ℝ f z Complex.I)
    · ring
    rw [← hsub']
  rw [fderiv_star]
  simp [ContinuousLinearMap.comp_apply, hrel, smul_eq_mul]

/-- The Wirtinger derivative is additive for differences of real-differentiable maps. -/
theorem wirtingerZ_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w => f w - g w) z = wirtingerZ f z - wirtingerZ g z := by
  have hneg := wirtingerZ_mul (differentiableAt_const (-1 : ℂ)) hg
  conv at hneg => lhs; lhs; ext w; ring
  have hadd := wirtingerZ_add hf hg.neg
  have hsubFun : (fun w => f w - g w) = fun w => f w + -g w := by
    funext w
    ring
  have hadd' : wirtingerZ (fun w => f w + -g w) z =
      wirtingerZ f z - wirtingerZ g z := by
    conv at hadd => lhs; lhs; ext w; simp
    conv at hadd => rhs; rhs; equals -wirtingerZ g z =>
      rw [← show (fun w => -g w) = -g by
        funext w
        simp]
      simpa [wirtingerZ] using hneg
    simpa only [sub_eq_add_neg] using hadd
  assumption

/-- On a complex-differentiable nonvanishing denominator, the `∂z` derivative of its
reciprocal is the ordinary reciprocal derivative. -/
theorem wirtingerZ_inv_of_differentiableAt
    {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (hzero : f z ≠ 0) :
    wirtingerZ (fun w => (f w)⁻¹) z = -(f z)⁻¹ ^ 2 * deriv f z := by
  have hInv : DifferentiableAt ℂ (fun w => (f w)⁻¹) z := hf.inv hzero
  rw [wirtingerZ_eq_deriv_of_differentiableAt hInv]
  refine Eq.trans rfl ?_
  refine Eq.trans (hf.hasDerivAt.inv hzero).deriv ?_
  ring

end DOZZ.Proofs

section

/-! The conjugate Wirtinger operator and its product rule. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- The conjugate Wirtinger derivative, defined by conjugating the `∂z` operator. -/
def wirtingerBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  star (wirtingerZ (fun w => star (f w)) z)

/-- The conjugate Wirtinger derivative obeys the product rule for real-differentiable maps. -/
theorem wirtingerBar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerBar (fun w => f w * g w) z =
      f z * wirtingerBar g z + g z * wirtingerBar f z := by
  have hfstar : DifferentiableAt ℝ (fun w => star (f w)) z := by
    have hclm :=
      Complex.differentiable_conj.differentiableAt (x := f z)
    exact hclm.comp z hf
  have hgstar : DifferentiableAt ℝ (fun w => star (g w)) z := by
    exact (Complex.differentiable_conj.differentiableAt).comp z hg
  unfold wirtingerBar
  conv_lhs => rhs; lhs; equals (fun w => star (f w) * star (g w)) =>
    funext w
    rw [star_mul]
    ring
  rw [wirtingerZ_mul hfstar hgstar]
  simp

/-- The conjugate Wirtinger derivative is additive on real-differentiable maps. -/
theorem wirtingerBar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerBar (fun w => f w + g w) z = wirtingerBar f z + wirtingerBar g z := by
  unfold wirtingerBar
  conv_lhs => rhs; lhs; ext w; rw [star_add]
  rw [wirtingerZ_add (by
    have hclm : DifferentiableAt ℝ (starRingEnd ℂ) (f z) :=
      Complex.differentiable_conj.differentiableAt
    exact hclm.comp z hf) (by
    exact Complex.differentiable_conj.differentiableAt.comp z hg)]
  simp

/-- The conjugate Wirtinger derivative is unchanged by local equality of differentiable maps. -/
theorem wirtingerBar_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hfg : f =ᶠ[𝓝 z] g) : wirtingerBar f z = wirtingerBar g z := by
  have hstar : (fun w => star (f w)) =ᶠ[𝓝 z] (fun w => star (g w)) := by
    filter_upwards [hfg] with w hw
    rw [hw]
  have h := wirtingerZ_congr_of_eventuallyEq (by
    have hclm : DifferentiableAt ℝ (starRingEnd ℂ) (f z) :=
      Complex.differentiable_conj.differentiableAt
    exact hclm.comp z hf) (by
    exact Complex.differentiable_conj.differentiableAt.comp z hg) hstar
  exact congrArg star h

/-- The conjugate Wirtinger derivative annihilates a holomorphic function. -/
theorem wirtingerBar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : wirtingerBar f z = 0 := by
  unfold wirtingerBar
  rw [wirtingerZ_star_eq_zero_of_differentiableAt hf]
  simp

/-- If the conjugate of a real-differentiable map is holomorphic, its conjugate Wirtinger
derivative is the conjugate of the ordinary derivative of that holomorphic map. -/
theorem wirtingerBar_eq_star_deriv_of_star_differentiableAt
    {f h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z)
    (hfun : (fun w => star (f w)) = h) :
    wirtingerBar f z = star (deriv h z) := by
  unfold wirtingerBar
  rw [hfun, wirtingerZ_eq_deriv_of_differentiableAt hh]

end DOZZ.Proofs

end

section

/-! Regularity of conjugate Wirtinger derivatives when the conjugate function is holomorphic. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- If the conjugate of `f` is analytic on an open set, the conjugate Wirtinger derivative of `f`
is real-differentiable there. -/
theorem differentiableAt_wirtingerBar_of_analytic_conjugate
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ (fun w => star (f w)) U)
    {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (fun w => wirtingerBar f w) z := by
  have hclm :=
    Complex.differentiable_conj.differentiableAt (x := deriv (fun w => star (f w)) z)
  exact (hclm.comp z ((hf.deriv z hz).differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact wirtingerBar_eq_star_deriv_of_star_differentiableAt
      (hf w hw).differentiableAt (by rfl))

/-- Two conjugate Wirtinger derivatives are the conjugate of the second ordinary derivative
whenever the conjugate of the original function is analytic near the evaluation point. -/
theorem wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ (fun w => star (f w)) U)
    {z : ℂ} (hz : z ∈ U) :
    wirtingerBar (wirtingerBar f) z =
      star (deriv (deriv (fun w => star (f w))) z) := by
  have hderivAt := (hf.deriv z hz).differentiableAt
  have heq : (fun w => star (wirtingerBar f w)) =ᶠ[𝓝 z] deriv (fun w => star (f w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [wirtingerBar_eq_star_deriv_of_star_differentiableAt
    (hf w hw).differentiableAt (by rfl)]
    exact star_star _
  have hWZeq := wirtingerZ_congr_of_eventuallyEq (by
    exact Complex.differentiable_conj.differentiableAt.comp z (differentiableAt_wirtingerBar_of_analytic_conjugate hU hf hz)) (hderivAt.restrictScalars ℝ) heq
  change star _ = _
  rw [hWZeq, wirtingerZ_eq_deriv_of_differentiableAt hderivAt]

/-- The conjugate Wirtinger derivative of an antiholomorphic function is itself antiholomorphic. -/
theorem wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ (fun w => star (f w)) U)
    {z : ℂ} (hz : z ∈ U) :
    wirtingerZ (wirtingerBar f) z = 0 := by
  have hderivAt := (hf.deriv z hz).differentiableAt
  rw [wirtingerZ_congr_of_eventuallyEq (differentiableAt_wirtingerBar_of_analytic_conjugate hU hf hz) (by
    have hclm := Complex.differentiable_conj.differentiableAt (x := deriv (fun w => star (f w)) z)
    exact hclm.comp z (hderivAt.restrictScalars ℝ)) (by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact wirtingerBar_eq_star_deriv_of_star_differentiableAt
      (hf w hw).differentiableAt (by rfl))]
  exact wirtingerZ_star_eq_zero_of_differentiableAt hderivAt

/-- Two conjugate Wirtinger derivatives are real-differentiable when the original function's
conjugate is analytic nearby. -/
theorem differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ (fun w => star (f w)) U)
    {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (wirtingerBar (fun u => wirtingerBar f u)) z := by
  let h : ℂ → ℂ := fun w => star (f w)
  have hderiv2RealAt :=
    (hf.deriv.deriv z hz).differentiableAt.restrictScalars ℝ
  exact ((Complex.differentiable_conj.differentiableAt
    ).comp z hderiv2RealAt).congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
      hU hf hw)

/-- The second conjugate Wirtinger derivative is antiholomorphic whenever the original function's
conjugate is analytic. -/
theorem wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ (fun w => star (f w)) U)
    {z : ℂ} (hz : z ∈ U) :
    wirtingerZ (fun w => wirtingerBar (fun u => wirtingerBar f u) w) z = 0 := by
  let h : ℂ → ℂ := fun w => star (f w)
  have hderiv2At :=
    (hf.deriv.deriv z hz).differentiableAt
  rw [wirtingerZ_congr_of_eventuallyEq (differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate hU hf hz) (by
    exact (Complex.differentiable_conj.differentiableAt
      (x := deriv (deriv h) z)).comp z (hderiv2At.restrictScalars ℝ)) (by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
      hU hf hw)]
  exact wirtingerZ_star_eq_zero_of_differentiableAt hderiv2At

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-! Reflection of the real Gauss PDE under `z ↦ 1-z`. -/

private theorem hasFDerivAt_reflection (z : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (1 - ·)
      (-ContinuousLinearMap.id ℝ ℂ) z := by
  have hcomplex : HasDerivAt (1 - ·) (-1) z := (hasDerivAt_id z).const_sub 1
  convert hcomplex.hasFDerivAt.restrictScalars ℝ using 1
  ext w
  simp

/-- Pulling a real differentiable map back by `z ↦ 1-z` negates its `∂z` derivative. -/
theorem wirtingerZ_reflection {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (1 - z)) :
    wirtingerZ (fun w => f (1 - w)) z = -wirtingerZ f (1 - z) := by
  have hcomp := hf.hasFDerivAt.comp z (hasFDerivAt_reflection z)
  have hfd : fderiv ℝ (fun w => f (1 - w)) z =
      (fderiv ℝ f (1 - z)).comp (-ContinuousLinearMap.id ℝ ℂ) := hcomp.fderiv
  simp only [wirtingerZ, hfd, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]
  ring

private theorem gaussRegularPlane_reflection (z : ℂ)
    (hz : z ∈ gaussRegularPlane) : 1 - z ∈ gaussRegularPlane := by
  change _ ∧ _ at hz
  change 1 - z ≠ 0 ∧ 1 - z ≠ 1
  grind

/-- Reflection preserves the real-solution condition `IsRealGaussSolution` after
changing `c` to `1 + a + b - c`. -/
theorem realGaussSolution_reflection
    (a b c : ℝ) (T : ℂ → ℝ) (hT : IsRealGaussSolution a b c T) :
    IsRealGaussSolution a b (1 + a + b - c) (fun z => T (1 - z)) := by
  let F : ℂ → ℂ := fun z => T z
  let U : ℂ → ℂ := fun z => T (1 - z)
  have hregMap :=
    gaussRegularPlane_reflection
  have hF : ContDiffOn ℝ 2 F gaussRegularPlane := by
    intro z hz
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hT.1 z hz).contDiffAt (gaussRegularPlane_isOpen.mem_nhds hz)) |>.contDiffWithinAt
  have hUreg := hregMap
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (((hT.1 (1 - z) (hUreg z hz)).contDiffAt
      (gaussRegularPlane_isOpen.mem_nhds (hUreg z hz))).comp z (by fun_prop)).contDiffWithinAt
  intro z hz
  have hz' := hUreg z hz
  /- The second `∂z` derivative is invariant under reflection on an open domain stable
under `z ↦ 1-z`. -/
  have hsecond :
      wirtingerZ (wirtingerZ (fun v => F (1 - v))) z =
        wirtingerZ (wirtingerZ F) (1 - z) := by
    have hAt :=
      hF (1 - z) hz' |>.contDiffAt (gaussRegularPlane_isOpen.mem_nhds hz')
    have hG :=
      differentiableAt_wirtingerZ_of_contDiffAt_two hAt
    have hGcomp :=
      hG.comp z ((differentiableAt_const 1).sub differentiableAt_id)
    have hfirst := wirtingerZ_congr_of_eventuallyEq (differentiableAt_wirtingerZ_of_contDiffAt_two (hAt.comp z (by fun_prop))) hGcomp.neg (by
      filter_upwards [gaussRegularPlane_isOpen.mem_nhds hz] with w hw
      exact wirtingerZ_reflection
        (((hF (1 - w) (hregMap w hw)).contDiffAt
          (gaussRegularPlane_isOpen.mem_nhds (hregMap w hw))).differentiableAt (by norm_num)))
    have hcalc : wirtingerZ (fun w => -wirtingerZ F (1 - w)) z =
        wirtingerZ (wirtingerZ F) (1 - z) := by
      trans wirtingerZ (fun w => 0 - wirtingerZ F (1 - w)) z
      · simp
      refine Eq.trans (wirtingerZ_sub (differentiableAt_const 0) hGcomp) ?_
      conv_lhs => arg 1; equals 0 => simp [wirtingerZ]
      rw [wirtingerZ_reflection hG]
      ring
    exact hfirst.trans hcalc
  have hfirst := wirtingerZ_reflection
    (((hF (1 - z) hz').contDiffAt
      (gaussRegularPlane_isOpen.mem_nhds hz')).differentiableAt (by norm_num))
  have hfirst' : wirtingerZ F (1 - z) = -wirtingerZ U z := by
    dsimp [F, U] at hfirst ⊢
    linear_combination hfirst
  have hPDE := hT.2 (1 - z) hz'
  have hden : (1 - z) * (1 - (1 - z)) = z * (1 - z) := by ring
  have hcoeffmul :
      (c - (1 - z) * (a + b + 1)) /
          (z * (1 - z)) * (-wirtingerZ U z) =
        (((1 + a + b - c : ℝ) : ℂ) - z * (a + b + 1)) /
          (z * (1 - z)) * wirtingerZ U z := by
    conv_lhs => arg 1; arg 1; equals -(((1 + a + b - c : ℝ) : ℂ) - z * (a + b + 1)) =>
      push_cast
      ring
    ring
  grind

/-! A nonzero Wronskian makes a Hermitian tensor unique from its mixed Wirtinger jet. -/

/-- The four entries of a Hermitian tensor are determined by the value, the two first Wirtinger
derivatives, and the mixed derivative at any point where the basis Wronskian is nonzero. -/
theorem hermitianTensor_coefficients_eq_of_wirtinger_jet
    (f g df dg A B C D : ℂ) (hW : f * dg - df * g ≠ 0)
    (h₀₀ : A * f * star f + B * f * star g +
      C * g * star f + D * g * star g = 0)
    (h₁₀ : A * df * star f + B * df * star g +
      C * dg * star f + D * dg * star g = 0)
    (h₀₁ : A * f * star df + B * f * star dg +
      C * g * star df + D * g * star dg = 0)
    (h₁₁ : A * df * star df + B * df * star dg +
      C * dg * star df + D * dg * star dg = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hR₁prod : (f * dg - df * g) * (A * star f + B * star g) = 0 := by
    linear_combination dg * h₀₀ - g * h₁₀
  have hR₂prod : (f * dg - df * g) * (C * star f + D * star g) = 0 := by
    linear_combination f * h₁₀ - df * h₀₀
  have hR₁ :=
    (mul_eq_zero.mp hR₁prod).resolve_left hW
  have hR₂ :=
    (mul_eq_zero.mp hR₂prod).resolve_left hW
  have hS₁prod : (f * dg - df * g) * (A * star df + B * star dg) = 0 := by
    linear_combination dg * h₀₁ - g * h₁₁
  have hS₂prod : (f * dg - df * g) * (C * star df + D * star dg) = 0 := by
    linear_combination f * h₁₁ - df * h₀₁
  have hS₁ :=
    (mul_eq_zero.mp hS₁prod).resolve_left hW
  have hS₂ :=
    (mul_eq_zero.mp hS₂prod).resolve_left hW
  have hWstar := star_ne_zero.mpr hW
  have hAprod : star (f * dg - df * g) * A = 0 := by
    rw [star_sub, star_mul, star_mul]
    linear_combination star dg * hR₁ - star g * hS₁
  have hBprod : star (f * dg - df * g) * B = 0 := by
    rw [star_sub, star_mul, star_mul]
    linear_combination star f * hS₁ - star df * hR₁
  have hCprod : star (f * dg - df * g) * C = 0 := by
    rw [star_sub, star_mul, star_mul]
    linear_combination star dg * hR₂ - star g * hS₂
  have hDprod : star (f * dg - df * g) * D = 0 := by
    rw [star_sub, star_mul, star_mul]
    linear_combination star f * hS₂ - star df * hR₂
  grind

/-- For a Hermitian off-diagonal tensor, its value and first holomorphic Wirtinger derivative
already determine the two off-diagonal entries when the basis Wronskian is nonzero. -/
theorem hermitianOffDiagonal_eq_zero_of_value_and_z_derivative
    (f g df dg B C : ℂ) (hW : f * dg - df * g ≠ 0)
    (hHerm : C = star B)
    (h₀ : B * f * star g + C * g * star f = 0)
    (h₁ : B * df * star g + C * dg * star f = 0) :
    B = 0 ∧ C = 0 := by
  have hBgProd : (f * dg - df * g) * (B * star g) = 0 := by
    linear_combination dg * h₀ - g * h₁
  have hCfProd : (f * dg - df * g) * (C * star f) = 0 := by
    linear_combination f * h₁ - df * h₀
  by_cases hg : g = 0
  · have hf : f ≠ 0 := by
      intro hf
      apply hW
      rw [hf, hg]
      ring
    have hC := (mul_eq_zero.mp ((mul_eq_zero.mp hCfProd).resolve_left hW)).resolve_right (star_ne_zero.mpr hf)
    have hB : B = 0 := by
      trans star C
      · simpa using (congrArg star hHerm).symm
      simp [hC]
    exact ⟨hB, hC⟩
  · have hB := (mul_eq_zero.mp ((mul_eq_zero.mp hBgProd).resolve_left hW)).resolve_right (star_ne_zero.mpr hg)
    grind

end DOZZ.Proofs

section

/-! First Wirtinger derivatives and real `C²` regularity of a constant Hermitian tensor. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- A constant-coefficient sesquilinear tensor in two holomorphic functions. -/
def hermitianQuadraticTensor (f g : ℂ → ℂ) (A B C D : ℂ) : ℂ → ℂ :=
  fun z => A * f z * star (f z) + B * f z * star (g z) +
    C * g z * star (f z) + D * g z * star (g z)

/-- The `∂z` expression of a constant sesquilinear tensor. -/
def hermitianQuadraticTensorZ (f g : ℂ → ℂ) (A B C D : ℂ) : ℂ → ℂ :=
  fun z => A * deriv f z * star (f z) + B * deriv f z * star (g z) +
    C * deriv g z * star (f z) + D * deriv g z * star (g z)

private theorem function_add_apply (f g : ℂ → ℂ) :
    f + g = fun z => f z + g z := by
  funext z
  rfl

private theorem wirtingerZ_const_mul_star_term (k : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    wirtingerZ (fun w => k * f w * star (g w)) z =
      k * deriv f z * star (g z) := by
  have hKf : DifferentiableAt ℂ (k * f ·) z :=
    (differentiableAt_const k).mul hf
  have h := wirtingerZ_mul_star_of_differentiableAt hKf hg
  change _ = _
  rw [h, deriv_const_mul_field]
  ring

private theorem wirtingerBar_const_mul_star_term (k : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    wirtingerBar (fun w => k * f w * star (g w)) z =
      k * f z * star (deriv g z) := by
  have hKf : DifferentiableAt ℂ (k * f ·) z :=
    (differentiableAt_const k).mul hf
  have h := wirtingerBar_mul (hKf.restrictScalars ℝ)
    (hg.restrictScalars ℝ).star
  change _ = _
  rw [h, wirtingerBar_eq_zero_of_differentiableAt hKf]
  conv_lhs => lhs; rhs; equals star (deriv g z) =>
    apply wirtingerBar_eq_star_deriv_of_star_differentiableAt hg
    funext w
    simp
  ring

private theorem hermitianTensorTermDiffAt {k : ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ (fun w => k * f w * star (g w)) z := by
  fun_prop

/-- First `∂z` derivative of the constant Hermitian tensor. -/
theorem hermitianQuadraticTensor_wirtingerZ
    {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (A B C D : ℂ) {z : ℂ} (hz : z ∈ U) :
    wirtingerZ (hermitianQuadraticTensor f g A B C D) z =
      hermitianQuadraticTensorZ f g A B C D z := by
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  let t₁ : ℂ → ℂ := fun w => A * f w * star (f w)
  let t₂ : ℂ → ℂ := fun w => B * f w * star (g w)
  let t₃ : ℂ → ℂ := fun w => C * g w * star (f w)
  let t₄ : ℂ → ℂ := fun w => D * g w * star (g w)
  have h₁ := hermitianTensorTermDiffAt (k := A) hfAt hfAt
  have h₂ := hermitianTensorTermDiffAt (k := B) hfAt hgAt
  have h₃ := hermitianTensorTermDiffAt (k := C) hgAt hfAt
  have h₄ := hermitianTensorTermDiffAt (k := D) hgAt hgAt
  have hsum₂ : wirtingerZ (t₃ + t₄) z = wirtingerZ t₃ z + wirtingerZ t₄ z := wirtingerZ_add h₃ h₄
  trans wirtingerZ (t₁ + t₂) z + wirtingerZ (t₃ + t₄) z
  · conv_lhs => arg 1; equals (t₁ + t₂) + (t₃ + t₄) =>
      funext w
      simp [hermitianQuadraticTensor, t₁, t₂, t₃, t₄]; ring
    rw [function_add_apply]
    exact wirtingerZ_add (h₁.add h₂) (h₃.add h₄)
  conv_lhs => arg 1; equals wirtingerZ t₁ z + wirtingerZ t₂ z =>
    rw [function_add_apply]
    exact wirtingerZ_add h₁ h₂
  rw [hsum₂]
  rw [wirtingerZ_const_mul_star_term A hfAt hfAt,
    wirtingerZ_const_mul_star_term B hfAt hgAt,
    wirtingerZ_const_mul_star_term C hgAt hfAt,
    wirtingerZ_const_mul_star_term D hgAt hgAt]
  simp [hermitianQuadraticTensorZ]
  ring

/-- First `∂bar` derivative of the constant Hermitian tensor. -/
theorem hermitianQuadraticTensor_wirtingerBar
    {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (A B C D : ℂ) {z : ℂ} (hz : z ∈ U) :
    wirtingerBar (hermitianQuadraticTensor f g A B C D) z =
      A * f z * star (deriv f z) + B * f z * star (deriv g z) +
      C * g z * star (deriv f z) + D * g z * star (deriv g z) := by
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  let t₁ : ℂ → ℂ := fun w => A * f w * star (f w)
  let t₂ : ℂ → ℂ := fun w => B * f w * star (g w)
  let t₃ : ℂ → ℂ := fun w => C * g w * star (f w)
  let t₄ : ℂ → ℂ := fun w => D * g w * star (g w)
  have h₁ := hermitianTensorTermDiffAt (k := A) hfAt hfAt
  have h₂ := hermitianTensorTermDiffAt (k := B) hfAt hgAt
  have h₃ := hermitianTensorTermDiffAt (k := C) hgAt hfAt
  have h₄ := hermitianTensorTermDiffAt (k := D) hgAt hgAt
  have hsum₂ : wirtingerBar (t₃ + t₄) z = wirtingerBar t₃ z + wirtingerBar t₄ z := wirtingerBar_add h₃ h₄
  trans wirtingerBar (t₁ + t₂) z + wirtingerBar (t₃ + t₄) z
  · conv_lhs => arg 1; equals (t₁ + t₂) + (t₃ + t₄) =>
      funext w
      simp [hermitianQuadraticTensor, t₁, t₂, t₃, t₄]; ring
    rw [function_add_apply]
    exact wirtingerBar_add (h₁.add h₂) (h₃.add h₄)
  conv_lhs => arg 1; equals wirtingerBar t₁ z + wirtingerBar t₂ z =>
    rw [function_add_apply]
    exact wirtingerBar_add h₁ h₂
  rw [hsum₂]
  rw [wirtingerBar_const_mul_star_term A hfAt hfAt,
    wirtingerBar_const_mul_star_term B hfAt hgAt,
    wirtingerBar_const_mul_star_term C hgAt hfAt,
    wirtingerBar_const_mul_star_term D hgAt hgAt]
  ring

/-- A constant Hermitian tensor is twice continuously real-differentiable wherever its two
holomorphic factors are analytic. -/
theorem hermitianQuadraticTensor_contDiffAt_two
    {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (A B C D : ℂ) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 2 (hermitianQuadraticTensor f g A B C D) z := by
  have hfAt : ContDiffAt ℝ 2 f z := (hf z hz).contDiffAt.restrict_scalars ℝ
  have hgAt : ContDiffAt ℝ 2 g z := (hg z hz).contDiffAt.restrict_scalars ℝ
  have hstarF : ContDiffAt ℝ 2 (fun w => star (f w)) z := by
    exact Complex.conjCLE.contDiff.contDiffAt.comp z hfAt
  have hstarG : ContDiffAt ℝ 2 (fun w => star (g w)) z := by
    exact Complex.conjCLE.contDiff.contDiffAt.comp z hgAt
  unfold hermitianQuadraticTensor
  fun_prop

end DOZZ.Proofs

end

section

/-! The mixed Wirtinger jet of a constant Hermitian tensor. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

private theorem wirtingerBar_deriv_term
    {f g : ℂ → ℂ}
    {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (k : ℂ) {z : ℂ} (hz : z ∈ U) :
    wirtingerBar (fun w => k * deriv f w * star (g w)) z =
      k * deriv f z * star (deriv g z) := by
  have hgAt := (hg z hz).differentiableAt
  have hp : DifferentiableAt ℂ (k * deriv f ·) z :=
    (differentiableAt_const k).mul (hf.deriv z hz).differentiableAt
  have hgStar : DifferentiableAt ℝ (fun w => star (g w)) z :=
    (Complex.differentiable_conj.differentiableAt).comp z
      (hgAt.restrictScalars ℝ)
  have hbar := wirtingerBar_mul (hp.restrictScalars ℝ) hgStar
  rw [hbar, wirtingerBar_eq_zero_of_differentiableAt hp]
  conv_lhs => lhs; rhs; unfold wirtingerBar; rw [show (fun w => star (star (g w))) = g by
    funext w
    simp,
    wirtingerZ_eq_deriv_of_differentiableAt hgAt]
  ring

private theorem hermitianTensorZ_termDiffAt
    {f g : ℂ → ℂ}
    {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (k : ℂ) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (fun w => k * deriv f w * star (g w)) z := (((differentiableAt_const k).mul
      (hf.deriv z hz).differentiableAt).restrictScalars ℝ).mul
    ((Complex.differentiable_conj.differentiableAt).comp z
      ((hg z hz).differentiableAt.restrictScalars ℝ))

/-- The mixed conjugate Wirtinger derivative of a Hermitian tensor differentiates both
holomorphic factors. -/
theorem hermitianQuadraticTensor_mixed
    {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (A B C D : ℂ) {z : ℂ} (hz : z ∈ U) :
    wirtingerBar (wirtingerZ (hermitianQuadraticTensor f g A B C D)) z =
      A * deriv f z * star (deriv f z) + B * deriv f z * star (deriv g z) +
        C * deriv g z * star (deriv f z) + D * deriv g z * star (deriv g z) := by
  let t₁ : ℂ → ℂ := fun w => A * deriv f w * star (f w)
  let t₂ : ℂ → ℂ := fun w => B * deriv f w * star (g w)
  let t₃ : ℂ → ℂ := fun w => C * deriv g w * star (f w)
  let t₄ : ℂ → ℂ := fun w => D * deriv g w * star (g w)
  have hZdiff := differentiableAt_wirtingerZ_of_contDiffAt_two (hermitianQuadraticTensor_contDiffAt_two hf hg A B C D hz)
  have hfirstNear : (wirtingerZ (hermitianQuadraticTensor f g A B C D)) =ᶠ[𝓝 z]
      hermitianQuadraticTensorZ f g A B C D := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hermitianQuadraticTensor_wirtingerZ hf hg A B C D hw
  have hbar := wirtingerBar_congr_of_eventuallyEq hZdiff (hZdiff.congr_of_eventuallyEq hfirstNear.symm) hfirstNear
  have hterm₁ := wirtingerBar_deriv_term hf hf A hz
  have hterm₂ := wirtingerBar_deriv_term hf hg B hz
  have hterm₃ := wirtingerBar_deriv_term hg hf C hz
  have hterm₄ := wirtingerBar_deriv_term hg hg D hz
  have hsum₁ : wirtingerBar (t₁ + t₂) z = wirtingerBar t₁ z + wirtingerBar t₂ z :=
    wirtingerBar_add (hermitianTensorZ_termDiffAt hf hf A hz)
      (hermitianTensorZ_termDiffAt hf hg B hz)
  have hsum₂ : wirtingerBar (t₃ + t₄) z = wirtingerBar t₃ z + wirtingerBar t₄ z :=
    wirtingerBar_add (hermitianTensorZ_termDiffAt hg hf C hz)
      (hermitianTensorZ_termDiffAt hg hg D hz)
  rw [hbar]
  conv_lhs => arg 1; equals (t₁ + t₂) + (t₃ + t₄) =>
    funext w
    simp [hermitianQuadraticTensorZ, t₁, t₂, t₃, t₄]
    ring
  refine Eq.trans (wirtingerBar_add
    ((hermitianTensorZ_termDiffAt hf hf A hz).add
      (hermitianTensorZ_termDiffAt hf hg B hz))
    ((hermitianTensorZ_termDiffAt hg hf C hz).add
      (hermitianTensorZ_termDiffAt hg hg D hz))) ?_
  rw [hsum₁, hsum₂]
  grind

/-- Equality of Hermitian tensors on an open set determines all four coefficients whenever the
analytic basis has nonzero Wronskian. The value, both first Wirtinger derivatives, and the mixed
jet recover the coefficient matrix. -/
theorem hermitianTensor_coefficients_eq_of_eqOn
    {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (A B C D A' B' C' D' : ℂ) {z : ℂ} (hz : z ∈ U)
    (hW : f z * deriv g z - deriv f z * g z ≠ 0)
    (hEq : ∀ w ∈ U,
      hermitianQuadraticTensor f g A B C D w =
        hermitianQuadraticTensor f g A' B' C' D' w) :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  let Q₁ := hermitianQuadraticTensor f g A B C D
  let Q₂ := hermitianQuadraticTensor f g A' B' C' D'
  have hQ₁At := hermitianQuadraticTensor_contDiffAt_two hf hg A B C D hz
  have hQ₂At := hermitianQuadraticTensor_contDiffAt_two hf hg A' B' C' D' hz
  have hnear : Q₁ =ᶠ[𝓝 z] Q₂ := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hEq w hw
  have hQ₁diff := hQ₁At.differentiableAt (by norm_num)
  have hQ₂diff := hQ₂At.differentiableAt (by norm_num)
  have hZeq := wirtingerZ_congr_of_eventuallyEq hQ₁diff hQ₂diff hnear
  have hbareq := wirtingerBar_congr_of_eventuallyEq hQ₁diff hQ₂diff hnear
  have hZ₁diff := differentiableAt_wirtingerZ_of_contDiffAt_two hQ₁At
  have hZ₂diff := differentiableAt_wirtingerZ_of_contDiffAt_two hQ₂At
  have hZnear : (wirtingerZ Q₁) =ᶠ[𝓝 z]
      (wirtingerZ Q₂) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hQ₁diffW := (hermitianQuadraticTensor_contDiffAt_two hf hg A B C D hw).differentiableAt (by norm_num)
    have hQ₂diffW := (hermitianQuadraticTensor_contDiffAt_two hf hg A' B' C' D' hw).differentiableAt (by norm_num)
    apply wirtingerZ_congr_of_eventuallyEq hQ₁diffW hQ₂diffW
    filter_upwards [hU.mem_nhds hw] with v hv
    exact hEq v hv
  have h₁₀raw := hZeq
  rw [hermitianQuadraticTensor_wirtingerZ hf hg A B C D hz,
    hermitianQuadraticTensor_wirtingerZ hf hg A' B' C' D' hz] at h₁₀raw
  have h₀₁raw := hbareq
  rw [hermitianQuadraticTensor_wirtingerBar hf hg A B C D hz,
    hermitianQuadraticTensor_wirtingerBar hf hg A' B' C' D' hz] at h₀₁raw
  have h₀₁ :
      (A - A') * f z * star (deriv f z) + (B - B') * f z * star (deriv g z) +
        (C - C') * g z * star (deriv f z) + (D - D') * g z * star (deriv g z) = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr h₀₁raw)
    ring
  have h₁₁raw := wirtingerBar_congr_of_eventuallyEq hZ₁diff hZ₂diff hZnear
  rw [hermitianQuadraticTensor_mixed hU hf hg A B C D hz,
    hermitianQuadraticTensor_mixed hU hf hg A' B' C' D' hz] at h₁₁raw
  have h₁₁ :
      (A - A') * deriv f z * star (deriv f z) +
        (B - B') * deriv f z * star (deriv g z) +
        (C - C') * deriv g z * star (deriv f z) +
        (D - D') * deriv g z * star (deriv g z) = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr h₁₁raw)
    ring
  have hcoeff := hermitianTensor_coefficients_eq_of_wirtinger_jet
    _ _ _ _
    _ _ _ _ hW (by
      refine Eq.trans ?_ (sub_eq_zero.mpr (hEq z hz))
      dsimp [Q₁, Q₂, hermitianQuadraticTensor]; ring) (by
      refine Eq.trans ?_ (sub_eq_zero.mpr h₁₀raw)
      simp [hermitianQuadraticTensorZ]
      ring) h₀₁ h₁₁
  grind

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open scoped ComplexConjugate

/-! Explicit principal-log transitions across the negative real cut. -/

/-- The principal power changes by its positive-side monodromy factor in the upper half-plane. -/
theorem complexCpow_eq_exp_log_neg_phase_upper {z r : ℂ} (hz : 0 < z.im) :
      z ^ r = Complex.exp (Complex.log (-z) * r) *
      Complex.exp (Real.pi * Complex.I * r) := by
  rw [Complex.cpow_def_of_ne_zero (by
    intro h
    rw [h] at hz
    simp at hz) r, show Complex.log z = Complex.log (-z) + Real.pi * Complex.I by
        apply Complex.ext
        · simp [Complex.log_re]
        · simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, zero_mul, mul_one]
          rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
          norm_num,
    add_mul, Complex.exp_add]

/-- The principal power changes by its negative-side monodromy factor in the lower half-plane. -/
theorem complexCpow_eq_exp_log_neg_phase_lower {z r : ℂ} (hz : z.im < 0) :
      z ^ r = Complex.exp (Complex.log (-z) * r) *
      Complex.exp (-Real.pi * Complex.I * r) := by
  rw [Complex.cpow_def_of_ne_zero (by
    intro h
    rw [h] at hz
    simp at hz) r, show Complex.log z = Complex.log (-z) - Real.pi * Complex.I by
        apply Complex.ext
        · simp [Complex.log_re]
        · simp only [Complex.log_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, zero_mul, mul_one]
          rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
          norm_num,
    sub_mul, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  ring_nf

end DOZZ.Proofs

namespace DOZZ.Proofs

/-! The local monodromy invariance step in the real-solution classification. -/

/-- A nonintegral real exponent has nontrivial monodromy around a puncture. -/
theorem realMonodromyPhase_ne_one_of_not_int (t : ℝ)
    (ht : ∀ n : ℤ, t ≠ n) :
    Complex.exp ((2 * Real.pi * Complex.I) * t) ≠ 1 := by
  intro hphase
  rw [Complex.exp_eq_one_iff] at hphase
  obtain ⟨n, hn⟩ := hphase
  have hbase : (2 * Real.pi * Complex.I) ≠ 0 := by
    norm_num
  have harg :
      (2 * Real.pi * Complex.I) * t =
        (2 * Real.pi * Complex.I) * n := by
    grind
  exact ht n (by exact_mod_cast mul_left_cancel₀ hbase harg)

/-! Algebraic change of basis for real diagonal Hermitian forms. -/

/-- A weighted real diagonal form remains diagonal under a real connection matrix whenever its
weighted off-diagonal coefficient vanishes. This version does not normalize either diagonal
weight, so it also covers zero weights. -/
theorem real_diagonal_normSq_connection_change
    (α δ u v w x : ℝ) (f g : ℂ)
    (hcross : α * u * v + δ * w * x = 0) :
    α * Complex.normSq (u * f + v * g) +
        δ * Complex.normSq (w * f + x * g) =
      (α * u ^ 2 + δ * w ^ 2) * Complex.normSq f +
        (α * v ^ 2 + δ * x ^ 2) * Complex.normSq g := by
  have hcrossUV :
      (u * f * star (v * g)).re =
        (u * v) * (f * (starRingEnd ℂ) g).re := by
    trans ((u * v : ℝ) * (f * star g)).re
    · conv_lhs => arg 1; arg 2; equals v * star g => simp
      apply congrArg Complex.re
      push_cast
      ring
    exact Complex.re_ofReal_mul _ _
  have hcrossWX :
      (w * f * star (x * g)).re =
        (w * x) * (f * (starRingEnd ℂ) g).re := by
    trans ((w * x : ℝ) * (f * star g)).re
    · conv_lhs => arg 1; arg 2; equals x * star g => simp
      apply congrArg Complex.re
      push_cast
      ring
    exact Complex.re_ofReal_mul _ _
  rw [Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  simp only [Complex.star_def] at hcrossUV hcrossWX
  rw [hcrossUV, hcrossWX]
  linear_combination 2 * (f * (starRingEnd ℂ) g).re * hcross

end DOZZ.Proofs

namespace DOZZ.Proofs

open Complex

/-! The determinant of the corrected Gauss connection matrix. -/

private lemma invGamma_reflection_pair (z : ℂ) :
    (Complex.Gamma z)⁻¹ * (Complex.Gamma (1 - z))⁻¹ =
      Complex.sin (Real.pi * z) / Real.pi := by
  by_cases hz : z ∈ Complex.integerComplement
  · have hsin := sin_pi_mul_ne_zero hz
    have hΓz : Complex.Gamma z ≠ 0 := by
      apply Complex.Gamma_ne_zero
      intro m hm
      apply (Complex.mem_integerComplement_iff.mp hz)
      exact ⟨-m, by exact_mod_cast hm.symm⟩
    have hΓ1z : Complex.Gamma (1 - z) ≠ 0 := by
      apply Complex.Gamma_ne_zero
      intro m hm
      apply (Complex.mem_integerComplement_iff.mp hz)
      refine ⟨m + 1, ?_⟩
      have hz' : z = 1 + m := by linear_combination -hm
      refine Eq.trans ?_ hz'.symm
      push_cast; ring
    trans (Complex.Gamma (1 - z))⁻¹ * (Complex.Gamma z)⁻¹
    · ac_rfl
    trans (Complex.Gamma z * Complex.Gamma (1 - z))⁻¹
    · ring
    simp [Complex.Gamma_mul_Gamma_one_sub]
  · have hzint : ∃ n : ℤ, n = z := by
      by_contra hn
      exact hz ((Complex.mem_integerComplement_iff).2 hn)
    obtain ⟨n, hn⟩ := hzint
    have hsin := Complex.sin_int_mul_pi n
    rw [← mul_comm, hn] at hsin
    have hcases : (∃ m : ℕ, n = -m) ∨
        (∃ m : ℕ, 1 - n = -m) := by
      by_cases hn0 : n ≤ 0
      · left
        refine ⟨(-n).toNat, ?_⟩
        omega
      · right
        refine ⟨(n - 1).toNat, ?_⟩
        omega
    rcases hcases with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hz' : z = -m := by
        refine Eq.trans hn.symm ?_
        exact_mod_cast hm
      simp [Eq.symm hz' ▸ Gamma_neg_nat_eq_zero m, hsin]
    · have h1z : 1 - z = -m := by
        rw [← hn]
        exact_mod_cast hm
      simp [Eq.symm h1z ▸ Gamma_neg_nat_eq_zero m, hsin]

private lemma gauss_connection_sine_identity (a b c : ℂ) :
    Complex.sin (Real.pi * (c - a)) * Complex.sin (Real.pi * (c - b)) -
        Complex.sin (Real.pi * a) * Complex.sin (Real.pi * b) =
      Complex.sin (Real.pi * c) * Complex.sin (Real.pi * (c - a - b)) := by
  set x : ℂ := Real.pi * c
  set y : ℂ := Real.pi * a
  set z : ℂ := Real.pi * b
  conv_lhs => lhs; lhs; rhs; ring
  conv_lhs => lhs; rhs; rhs; ring
  conv_rhs => rhs; rhs; equals x - (y + z) => ring
  rw [Complex.sin_sub, Complex.sin_sub, Complex.sin_sub, Complex.sin_add, Complex.cos_add]
  linear_combination (Complex.sin_sq_add_cos_sq x) * Complex.sin y * Complex.sin z

/-- Determinant `det M = (c-1)/δ` of the connection matrix of `gauss_connection_minus/plus`,
corrected as in erratum K1 (see docs/ERRATA-AND-DEVIATIONS.md). Reciprocal Gamma is entire. -/
theorem gauss_connection_det (a b c : ℂ)
    (hc : ∀ n : ℤ, c ≠ n) (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    (Complex.Gamma c * Complex.Gamma (c - a - b) *
        (Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹) *
      (Complex.Gamma (2 - c) * Complex.Gamma (a + b - c) *
        (Complex.Gamma (a - c + 1))⁻¹ * (Complex.Gamma (b - c + 1))⁻¹) -
      (Complex.Gamma c * Complex.Gamma (a + b - c) *
        (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) *
      (Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) *
        (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹) =
    (c - 1) / (c - a - b) := by
  let δ : ℂ := c - a - b
  have hcInt : c ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    exact hc n hn.symm
  have hδInt : δ ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    apply hδ n
    exact hn.symm
  have hsC : Complex.sin (Real.pi * c) ≠ 0 := sin_pi_mul_ne_zero hcInt
  have hsδ := sin_pi_mul_ne_zero hδInt
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hδ0 : δ ≠ 0 := by
    intro hz
    apply hδ 0
    simpa [δ] using hz
  have hc1 : c ≠ 1 := by simpa using hc 1
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hΓc : Complex.Gamma c * Complex.Gamma (2 - c) =
      (1 - c) * (Real.pi / Complex.sin (Real.pi * c)) := by
    rw [show 2 - c = (1 - c) + 1 by ring, Complex.Gamma_add_one (1 - c) h1c,
      ← Complex.Gamma_mul_Gamma_one_sub]
    ring
  have hΓδ : Complex.Gamma δ * Complex.Gamma (-δ) =
      -((Real.pi / Complex.sin (Real.pi * δ)) / δ) := by
    trans (Complex.Gamma δ * Complex.Gamma (1 - δ)) / (-δ)
    · rw [show 1 - δ = (-δ) + 1 by ring, Complex.Gamma_add_one (-δ) (neg_ne_zero.mpr hδ0)]
      field_simp
    rw [Complex.Gamma_mul_Gamma_one_sub]
    ring_nf
  have hpairCA : (Complex.Gamma (c - a))⁻¹ *
        (Complex.Gamma (a - c + 1))⁻¹ = Complex.sin (Real.pi * (c - a)) / Real.pi := by
    conv_lhs => rhs; rhs; rhs; equals 1 - (c - a) => ring
    exact invGamma_reflection_pair _
  have hpairCB : (Complex.Gamma (c - b))⁻¹ *
        (Complex.Gamma (b - c + 1))⁻¹ = Complex.sin (Real.pi * (c - b)) / Real.pi := by
    conv_lhs => rhs; rhs; rhs; equals 1 - (c - b) => ring
    exact invGamma_reflection_pair _
  have hpairA := invGamma_reflection_pair a
  have hpairB := invGamma_reflection_pair b
  have hterm₂ :
      (Complex.Gamma c * Complex.Gamma (a + b - c) *
          (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) *
        (Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) *
          (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹) =
      ((1 - c) * (Real.pi / Complex.sin (Real.pi * c))) *
        (-((Real.pi / Complex.sin (Real.pi * δ)) / δ)) *
        (Complex.sin (Real.pi * a) / Real.pi) *
        (Complex.sin (Real.pi * b) / Real.pi) := by
    grind
  have htrig := gauss_connection_sine_identity a b c
  rw [show c - a - b = δ by rfl] at *
  conv_lhs => lhs; equals ((1 - c) * (Real.pi / Complex.sin (Real.pi * c))) *
    (-((Real.pi / Complex.sin (Real.pi * δ)) / δ)) *
    (Complex.sin (Real.pi * (c - a)) / Real.pi) *
    (Complex.sin (Real.pi * (c - b)) / Real.pi) =>
    grind
  rw [hterm₂]
  trans (c - 1) / δ *
    (Complex.sin (Real.pi * (c - a)) * Complex.sin (Real.pi * (c - b)) /
        (Complex.sin (Real.pi * c) * Complex.sin (Real.pi * δ)) -
      Complex.sin (Real.pi * a) * Complex.sin (Real.pi * b) /
        (Complex.sin (Real.pi * c) * Complex.sin (Real.pi * δ)))
  · grind
  conv_lhs => rhs; rw [← sub_div, htrig, div_self (mul_ne_zero hsC hsδ)]
  rw [mul_one]

end DOZZ.Proofs
