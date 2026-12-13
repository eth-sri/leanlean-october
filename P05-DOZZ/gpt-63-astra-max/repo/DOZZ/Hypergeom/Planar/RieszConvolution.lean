/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.Planar.TaylorTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory Metric Set
open scoped Topology

/-! Sharp integrability tests for products of two planar radial powers. -/

private theorem measurable_norm_rpow (s : ℝ) :
    Measurable (fun w : ℂ => ‖w‖ ^ s) := by
  fun_prop

private theorem measurable_rpow_of_nonneg {f : ℂ → ℝ} (hf : Measurable f)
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

private theorem continuousOn_norm_comp_rpow {s : Set ℂ} (f : ℂ → ℂ)
    (hf : Continuous f) (hs : ∀ u ∈ s, f u ≠ 0) (p : ℝ) :
    ContinuousOn (‖f ·‖ ^ p) s := (continuous_norm.comp hf).continuousOn.rpow_const fun u hu =>
    Or.inl (norm_ne_zero_iff.mpr (hs u hu))

private theorem integrableOn_mul_factor_iff {s : Set ℂ} (hs : MeasurableSet s)
    {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hnf : ∀ x, 0 ≤ f x) {c C : ℝ} (hc : 0 < c)
    (hlower : ∀ x ∈ s, c ≤ g x) (hupper : ∀ x ∈ s, g x ≤ C) :
    IntegrableOn (fun x => f x * g x) s volume ↔ IntegrableOn f s volume := by
  unfold MeasureTheory.IntegrableOn
  constructor
  · intro hfg
    apply (hfg.const_mul c⁻¹).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hnf x)]
    refine le_of_eq_of_le (b := c⁻¹ * (c * f x)) ?_ ?_
    · field_simp
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [mul_le_mul_of_nonneg_left (hlower x hx) (hnf x)]) (inv_nonneg.mpr hc.le)
  · intro hf
    apply (hf.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hs] with x hx
    change |f x * g x| ≤ C * f x
    rw [abs_of_nonneg (mul_nonneg (hnf x) (le_trans hc.le (hlower x hx)))]
    nlinarith [mul_le_mul_of_nonneg_left (hupper x hx) (hnf x)]

private theorem exists_rpow_interval_bounds {A B s : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, A ≤ x → x ≤ B → c ≤ x ^ s ∧ x ^ s ≤ C := by
  by_cases hs : 0 ≤ s
  · refine ⟨A ^ s, B ^ s, Real.rpow_pos_of_pos hA s,
      Real.rpow_pos_of_pos (lt_of_lt_of_le hA hAB) s, ?_⟩
    intro x hxA hxB
    exact ⟨Real.rpow_le_rpow hA.le hxA hs,
      Real.rpow_le_rpow (le_trans hA.le hxA) hxB hs⟩
  · have hs' := le_of_lt (lt_of_not_ge hs)
    refine ⟨B ^ s, A ^ s, Real.rpow_pos_of_pos (lt_of_lt_of_le hA hAB) s,
      Real.rpow_pos_of_pos hA s, ?_⟩
    intro x hxA hxB
    exact ⟨Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hA hxA) hxB hs',
      Real.rpow_le_rpow_of_nonpos hA hxA hs'⟩

private theorem norm_sub_bounds_on_ball_zero {z : ℂ} {R : ℝ}
    {u : ℂ} (hu : u ∈ ball 0 R) :
    ‖z‖ - R ≤ ‖u - z‖ ∧ ‖u - z‖ ≤ ‖z‖ + R := by
  have huR : ‖u‖ < R := by simpa using hu
  have htriangle := norm_add_le (z - u) u
  conv at htriangle => lhs; rhs; equals z => abel
  have hrev : ‖z‖ - ‖u‖ ≤ ‖z - u‖ := by linarith
  have heq : ‖z - u‖ = ‖u - z‖ := by rw [← norm_neg, neg_sub]
  constructor
  · linarith
  · refine le_of_eq_of_le (b := ‖u + (-z)‖) ?_ ?_
    · rfl
    trans ‖u‖ + ‖z‖
    · simpa using norm_add_le u (-z)
    nlinarith

private theorem norm_center_bounds_on_ball {z : ℂ} {R : ℝ} {u : ℂ}
    (hu : u ∈ ball z R) : ‖z‖ - R ≤ ‖u‖ ∧ ‖u‖ ≤ ‖z‖ + R := by
  have huR := hu
  simp [Metric.mem_ball, dist_eq_norm] at huR
  have hsum : u = z + (u - z) := by abel
  have htriangle := norm_add_le u (-(u - z))
  have htriangle' : ‖u - (u - z)‖ ≤ ‖u‖ + ‖u - z‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using htriangle
  conv at htriangle' => lhs; rhs; equals z => abel
  have hrev : ‖z‖ - ‖u - z‖ ≤ ‖u‖ := by linarith
  constructor
  · linarith
  · rw [congrArg norm hsum]
    refine le_trans (norm_add_le _ _) ?_
    linarith

private theorem norm_sub_ratio_bounds_on_tail {z : ℂ} {R : ℝ}
    (hz : 0 < ‖z‖) (hR : 2 * ‖z‖ ≤ R) {u : ℂ}
    (hu : u ∈ (ball 0 R)ᶜ) :
    (1 / 2) ≤ ‖u - z‖ / ‖u‖ ∧ ‖u - z‖ / ‖u‖ ≤ 3 / 2 := by
  have hnorm : R ≤ ‖u‖ := by
    apply le_of_not_gt
    intro h
    apply hu
    simpa [Metric.mem_ball, dist_zero_right] using h
  have hnormz : ‖z‖ ≤ ‖u‖ := by nlinarith
  have huPos := lt_of_lt_of_le hz hnormz
  have hsub : ‖u‖ - ‖z‖ ≤ ‖u - z‖ := by
    have htriangle := norm_add_le (u - z) z
    conv at htriangle => lhs; rhs; equals u => abel
    linarith
  have hadd : ‖u - z‖ ≤ ‖u‖ + ‖z‖ := by
    refine le_of_eq_of_le (b := ‖u + (-z)‖) ?_ ?_
    · rfl
    simpa using norm_add_le u (-z)
  constructor
  · apply (le_div_iff₀ huPos).2
    linarith
  · apply (div_le_iff₀ huPos).2
    linarith

private theorem integrableOn_two_point_rpow_tail_iff (a b : ℝ) (z : ℂ)
    (hz : z ≠ 0) :
    IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b)
      (ball 0 (2 * ‖z‖))ᶜ volume ↔ a + b < -2 := by
  have hzpos := norm_pos_iff.mpr hz
  let R := 2 * ‖z‖
  let q : ℂ → ℝ := fun u => ‖u - z‖ / ‖u‖
  have hqmeas : Measurable q := by fun_prop
  have hqnonneg : ∀ u, 0 ≤ q u := fun u => div_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    exists_rpow_interval_bounds (A := (1 / 2 : ℝ)) (B := (3 / 2 : ℝ)) (s := b)
      (by norm_num) (by norm_num)
  have hfactorBounds : ∀ u ∈ (ball 0 R)ᶜ,
      c ≤ q u ^ b ∧ q u ^ b ≤ C := by
    intro u hu
    rcases norm_sub_ratio_bounds_on_tail hzpos (by rfl) hu with ⟨hlo, hhi⟩
    exact hbounds _ hlo hhi
  have hEqOn : EqOn
      (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b)
      (fun u => ‖u‖ ^ (a + b) * q u ^ b) (ball 0 R)ᶜ := by
    intro u hu
    have hnorm : R ≤ ‖u‖ := by
      apply le_of_not_gt
      intro h
      apply hu
      simpa [Metric.mem_ball, dist_zero_right] using h
    have huPos := lt_of_lt_of_le hzpos (by linarith)
    change ‖u‖ ^ a * ‖u - z‖ ^ b = _ * _
    conv_lhs => arg 2; equals ‖u‖ ^ b * q u ^ b =>
      rw [← Real.mul_rpow (norm_nonneg _) (hqnonneg u)]
      dsimp [q]
      field_simp [ne_of_gt huPos]
    rw [Real.rpow_add huPos a b]
    ring
  rw [integrableOn_congr_fun hEqOn
    (MeasurableSet.compl Metric.isOpen_ball.measurableSet), integrableOn_mul_factor_iff
      (MeasurableSet.compl Metric.isOpen_ball.measurableSet)
      (measurable_norm_rpow (a + b)) (measurable_rpow_of_nonneg hqmeas hqnonneg b)
      (fun u => Real.rpow_nonneg (norm_nonneg u) (a + b)) hc
      (fun u hu => (hfactorBounds u hu).1) (fun u hu => (hfactorBounds u hu).2), integrableOn_norm_rpow_ball_compl_iff (a + b) R (by positivity)]

theorem integrableOn_two_point_rpow_ball_z_iff (a b : ℝ) (z : ℂ) (hz : z ≠ 0)
    (R : ℝ) (hR : 0 < R) (hRz : R < ‖z‖) :
    IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) (ball z R) volume ↔ -2 < b := by
  have integrableOn_norm_sub_rpow_ball_iff : IntegrableOn (‖· - z‖ ^ b) (ball z R) volume ↔ -2 < b := by
    let τ := (· + z)
    refine Iff.trans ?_ (integrableOn_norm_rpow_ball_iff b R hR)
    simpa [τ, Function.comp_def] using
      (MeasureTheory.measurePreserving_add_right volume z).integrableOn_image
        (Homeomorph.addRight z).measurableEmbedding (s := ball 0 R)
        (f := (‖· - z‖ ^ b))
  have hzpos := norm_pos_iff.mpr hz
  have hAB : ‖z‖ - R ≤ ‖z‖ + R := by linarith
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    exists_rpow_interval_bounds (s := a) (sub_pos.mpr hRz) hAB
  have hfactorBounds : ∀ u ∈ ball z R, c ≤ ‖u‖ ^ a ∧ ‖u‖ ^ a ≤ C := by
    intro u hu
    rcases norm_center_bounds_on_ball hu with ⟨hlo, hhi⟩
    exact hbounds ‖u‖ hlo hhi
  convert (integrableOn_mul_factor_iff (Metric.isOpen_ball.measurableSet)
    (by fun_prop) (measurable_norm_rpow a)
    (fun u => Real.rpow_nonneg (norm_nonneg (u - z)) b) hc
    (fun u hu => (hfactorBounds u hu).1) (fun u hu => (hfactorBounds u hu).2)).trans (integrableOn_norm_sub_rpow_ball_iff) using 2
  funext; ring

theorem integrableOn_two_point_rpow_iff (a b : ℝ) (z : ℂ) (hz : z ≠ 0) :
    Integrable (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) volume ↔
      -2 < a ∧ -2 < b ∧ a + b < -2 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let δ := ‖z‖ / 3
  let R := 2 * ‖z‖
  let s₀ := ball (0 : ℂ) δ
  let sz := ball z δ
  let sm := Metric.closedBall (0 : ℂ) R ∩ (s₀ ∪ sz)ᶜ
  let st := (ball (0 : ℂ) R)ᶜ
  have hδ : 0 < δ := by positivity
  have hδz : δ < ‖z‖ := by dsimp [δ]; linarith
  have hR : 0 < R := by positivity
  have h0 : IntegrableOn (fun u => ‖u‖ ^ a * ‖u - z‖ ^ b) (ball 0 δ) volume ↔ -2 < a := by
    have hzpos := norm_pos_iff.mpr hz
    have hAB : ‖z‖ - δ ≤ ‖z‖ + δ := by linarith
    obtain ⟨c, C, hc, hC, hbounds⟩ :=
      exists_rpow_interval_bounds (s := b) (sub_pos.mpr hδz) hAB
    have hfactorBounds : ∀ u ∈ ball 0 δ,
        c ≤ ‖u - z‖ ^ b ∧ ‖u - z‖ ^ b ≤ C := by
      intro u hu
      rcases norm_sub_bounds_on_ball_zero hu with ⟨hlo, hhi⟩
      exact hbounds _ hlo hhi
    rw [integrableOn_mul_factor_iff Metric.isOpen_ball.measurableSet
      (measurable_norm_rpow a) (by fun_prop)
      (fun u => Real.rpow_nonneg (norm_nonneg u) a) hc
      (fun u hu => (hfactorBounds u hu).1) (fun u hu => (hfactorBounds u hu).2), integrableOn_norm_rpow_ball_iff a δ hδ]
  have hzLocal := integrableOn_two_point_rpow_ball_z_iff a b z hz δ hδ hδz
  have htail := integrableOn_two_point_rpow_tail_iff a b z hz
  have htailR : IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b)
      (ball (0 : ℂ) R)ᶜ volume ↔ a + b < -2 := by
    assumption
  have hsmclosed : IsClosed sm := by
    exact Metric.isClosed_closedBall.inter <| isClosed_compl_iff.mpr
      (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hsmcompact : IsCompact sm :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hsmclosed (by
      intro u hu
      exact hu.1)
  have hsm_avoid_zero : ∀ u ∈ sm, u ≠ 0 := by
    intro u hu huz
    have hzero : (0 : ℂ) ∈ s₀ := by
      dsimp [s₀]
      simpa [Metric.mem_ball, dist_zero_right] using hδ
    have : u ∈ s₀ ∪ sz := by simpa [huz] using Or.inl hzero
    exact hu.2 this
  have hsm_avoid_z : ∀ u ∈ sm, u - z ≠ 0 := by
    intro u hu huz
    have huz' : u = z := sub_eq_zero.mp huz
    have hcenter : z ∈ sz := by
      dsimp [sz]
      simpa [Metric.mem_ball, dist_self] using hδ
    have : u ∈ s₀ ∪ sz := by simpa [huz'] using Or.inr hcenter
    exact hu.2 this
  have hcont₀ : ContinuousOn (fun u : ℂ => ‖u‖ ^ a) sm :=
    continuousOn_norm_comp_rpow (fun u => u) continuous_id hsm_avoid_zero a
  have hmiddle : IntegrableOn (fun u : ℂ => ‖u‖ ^ a * ‖u - z‖ ^ b) sm volume :=
    (hcont₀.mul (continuousOn_norm_comp_rpow (fun u => u - z) (continuous_id.sub continuous_const)
      hsm_avoid_z b)).integrableOn_compact hsmcompact
  have hcover : univ = s₀ ∪ (sz ∪ (sm ∪ st)) := by
    ext u
    simp only [mem_univ, mem_union, true_iff]
    by_cases htail' : u ∈ st
    · exact Or.inr (Or.inr (Or.inr htail'))
    · have huBall : u ∈ ball (0 : ℂ) R := by
        by_contra h
        exact htail' (by assumption)
      by_cases hu₀ : u ∈ s₀
      · exact Or.inl hu₀
      · by_cases huz' : u ∈ sz
        · exact Or.inr (Or.inl huz')
        · apply Or.inr (Or.inr (Or.inl ?_))
          refine ⟨?_, ?_⟩
          · simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt
              (by simpa using huBall)
          · grind
  rw [← integrableOn_univ, hcover, integrableOn_union, integrableOn_union,
    integrableOn_union]
  simp [s₀, sz, st, h0, hzLocal, hmiddle, htailR, and_left_comm, and_comm]

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! Gaussian and Laplace foundations for the positive planar Riesz convolution. -/

private theorem beta_tail_change_variables (x y : ℝ) :
    (∫ v : ℝ in Ioi 0, v ^ (x - 1) * (1 + v) ^ (-(x + y))) =
      ∫ t : ℝ in Ioc 0 1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  let f : ℝ → ℝ := fun v => v / (1 + v)
  have hInj : InjOn f (Ioi (0 : ℝ)) := by
    intro v hv w hw h
    have hvpos := mem_Ioi.mp hv
    have hwpos := mem_Ioi.mp hw
    have hv' : 1 + v ≠ 0 := by linarith
    have hw' : 1 + w ≠ 0 := by linarith
    nlinarith [((div_eq_div_iff hv' hw').mp (by assumption))]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f ((1 + v) ^ 2)⁻¹ (Ioi (0 : ℝ)) v := by
    intro v hv
    have hvpos := mem_Ioi.mp hv
    have hd : 0 < 1 + v := by linarith
    have hdiv := (hasDerivAt_id v).div (by
      convert (hasDerivAt_id v).const_add 1 using 1
      · simp) hd.ne'
    simpa only [f] using (HasDerivAt.hasDerivWithinAt (by
      convert hdiv using 1
      · rfl
      · simp))
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := f) (f' := fun v => ((1 + v) ^ 2)⁻¹)
    measurableSet_Ioi hderiv hInj (fun t : ℝ => t ^ (x - 1) * (1 - t) ^ (y - 1))
  conv at hchange => lhs; lhs; rhs; equals Ioo 0 1 =>
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' := mem_Ioi.mp hv
      have hden : 0 < 1 + v := by linarith
      constructor
      · exact div_pos hv' hden
      · rw [div_lt_one hden]
        linarith
    · rintro ⟨ht, ht1⟩
      refine ⟨t / (1 - t), div_pos ht (sub_pos.mpr ht1), ?_⟩
      dsimp [f]
      field_simp
      ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc] at hchange
  refine Eq.trans ?_ hchange.symm
  symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv0 : 0 < v := hv
  have hd : 0 < 1 + v := by linarith
  change _ *
      _ =
    v ^ (x - 1) * (1 + v) ^ (-(x + y))
  rw [show 1 - f v = 1 / (1 + v) by
    dsimp [f]
    field_simp
    ring,
    abs_of_pos (by positivity), ← Real.rpow_natCast (1 + v) 2]
  rw [Real.div_rpow hv0.le hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow,
    Real.rpow_neg hd.le]
  have hpowers : (1 + v) ^ (2 : ℝ) * (1 + v) ^ (x - 1) * (1 + v) ^ (y - 1) =
      (1 + v) ^ (x + y) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1
    ring
  grind

/-- The positive beta integral on the positive half-line. -/
theorem beta_tail_integral_gamma (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫ v : ℝ in Ioi 0, v ^ (x - 1) * (1 + v) ^ (-(x + y))) =
      Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  rw [beta_tail_change_variables]
  /- The positive real beta integral in terms of Euler's Gamma function. -/
  have hbetaC := Complex.betaIntegral_eq_Gamma_mul_div
    ((x : ℝ) : ℂ) ((y : ℝ) : ℂ) (hx) (hy)
  rw [betaIntegral_ofReal] at hbetaC
  apply Complex.ofReal_injective
  have hbetaC' := hbetaC
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at hbetaC'
  simpa using hbetaC'

private theorem lintegral_laplace_power (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (t ^ (a - 1) * Real.exp (-(x * t)))) =
      ENNReal.ofReal (Real.Gamma a * x ^ (-a)) := by
  have hInt : IntegrableOn (fun t => t ^ (a - 1) * Real.exp (-(x * t))) (Ioi 0) := by
    convert integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := a - 1) (by linarith) one_pos hx using 1
    ext t
    simp only [Real.rpow_one, neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp ht)) _)
      (Real.exp_nonneg _))]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx, one_div, Real.inv_rpow hx.le,
    Real.rpow_neg hx.le]
  ring

private theorem lintegral_laplace_power_mul (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (t ^ (a - 1) * Real.exp (-(r ^ 2 * t)))) =
      ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (r ^ (-2 * a)) := by
  rw [lintegral_laplace_power a (r ^ 2) ha (by positivity)]
  conv_lhs => arg 1; arg 2; equals r ^ (-2 * a) =>
    rw [congrArg (fun x : ℝ => x ^ (-a)) (Real.rpow_natCast r 2).symm]
    refine Eq.trans (Real.rpow_mul hr.le 2 _).symm ?_
    ring
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.Gamma a)]

private theorem lintegral_beta_tail (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫⁻ v : ℝ in Ioi 0, ENNReal.ofReal
      (v ^ (x - 1) * (1 + v) ^ (-(x + y)))) =
      ENNReal.ofReal (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)) := by
  have beta_tail_integrable : IntegrableOn (fun v : ℝ => v ^ (x - 1) * (1 + v) ^ (-(x + y))) (Ioi 0) := by
    by_contra hnot
    have hBeta := beta_tail_integral_gamma x y hx hy
    rw [integral_undef hnot] at hBeta
    have hpos : 0 < Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
      positivity
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (beta_tail_integrable) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp hv)) _)
      (Real.rpow_nonneg (by linarith [mem_Ioi.mp hv]) _)),
    beta_tail_integral_gamma x y hx hy]

private theorem lintegral_scale_Ioi (t : ℝ) (ht : 0 < t)
    (u : ℝ → ENNReal) :
    (∫⁻ s : ℝ in Ioi 0, u s) =
      ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal t * u (t * y) := by
  let f := (t * ·)
  have hmono : MonotoneOn f (Ioi 0) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left hxy ht.le
  have hderiv : ∀ y ∈ Ioi 0,
      HasDerivWithinAt f t (Ioi 0) y := by
    intro y hy
    have hfun : HasDerivAt f t y := by
      simpa using (hasDerivAt_id y).const_mul t
    exact hfun.hasDerivWithinAt
  have hchange := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi hderiv hmono u
  rw [show f '' Ioi 0 = Ioi 0 by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mul_pos ht hy
    · intro hs
      refine ⟨s / t, div_pos hs ht, ?_⟩
      dsimp [f]
      field_simp] at hchange
  assumption

private theorem laplace_parameter_scale_identity (a b R t y : ℝ)
    (ht : 0 < t) (hy : 0 < y) :
    t * (t ^ (a - 1) * (t * y) ^ (b - 1) / (t + t * y) *
    Real.exp (-((t * (t * y) / (t + t * y)) * R ^ (2 : ℝ)))) =
    (y ^ (b - 1) / (1 + y)) *
      (t ^ (a + b - 2) * Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t))) := by
  have hden : t + t * y = t * (1 + y) := by ring
  have hsum : t ^ (a - 1) * t ^ (b - 1) = t ^ (a + b - 2) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [Real.mul_rpow ht.le hy.le]
  grind

/-- Evaluation of the scale-ratio parameter integral produced by the positive Laplace kernels.
The substitution `s = t y` reduces it to one Gamma and one beta integral. -/
theorem laplace_scale_ratio_lintegral (a b R : ℝ) (ha' : a < 1)
    (hb' : b < 1) (hab : 1 < a + b) (hR : 0 < R) :
    (∫⁻ y : ℝ in Ioi 0,
        ENNReal.ofReal (y ^ (b - 1) / (1 + y)) *
        (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
          (t ^ (a + b - 2) * Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t))))) =
      ENNReal.ofReal (Real.Gamma (a + b - 1) * R ^ (-2 * (a + b - 1)) *
        (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
  let p := a + b - 1
  have hp : 0 < p := by linarith
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hscale : 0 < Real.Gamma p * R ^ (-2 * p) :=
    mul_pos (Real.Gamma_pos_of_pos hp) (Real.rpow_pos_of_pos hR _)
  calc
    (∫⁻ y : ℝ in Ioi 0,
        ENNReal.ofReal (y ^ (b - 1) / (1 + y)) *
        (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
          (t ^ (a + b - 2) * Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t))))) =
      ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal
        ((Real.Gamma p * R ^ (-2 * p)) *
          (y ^ ((1 - a) - 1) * (1 + y) ^ (-((1 - a) + (1 - b))))) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            have hypos := mem_Ioi.mp hy
            have hden : 0 < 1 + y := by linarith
            rw [show a + b - 2 = p - 1 by ring,
              lintegral_laplace_power p (R ^ (2 : ℝ) * y / (1 + y)) hp (by positivity)]
            have hfactor : (R ^ (2 : ℝ) * y / (1 + y)) ^ (-p) =
                R ^ (-2 * p) * y ^ (-p) * (1 + y) ^ p := by
              rw [Real.div_rpow (by positivity) hden.le,
                Real.mul_rpow (Real.rpow_nonneg hR.le _) hypos.le]
              conv_lhs => lhs; lhs; equals R ^ (-2 * p) =>
                refine Eq.trans (Real.rpow_mul hR.le 2 _).symm ?_
                ring
              rw [Real.rpow_neg hden.le]
              field_simp
            have hysum : y ^ (b - 1) * y ^ (-p) = y ^ ((1 - a) - 1) := by
              rw [← Real.rpow_add hypos]
              congr 1
              dsimp [p]
              ring_nf
            have hdenpow : (1 + y) ^ p / (1 + y) =
                (1 + y) ^ (-((1 - a) + (1 - b))) := by
              rw [← Real.rpow_sub_one hden.ne']
              congr 1
              dsimp [p]
              ring_nf
            have hreal : y ^ (b - 1) / (1 + y) *
                (Real.Gamma p * (R ^ (2 : ℝ) * y / (1 + y)) ^ (-p)) =
                (Real.Gamma p * R ^ (-2 * p)) *
                  (y ^ ((1 - a) - 1) * (1 + y) ^ (-((1 - a) + (1 - b)))) := by
              grind
            rw [← ENNReal.ofReal_mul
              (by positivity : 0 ≤ y ^ (b - 1) / (1 + y))]
            exact congrArg ENNReal.ofReal hreal
    _ = ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p)) *
        (∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal
          (y ^ ((1 - a) - 1) * (1 + y) ^ (-((1 - a) + (1 - b))))) := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            apply lintegral_congr_ae
            filter_upwards [] with y
            exact ENNReal.ofReal_mul (le_of_lt hscale)
    _ = ENNReal.ofReal (Real.Gamma p * R ^ (-2 * p) *
        (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
            rw [lintegral_beta_tail (1 - a) (1 - b) h1a h1b]
            conv_lhs => rhs; rhs; rhs; rhs; ring
            rw [← ENNReal.ofReal_mul (le_of_lt hscale)]
    _ = _ := by rfl

/-- The two positive Laplace parameters reduce to the scale-ratio integral. -/
theorem laplace_parameter_lintegral (a b R : ℝ) (ha' : a < 1)
    (hb' : b < 1) (hab : 1 < a + b) (hR : 0 < R) :
    (∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
      ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
        Real.exp (-((t * s / (t + s)) * R ^ (2 : ℝ))))) =
      ENNReal.ofReal (Real.Gamma (a + b - 1) * R ^ (-2 * (a + b - 1)) *
        (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
  let F : ℝ → ℝ → ENNReal := fun t s => ENNReal.ofReal
    (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
      Real.exp (-((t * s / (t + s)) * R ^ (2 : ℝ))))
  trans ∫⁻ t : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
    ENNReal.ofReal t * F t (t * y)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact lintegral_scale_Ioi t ht _
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine Eq.trans ?_ (laplace_scale_ratio_lintegral a b R ha' hb' hab hR)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hypos := mem_Ioi.mp hy
  calc
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal t * F t (t * y)) =
        ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (y ^ (b - 1) / (1 + y)) *
          ENNReal.ofReal (t ^ (a + b - 2) *
            Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t))) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have htpos := mem_Ioi.mp ht
          calc
            ENNReal.ofReal t * F t (t * y) =
                ENNReal.ofReal (t * (t ^ (a - 1) * (t * y) ^ (b - 1) /
                  (t + t * y) *
                    Real.exp (-((t * (t * y) / (t + t * y)) * R ^ (2 : ℝ))))) := by
                      rw [← ENNReal.ofReal_mul htpos.le]
            _ = ENNReal.ofReal (y ^ (b - 1) / (1 + y) *
                  (t ^ (a + b - 2) *
                    Real.exp (-((R ^ (2 : ℝ) * y / (1 + y)) * t)))) :=
                  congrArg ENNReal.ofReal (laplace_parameter_scale_identity a b R t y htpos hypos)
            _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
    _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]

/-- Translating a planar Gaussian does not change its integral. -/
theorem integral_real_gaussian_shift (a : ℝ) (ha : 0 < a) (w : ℂ) :
    ∫ u : ℂ, Real.exp (-a * ‖u - w‖ ^ 2) = Real.pi / a := by
  have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) ha
  simp [Complex.finrank_real_complex] at hgauss
  have hshift := (MeasureTheory.measurePreserving_add_right volume w).integral_comp
    (Homeomorph.addRight w).measurableEmbedding
    (fun u => Real.exp (-a * ‖u - w‖ ^ 2))
  refine Eq.trans ?_ hgauss
  symm
  simpa using hshift

/-- The convolution of two planar Gaussians, obtained by completing the square. -/
theorem integral_planar_gaussian_product (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (z : ℂ) :
    ∫ u : ℂ, Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2) =
      (Real.pi / (s + t)) * Real.exp (-(s * t / (s + t)) * ‖z‖ ^ 2) := by
  let q := s + t
  let c := t / q
  have hq : 0 < q := by linarith
  have hsq (u : ℂ) :
      s * ‖u‖ ^ 2 + t * ‖u - z‖ ^ 2 =
        q * ‖u - c • z‖ ^ 2 + (s * t / q) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hq)]
    dsimp [q, c]
    field_simp
    ring
  rw [← integral_real_gaussian_shift q hq (c • z), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with u
  trans Real.exp (-(s * ‖u‖ ^ 2 + t * ‖u - z‖ ^ 2))
  · rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← Real.exp_add]
  congr 1
  ring

private theorem lintegral_planar_gaussian_product (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (z : ℂ) :
    (∫⁻ u : ℂ, ENNReal.ofReal
      (Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / (s + t)) *
        Real.exp (-(s * t / (s + t)) * ‖z‖ ^ 2)) := by
  let q := s + t
  let c := t / q
  have hq : 0 < q := by linarith
  have hsq (u : ℂ) :
      s * ‖u‖ ^ 2 + t * ‖u - z‖ ^ 2 =
        q * ‖u - c • z‖ ^ 2 + (s * t / q) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hq)]
    dsimp [q, c]
    field_simp
    ring
  have hfun (u : ℂ) :
      Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2) =
        Real.exp (-q * ‖u - c • z‖ ^ 2) *
          Real.exp (-(s * t / q) * ‖z‖ ^ 2) := by
    trans Real.exp (-(s * ‖u‖ ^ 2 + t * ‖u - z‖ ^ 2))
    · rw [← Real.exp_add]
      congr 1
      ring
    rw [hsq, ← Real.exp_add]
    congr 1
    ring
  have hbaseC : Integrable (fun u : ℂ => Complex.exp (-q * ‖u‖ ^ 2)) := by
    simpa [Complex.ofReal_exp] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (by simp [hq]) 0 0)
  have hbase : Integrable (fun u : ℂ => Real.exp (-q * ‖u‖ ^ 2)) := by
    apply hbaseC.re.congr
    filter_upwards [] with u
    conv_lhs => arg 2; arg 1; equals (-(q * ‖u‖ ^ 2) : ℝ) => push_cast; ring
    conv_rhs => arg 1; equals -(q * ‖u‖ ^ 2) => ring
    exact Complex.exp_ofReal_re _
  have hprod : Integrable (fun u =>
      Real.exp (-s * ‖u‖ ^ 2) * Real.exp (-t * ‖u - z‖ ^ 2)) := by
    apply ((hbase.comp_add_left (-(c • z))).const_mul (Real.exp (-(s * t / q) * ‖z‖ ^ 2))).congr
    filter_upwards [] with u
    refine Eq.trans ?_ (hfun u).symm
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hprod (by
    filter_upwards [] with u
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))),
    integral_planar_gaussian_product s t hs ht z]

private theorem lintegral_laplace_gaussian_product (c t s : ℝ)
    (ht : 0 < t) (hs : 0 < s) (z : ℂ) :
    (∫⁻ u : ℂ, ENNReal.ofReal c * ENNReal.ofReal
      (Real.exp (-(‖u‖ ^ 2 * t)) * Real.exp (-(‖u - z‖ ^ 2 * s)))) =
      ENNReal.ofReal c * ENNReal.ofReal
        ((Real.pi / (t + s)) * Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2)) := by
  rw [lintegral_const_mul _ (by fun_prop)]
  conv_lhs => arg 2; equals (∫⁻ u : ℂ, ENNReal.ofReal
    (Real.exp (-t * ‖u‖ ^ 2) * Real.exp (-s * ‖u - z‖ ^ 2))) =>
    apply lintegral_congr_ae
    filter_upwards [] with u
    apply congrArg ENNReal.ofReal
    congr 1
    · ring_nf
    · ring_nf
  rw [lintegral_planar_gaussian_product t s ht hs z]

private theorem positive_riesz_lintegral_scaled (a b : ℝ) (z : ℂ)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hab : 1 < a + b) (hz : z ≠ 0) :
    (ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (Real.Gamma b)) *
        (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal
        (Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
          (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))) := by
  let A : ℂ → ℝ → ENNReal := fun u t => ENNReal.ofReal
    (t ^ (a - 1) * Real.exp (-(‖u‖ ^ 2 * t)))
  let B : ℂ → ℝ → ENNReal := fun u s => ENNReal.ofReal
    (s ^ (b - 1) * Real.exp (-(‖u - z‖ ^ 2 * s)))
  let F : ℂ → ℝ → ℝ → ENNReal := fun u t s => A u t * B u s
  let C := ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (Real.Gamma b)
  let T := Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
    (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hFactor (u : ℂ) (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
      F u t s = ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1)) *
        ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2 * t)) *
          Real.exp (-(‖u - z‖ ^ 2 * s))) := by
    dsimp [F, A, B]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg
          (Real.rpow_nonneg (le_of_lt ht) _) (Real.rpow_nonneg (le_of_lt hs) _))]
    ring
  have hgauss := (calc
      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
            ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1)) *
              ENNReal.ofReal ((Real.pi / (t + s)) *
                Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2)) := by
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              refine Eq.trans ?_ (lintegral_laplace_gaussian_product
                _ t s (mem_Ioi.mp ht) (mem_Ioi.mp hs) z)
              apply lintegral_congr_ae
              filter_upwards [] with u
              exact hFactor u t s (mem_Ioi.mp ht) (mem_Ioi.mp hs)
      _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
            ENNReal.ofReal Real.pi * ENNReal.ofReal
              (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                Real.exp (-((t * s / (t + s)) * ‖z‖ ^ (2 : ℝ)))) := by
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              apply lintegral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              have hnorm :=
                (Real.rpow_natCast ‖z‖ 2).symm
              trans ENNReal.ofReal
                ((t ^ (a - 1) * s ^ (b - 1)) *
                  ((Real.pi / (t + s)) * Real.exp (-(t * s / (t + s)) * ‖z‖ ^ 2)))
              · rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp ht)) _) (Real.rpow_nonneg (le_of_lt (mem_Ioi.mp hs)) _))]
              trans ENNReal.ofReal
                (Real.pi * (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                  Real.exp (-((t * s / (t + s)) * ‖z‖ ^ 2))))
              · ring
              simp [← ENNReal.ofReal_mul Real.pi_pos.le]
      _ = ENNReal.ofReal Real.pi *
            (∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
              ENNReal.ofReal (t ^ (a - 1) * s ^ (b - 1) / (t + s) *
                Real.exp (-((t * s / (t + s)) * ‖z‖ ^ (2 : ℝ))))) := by
                    rw [← lintegral_const_mul _ (by fun_prop)]
                    apply lintegral_congr_ae
                    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                    rw [lintegral_const_mul _ (by fun_prop)]
    )
  calc
    _ = ∫⁻ u : ℂ, C *
        ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b)) := by
          symm
          rw [lintegral_const_mul C (by fun_prop)]
    _ = ∫⁻ u : ℂ, ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, F u t s := by
          apply lintegral_congr_ae
          filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume z] with u hu0 huz
          refine Eq.trans ?_ (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).symm
          simp [A, B, lintegral_laplace_power_mul a ‖u‖ ha (norm_pos_iff.mpr hu0), lintegral_laplace_power_mul b ‖u - z‖ hb
            (norm_pos_iff.mpr (sub_ne_zero.mpr huz))]
          simp [C, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg u) _)]
          ring
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0, ∫⁻ u : ℂ, F u t s := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = ENNReal.ofReal Real.pi * ENNReal.ofReal T := by
          rw [hgauss, laplace_parameter_lintegral a b ‖z‖ ha' hb' hab (norm_pos_iff.mpr hz)]

private theorem positive_riesz_lintegral_formula (a b : ℝ) (z : ℂ)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hab : 1 < a + b) (hz : z ≠ 0) :
    (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))) =
      ENNReal.ofReal (Real.pi *
        (Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
          (Real.Gamma (1 - a) * Real.Gamma (1 - b) /
            (Real.Gamma a * Real.Gamma b * Real.Gamma (2 - a - b))))) := by
  let C := ENNReal.ofReal (Real.Gamma a) * ENNReal.ofReal (Real.Gamma b)
  let T := Real.Gamma (a + b - 1) * ‖z‖ ^ (-2 * (a + b - 1)) *
    (Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - a - b))
  have hCpos := mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)
  have hC0 : C ≠ 0 := by
    apply mul_ne_zero
    · positivity
    · positivity
  have hquot :
      (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))) =
        ENNReal.ofReal (Real.pi * T / (Real.Gamma a * Real.Gamma b)) := by
    apply (ENNReal.mul_left_inj hC0 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp
    calc
      _ = C * (∫⁻ u : ℂ,
          ENNReal.ofReal (‖u‖ ^ (-2 * a) * ‖u - z‖ ^ (-2 * b))) := by
            ac_rfl
      _ = ENNReal.ofReal Real.pi * ENNReal.ofReal T := positive_riesz_lintegral_scaled a b z ha ha' hb hb' hab hz
      _ = ENNReal.ofReal (Real.pi * T / (Real.Gamma a * Real.Gamma b)) * C := by
            rw [show C = ENNReal.ofReal (Real.Gamma a * Real.Gamma b) by
              rw [ENNReal.ofReal_mul (by positivity)],
              ENNReal.ofReal_div_of_pos hCpos, ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hCpos)
              ENNReal.ofReal_ne_top,
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi)]
  grind

/-- The positive planar Riesz kernel is integrable exactly in the range needed below. -/
theorem positive_riesz_convolution_integrable (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (z : ℂ) (hz : z ≠ 0) :
    Integrable (fun u => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) volume := by
  rw [integrableOn_two_point_rpow_iff (-β) (k - 2) z hz]
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Positive Riesz convolution on the plane, evaluated by Laplace, Gaussian, and beta integrals.
The variables are the source exponents: `|u|^(-β) |u-z|^(k-2)`. -/
theorem positive_riesz_convolution_integral (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (z : ℂ) (hz : z ≠ 0) :
    (∫ u : ℂ, ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) =
      Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
        Real.Gamma ((β - k) / 2) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (1 + (k - β) / 2))) * ‖z‖ ^ (k - β) := by
  have hInt := positive_riesz_convolution_integrable k β hk hβ hβ₂ z hz
  have hnonneg : 0 ≤ᵐ[volume]
      (fun u => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)) := by
    filter_upwards [] with u
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have ha : 0 < β / 2 := by linarith
  have ha' : β / 2 < 1 := by linarith
  have hb : 0 < 1 - k / 2 := by linarith
  have hb' : 1 - k / 2 < 1 := by linarith
  have hab : 1 < β / 2 + (1 - k / 2) := by linarith
  have hlin := positive_riesz_lintegral_formula _ _ z
    ha ha' hb hb' hab hz
  have h1 : 0 < 1 - β / 2 := by linarith
  have h2 : 0 < k / 2 := by linarith
  have h3 : 0 < (β - k) / 2 := by linarith
  have h4 : 0 < β / 2 := by linarith
  have h5 : 0 < 1 - k / 2 := by linarith
  have h6 : 0 < 1 + (k - β) / 2 := by linarith
  have hnum : 0 < Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
      Real.Gamma ((β - k) / 2) := by
    positivity
  have hden : 0 < Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
      Real.Gamma (1 + (k - β) / 2) := by
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg) (by positivity)).mp (by
    refine ofReal_integral_eq_lintegral_ofReal hInt hnonneg ▸ ?_
    conv_rhs => arg 1; equals Real.pi * (Real.Gamma (β / 2 + (1 - k / 2) - 1) *
      ‖z‖ ^ (-2 * (β / 2 + (1 - k / 2) - 1)) *
        (Real.Gamma (1 - β / 2) * Real.Gamma (1 - (1 - k / 2)) /
          (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
            Real.Gamma (2 - β / 2 - (1 - k / 2))))) =>
      symm
      conv_lhs => rhs; lhs; rhs; rhs; equals k - β => ring
      conv_lhs => rhs; lhs; lhs; rhs; equals (β - k) / 2 => ring
      rw [show 1 - (1 - k / 2) = k / 2 by ring]
      conv_lhs => rhs; rhs; rhs; rhs; rhs; equals 1 + (k - β) / 2 => ring
      field_simp [
        ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < β / 2)),
        ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - k / 2)),
        ne_of_gt (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + (k - β) / 2))]
    refine Eq.trans ?_ hlin
    grind)

end DOZZ.Proofs
