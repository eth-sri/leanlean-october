/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public noncomputable section

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace DOZZ.Proofs

private theorem measurable_norm_rpow (s : ℝ) :
    Measurable (fun w : ℂ => ‖w‖ ^ s) := by
  fun_prop

private theorem integrableOn_nonneg_iff_lintegral_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ}
    (hf : Measurable f) (hnonneg : 0 ≤ᵐ[μ.restrict s] f) :
    IntegrableOn f s μ ↔ (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) < ∞ := by
  unfold MeasureTheory.IntegrableOn
  rw [Integrable, hasFiniteIntegral_iff_ofReal (μ := μ.restrict s)
    hnonneg]
  simp [hf.aestronglyMeasurable, true_and]

private theorem ofReal_mul_rpow (r s : ℝ) (hr : 0 < r) :
    ENNReal.ofReal r * ENNReal.ofReal (r ^ s) = ENNReal.ofReal (r ^ (s + 1)) := by
  rw [← ENNReal.ofReal_mul (le_of_lt hr)]
  trans ENNReal.ofReal (r ^ (1 + s))
  · congr 1
    calc
      r * r ^ s = r ^ 1 * r ^ s := by simp
      _ = r ^ (1 + s) := (Real.rpow_add hr 1 s).symm
  ring

private def angularInterval : Set ℝ := Ioo (-Real.pi) Real.pi

private theorem angular_volume_pos : 0 < volume angularInterval := by
  rw [angularInterval, Real.volume_Ioo]
  apply ENNReal.ofReal_pos.mpr
  nlinarith [Real.pi_pos]

private theorem angular_volume_ne_top : volume angularInterval ≠ ∞ := by
  rw [angularInterval, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private def radialLocal (s R r : ℝ) : ℝ≥0∞ :=
  (Ioo (0 : ℝ) R).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (s + 1))) r

private def radialTail (s R r : ℝ) : ℝ≥0∞ :=
  (Ici R).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (s + 1))) r

private theorem lintegral_norm_rpow_ball_eq (s R : ℝ) :
    (∫⁻ w : ℂ in Metric.ball 0 R, ENNReal.ofReal (‖w‖ ^ s)) =
      (∫⁻ r : ℝ in Ioo 0 R, ENNReal.ofReal (r ^ (s + 1))) * volume angularInterval := by
  let F : ℂ → ℝ≥0∞ := (Metric.ball 0 R).indicator (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ s))
  have hpolar :
      (∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p)) =
        ∫⁻ p : ℝ × ℝ in Set.Ioi 0 ×ˢ angularInterval, radialLocal s R p.1 := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr := hp.1
    have hball : Complex.polarCoord.symm p ∈ Metric.ball 0 R ↔ p.1 < R := by
      simp [Metric.mem_ball, dist_zero_right, abs_of_pos hr]
    by_cases hlt : p.1 < R
    · dsimp [F, radialLocal]
      rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) R) (show p.1 ∈ Ioo 0 R from ⟨hr, hlt⟩)]
      rw [Set.indicator_of_mem (hball.mpr hlt), Complex.norm_polarCoord_symm, abs_of_pos hr]
      exact ofReal_mul_rpow _ s hr
    · dsimp [F, radialLocal]
      rw [Set.indicator_of_notMem (fun hm => hlt (hball.mp hm)), Set.indicator_of_notMem (fun hm => hlt hm.2)]
      simp

  have hradialMeas : Measurable (radialLocal s R) := by
    have hf : Measurable (fun t => ENNReal.ofReal (t ^ (s + 1))) := by fun_prop
    exact hf.indicator measurableSet_Ioo
  have hprodMeas : Measurable (fun p : ℝ × ℝ => radialLocal s R p.1) :=
    hradialMeas.comp measurable_fst
  rw [← lintegral_indicator (Metric.isOpen_ball.measurableSet)]
  refine Eq.trans (Complex.lintegral_comp_polarCoord_symm F).symm ?_
  apply Eq.trans hpolar
  trans ∫⁻ r : ℝ in Ioi 0, radialLocal s R r * volume angularInterval
  · rw [Measure.volume_eq_prod, setLIntegral_prod _ hprodMeas.aemeasurable]
    congr 1
    simp
  rw [lintegral_mul_const' _ _ angular_volume_ne_top]
  erw [setLIntegral_indicator measurableSet_Ioo]
  rw [show Ioo 0 R ∩ Ioi 0 = Ioo 0 R by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    constructor
    · grind
    · grind]

private theorem lintegral_norm_rpow_tail_eq (s R : ℝ) (hR : 0 < R) :
    (∫⁻ w : ℂ in (Metric.ball 0 R)ᶜ, ENNReal.ofReal (‖w‖ ^ s)) =
      (∫⁻ r : ℝ in Ici R, ENNReal.ofReal (r ^ (s + 1))) * volume angularInterval := by
  let F : ℂ → ℝ≥0∞ := ((Metric.ball 0 R)ᶜ).indicator (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ s))
  have hchange := Complex.lintegral_comp_polarCoord_symm F
  have hpolar :
      (∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p)) =
        ∫⁻ p : ℝ × ℝ in Set.Ioi 0 ×ˢ angularInterval, radialTail s R p.1 := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr := hp.1
    have hball : Complex.polarCoord.symm p ∈ Metric.ball 0 R ↔ p.1 < R := by
      simp [Metric.mem_ball, dist_zero_right, abs_of_pos hr]
    by_cases hle : R ≤ p.1
    · have hnotball : Complex.polarCoord.symm p ∉ Metric.ball 0 R :=
        fun hm => (not_lt_of_ge hle) (hball.mp hm)
      dsimp [F, radialTail]
      rw [Set.indicator_of_mem (s := Ici R) (show p.1 ∈ Ici R from hle)]
      rw [Set.indicator_of_mem hnotball, Complex.norm_polarCoord_symm, abs_of_pos hr]
      exact ofReal_mul_rpow _ s hr
    · have hballMem := hball.mpr (lt_of_not_ge hle)
      have hnotradial : p.1 ∉ Ici R := hle
      have hnotcomp : Complex.polarCoord.symm p ∉ (Metric.ball 0 R)ᶜ := by
        simpa using hballMem
      dsimp [F, radialTail]
      rw [Set.indicator_of_notMem hnotcomp,
        Set.indicator_of_notMem hnotradial]
      simp
  have hradialMeas : Measurable (radialTail s R) := by
    refine Measurable.indicator ?_ measurableSet_Ici
    fun_prop
  have hprodMeas : Measurable (fun p : ℝ × ℝ => radialTail s R p.1) :=
    hradialMeas.comp measurable_fst
  rw [← lintegral_indicator (MeasurableSet.compl Metric.isOpen_ball.measurableSet)]
  refine Eq.trans hchange.symm ?_
  apply Eq.trans hpolar
  trans ∫⁻ r : ℝ in Ioi 0, radialTail s R r * volume angularInterval
  · rw [Measure.volume_eq_prod, setLIntegral_prod _ hprodMeas.aemeasurable]
    congr 1
    simp
  rw [lintegral_mul_const' _ _ angular_volume_ne_top, show (∫⁻ r : ℝ in Ioi 0, radialTail s R r) =
      ∫⁻ r : ℝ in Ici R, ENNReal.ofReal (r ^ (s + 1)) by
    erw [setLIntegral_indicator measurableSet_Ici]
    conv_lhs => arg 1; arg 2; equals Ici R =>
      ext r
      simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      constructor
      · grind
      · grind]

theorem integrableOn_norm_rpow_ball_iff (s R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun w : ℂ => ‖w‖ ^ s) (Metric.ball 0 R) volume ↔ -2 < s := by
  have radialLocal_finite_iff : (∫⁻ r : ℝ in Ioo 0 R, ENNReal.ofReal (r ^ (s + 1))) < ∞ ↔ -2 < s := by
    rw [← integrableOn_nonneg_iff_lintegral_lt_top (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact Real.rpow_nonneg hr.1.le _),
      intervalIntegral.integrableOn_Ioo_rpow_iff hR]
    constructor <;> intro h <;> linarith
  rw [integrableOn_nonneg_iff_lintegral_lt_top (measurable_norm_rpow s) (by
    filter_upwards with w
    exact Real.rpow_nonneg (norm_nonneg w) _),
    lintegral_norm_rpow_ball_eq s R]
  have hfactor (a : ℝ≥0∞) :
      a * volume angularInterval < ∞ ↔ a < ∞ := by
    rw [ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨ha, _⟩ | ha0 | hC0)
      · exact ha
      · simp [ha0]
      · exact (angular_volume_pos.ne' hC0).elim
    · intro ha
      exact Or.inl ⟨ha, lt_top_iff_ne_top.mpr angular_volume_ne_top⟩
  exact (hfactor _).trans (radialLocal_finite_iff)

theorem integrableOn_norm_rpow_ball_compl_iff (s R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun w : ℂ => ‖w‖ ^ s) (Metric.ball 0 R)ᶜ volume ↔ s < -2 := by
  have radialTail_finite_iff : (∫⁻ r : ℝ in Ici R, ENNReal.ofReal (r ^ (s + 1))) < ∞ ↔ s < -2 := by
    rw [← integrableOn_nonneg_iff_lintegral_lt_top (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
      exact Real.rpow_nonneg (le_trans hR.le hr) _),
      ← integrableOn_congr_set_ae (Ioi_ae_eq_Ici),
      integrableOn_Ioi_rpow_iff hR]
    constructor <;> intro h <;> linarith
  rw [integrableOn_nonneg_iff_lintegral_lt_top (measurable_norm_rpow s) (by
    filter_upwards with w
    exact Real.rpow_nonneg (norm_nonneg w) _),
    lintegral_norm_rpow_tail_eq s R hR]
  have hfactor (a : ℝ≥0∞) :
      a * volume angularInterval < ∞ ↔ a < ∞ := by
    rw [ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨ha, _⟩ | ha0 | hC0)
      · exact ha
      · simp [ha0]
      · exact (angular_volume_pos.ne' hC0).elim
    · intro ha
      exact Or.inl ⟨ha, lt_top_iff_ne_top.mpr angular_volume_ne_top⟩
  exact (hfactor _).trans (radialTail_finite_iff)

end DOZZ.Proofs

end

end

namespace DOZZ.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-! Support for the proof of the beta integral `DOZZ.beta_negative_power_integral`
([KRV, Lemma 12.6]). -/

/-- Mathlib's complex beta integral on real parameters is the cast of the corresponding real
interval integral. -/
theorem betaIntegral_ofReal (x y : ℝ) :
    Complex.betaIntegral x y =
      (↑(∫ t : ℝ in Ioc 0 1, t ^ (x - 1) * (1 - t) ^ (y - 1))) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine Eq.trans ?_ integral_ofReal
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  conv_lhs => lhs; rhs; equals ((x - 1 : ℝ) : ℂ) => push_cast; ring
  rw [show (y : ℂ) - 1 = ((y - 1 : ℝ) : ℂ) by push_cast; ring]
  conv_lhs => rhs; lhs; equals ((1 - t : ℝ) : ℂ) => push_cast; ring
  rw [← Complex.ofReal_cpow (le_of_lt ht.1), ← Complex.ofReal_cpow (by linarith [ht.2])]
  exact (Complex.ofReal_mul _ _).symm

private theorem beta_change_variables (x y : ℝ) :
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

private theorem one_sub_rpow_abs_le (p : ℝ) (hp : 0 < p) {v : ℝ}
    (hv : v ∈ Ioc 0 1) : |(1 + v) ^ (-p) - 1| ≤ p * v := by
  have hderiv : ∀ x ∈ Icc 0 1,
      ‖deriv (fun y : ℝ => (1 + y) ^ (-p)) x‖ ≤ p := by
    intro x hx
    conv_lhs => rhs; equals (-p) * (1 + x) ^ (-p - 1) =>
      simpa [Function.comp_def] using ((Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p)
        (Or.inl (by linarith [hx.1]))).comp x ((hasDerivAt_id x).const_add 1)).deriv
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith))
  simpa [Real.norm_eq_abs, abs_of_pos hv.1] using Convex.norm_image_sub_le_of_norm_deriv_le
    (by
      intro x hx
      exact (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hx.1]))).differentiableAt.comp x
          ((hasDerivAt_id x).const_add 1).differentiableAt) hderiv (convex_Icc 0 1) (left_mem_Icc.mpr (by norm_num))
    ⟨le_of_lt hv.1, hv.2⟩

private theorem beta_negative_power_integrable (p a : ℝ) (hp : 0 < p)
    (ha : 1 < a) (ha₂ : a < 2) :
    IntegrableOn (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 0) := by
  have hnearPow : IntegrableOn (fun v : ℝ => v ^ (1 - a)) (Ioc 0 1) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hnearDom : IntegrableOn (p * · ^ (1 - a)) (Ioc 0 1) := by
    exact hnearPow.integrable.const_mul p
  have htailPow : IntegrableOn (fun v : ℝ => v ^ (-a)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have htail : IntegrableOn
      (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 1) := by
    apply htailPow.integrable.mono' (Measurable.aestronglyMeasurable
      (show Measurable (fun v => ((1 + v) ^ (-p) - 1) * v ^ (-a)) from
        (((measurable_const.add measurable_id).pow_const (-p)).sub measurable_const).mul
          (measurable_id.pow_const _)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hvpos : 0 < v := lt_trans zero_lt_one hv
    have hbase : 0 ≤ (1 + v) ^ (-p) := Real.rpow_nonneg (by linarith) _
    have hle : (1 + v) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hsub : |(1 + v) ^ (-p) - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    have hpow : 0 ≤ v ^ (-a) := Real.rpow_nonneg hvpos.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow]
    simpa using mul_le_mul_of_nonneg_right hsub hpow
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, htail⟩
  apply hnearDom.integrable.mono' (Measurable.aestronglyMeasurable
    (show Measurable (fun v => ((1 + v) ^ (-p) - 1) * v ^ (-a)) from
      (((measurable_const.add measurable_id).pow_const (-p)).sub measurable_const).mul
        (measurable_id.pow_const _)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hv' : v ∈ Ioc 0 1 := hv
  have hbound := one_sub_rpow_abs_le p hp hv'
  have hpow : 0 < v ^ (-a) := Real.rpow_pos_of_pos hv'.1 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpow]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right hbound hpow.le) ?_
  conv_rhs => arg 2; equals v * v ^ (-a) =>
    symm
    trans v ^ (1 : ℝ) * v ^ (-a)
    · simp
    trans v ^ (1 + (-a))
    · rw [← Real.rpow_add hv'.1]
    congr 1
  ring

private theorem beta_ibp_derivative_integrable (p a : ℝ) (hp : 0 < p)
    (ha : 1 < a) (ha₂ : a < 2) :
    IntegrableOn
      (fun v => (-p) * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a)))
      (Ioi 0) := by
  let c := p / (a - 1)
  have hnearPow : IntegrableOn (fun v : ℝ => v ^ (1 - a)) (Ioc 0 1) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hnearDom : IntegrableOn (c * · ^ (1 - a)) (Ioc 0 1) := by
    exact hnearPow.integrable.const_mul c
  have hnear : IntegrableOn
      (fun v => (-p) * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a)))
      (Ioc 0 1) := by
    apply hnearDom.integrable.mono' (Measurable.aestronglyMeasurable
      (show Measurable (fun v => (-p) * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a))) from
        (measurable_const.mul ((measurable_const.add measurable_id).pow_const _)).mul
          ((measurable_id.pow_const (1 - a)).div_const _)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' : v ∈ Ioc 0 1 := hv
    have hpow : 0 < v ^ (1 - a) := Real.rpow_pos_of_pos hv'.1 _
    have hfactor : 0 < (1 + v) ^ (-p - 1) ∧ (1 + v) ^ (-p - 1) ≤ 1 := by
      constructor
      · exact Real.rpow_pos_of_pos (by linarith [hv'.1]) _
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hv'.1]) (by linarith)
    have hnorm :
        ‖(-p) * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a))‖ =
          p * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (a - 1)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_pos hfactor.1, abs_div, abs_of_pos hpow,
        abs_of_neg (by linarith : 1 - a < 0)]
      congr 2
      field_simp
      ring
    rw [hnorm]
    have hnum : p * (1 + v) ^ (-p - 1) * v ^ (1 - a) ≤
        p * v ^ (1 - a) := by
      bound
    have hdiv := (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ a - 1))
    have hconst : p * v ^ (1 - a) / (a - 1) = c * v ^ (1 - a) := by
      ring
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv.trans_eq hconst
  have htailPow : IntegrableOn (fun v : ℝ => v ^ (-p - a)) (Ioi 1) := by
    apply integrableOn_Ioi_rpow_of_lt _ zero_lt_one
    linarith
  have htailDom : IntegrableOn (c * · ^ (-p - a)) (Ioi 1) := by
    exact htailPow.integrable.const_mul c
  have htail : IntegrableOn
      (fun v => (-p) * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a)))
      (Ioi 1) := by
    apply htailDom.integrable.mono' (Measurable.aestronglyMeasurable
      (show Measurable (fun v => (-p) * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (1 - a))) from
        (measurable_const.mul ((measurable_const.add measurable_id).pow_const _)).mul
          ((measurable_id.pow_const (1 - a)).div_const _)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hvpos : 0 < v := lt_trans zero_lt_one hv
    have hq : 0 < v ^ (1 - a) := Real.rpow_pos_of_pos hvpos _
    have hpow :
        0 < (1 + v) ^ (-p - 1) ∧ (1 + v) ^ (-p - 1) ≤ v ^ (-p - 1) := by
      constructor
      · exact Real.rpow_pos_of_pos (by linarith) _
      · exact Real.rpow_le_rpow_of_nonpos hvpos (by linarith) (by linarith)
    conv_lhs => equals p * (1 + v) ^ (-p - 1) * (v ^ (1 - a) / (a - 1)) =>
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hp,
        abs_of_pos hpow.1, abs_div, abs_of_pos hq,
        abs_of_neg (by linarith : 1 - a < 0)]
      congr 2
      field_simp
      ring
    have hdiv := (div_le_div_of_nonneg_right (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow.2 hp.le) hq.le) (by linarith : 0 ≤ a - 1))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv.trans_eq (by
      conv_lhs => lhs; rhs; equals v ^ (-p - a) =>
        rw [← Real.rpow_add hvpos]
        congr 1
        ring
      ring)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  exact ⟨hnear, htail⟩

private theorem beta_primitive_abs (a x : ℝ) (ha : 1 < a) (hx : 0 < x) :
    |x ^ (1 - a) / (1 - a)| = (1 / (a - 1)) * x ^ (1 - a) := by
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hx _),
    abs_of_neg (by linarith : 1 - a < 0)]
  ring

private theorem beta_product_tends_zero (p a : ℝ) (hp : 0 < p)
    (ha : 1 < a) (ha₂ : a < 2) :
    Tendsto (fun x => ((1 + x) ^ (-p) - 1) * (x ^ (1 - a) / (1 - a)))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => ((1 + x) ^ (-p) - 1) * (x ^ (1 - a) / (1 - a)))
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun x => (1 + x) ^ (-p) - 1
  let G : ℝ → ℝ := (· ^ (1 - a) / (1 - a))
  let c : ℝ := p / (a - 1)
  let d : ℝ := 1 / (a - 1)
  have hc : 0 < c := div_pos hp (by linarith)
  have hd : 0 < d := by positivity
  have hpowNear : Tendsto (fun x : ℝ => x ^ (2 - a)) (𝓝[>] 0) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_const 0 (2 - a) (Or.inr (by linarith))
    simpa [Real.zero_rpow, ne_of_gt (show 0 < 2 - a by linarith)] using
      hcont.mono_left nhdsWithin_le_nhds
  have hpowTop : Tendsto (fun x : ℝ => x ^ (1 - a)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (by linarith : 0 < a - 1)
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hnearBound : ∀ᶠ x in 𝓝[>] 0, ‖g x * G x‖ ≤ c * x ^ (2 - a) := by
    filter_upwards [eventually_mem_nhdsWithin, hnear] with x hx hx1
    have hg : |g x| ≤ p * x := by
      exact one_sub_rpow_abs_le p hp ⟨hx, le_of_lt hx1⟩
    have hpowmul : x * x ^ (1 - a) = x ^ (2 - a) := by
      trans x ^ (1 : ℝ) * x ^ (1 - a)
      · simp
      trans x ^ (1 + (1 - a))
      · rw [← Real.rpow_add hx]
      ring
    simp
    conv_lhs => rhs; equals d * x ^ (1 - a) => exact beta_primitive_abs a x ha hx
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right hg
      (mul_nonneg hd.le (Real.rpow_nonneg hx.le _))) ?_
    grind
  have hnearSqueeze :
      Tendsto (fun x => g x * G x) (𝓝[>] 0) (𝓝 0) := by
    have htop : Tendsto (c * · ^ (2 - a)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hpowNear.const_mul c
    have hbot : Tendsto (fun x => -(c * x ^ (2 - a))) (𝓝[>] 0) (𝓝 0) := by
      simpa using htop.neg
    have hbounds : ∀ᶠ x in 𝓝[>] 0,
        -(c * x ^ (2 - a)) ≤ g x * G x ∧ g x * G x ≤ c * x ^ (2 - a) := by
      filter_upwards [hnearBound] with x hx
      have habs : |g x * G x| ≤ c * x ^ (2 - a) := by
        assumption
      exact abs_le.mp habs
    exact Filter.Tendsto.squeeze' hbot htop
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have htailBound : ∀ᶠ x in atTop, ‖g x * G x‖ ≤ d * x ^ (1 - a) := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hxpos : 1 < x := hx
    have hbase : 0 ≤ (1 + x) ^ (-p) := Real.rpow_nonneg (by linarith) _
    have hle : (1 + x) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hg : |g x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    conv_lhs => rhs; equals d * x ^ (1 - a) =>
      exact beta_primitive_abs a x ha (lt_trans zero_lt_one hx)
    simpa [d] using mul_le_mul_of_nonneg_right hg
      (mul_nonneg hd.le (Real.rpow_nonneg (by linarith) _))
  have htailSqueeze :
      Tendsto (fun x => g x * G x) atTop (𝓝 0) := by
    have htop : Tendsto (d * · ^ (1 - a)) atTop (𝓝 0) := by
      simpa using hpowTop.const_mul d
    have hbot : Tendsto (fun x => -(d * x ^ (1 - a))) atTop (𝓝 0) := by
      simpa using htop.neg
    have hbounds : ∀ᶠ x in atTop,
        -(d * x ^ (1 - a)) ≤ g x * G x ∧ g x * G x ≤ d * x ^ (1 - a) := by
      filter_upwards [htailBound] with x hx
      have habs : |g x * G x| ≤ d * x ^ (1 - a) := by
        assumption
      exact abs_le.mp habs
    exact Filter.Tendsto.squeeze' hbot htop
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  grind

/-- The signed negative-power integral from the one-dimensional identity of [KRV, Lemma 12.6]. -/
theorem beta_negative_power_integral (p a : ℝ) (hp : 0 < p) (ha : 1 < a)
    (ha₂ : a < 2) :
    IntegrableOn (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, ((1 + v) ^ (-p) - 1) * v ^ (-a)) =
        Real.Gamma (1 - a) * Real.Gamma (p + a - 1) / Real.Gamma p := by
  have hintegrable := beta_negative_power_integrable p a hp ha ha₂
  refine ⟨hintegrable, ?_⟩
  let g : ℝ → ℝ := fun x => (1 + x) ^ (-p) - 1
  let G : ℝ → ℝ := fun x => x ^ (1 - a) / (1 - a)
  let gp : ℝ → ℝ := fun x => (-p) * (1 + x) ^ (-p - 1)
  let Gp : ℝ → ℝ := (· ^ (-a))
  have hgderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (gp x) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hshift : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
      (hasDerivAt_id x).const_add 1
    have hpow := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p)
      (Or.inl (by linarith))).comp x hshift
    simpa [g, gp, mul_one, sub_eq_add_neg] using hpow.sub_const 1
  have hGderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (Gp x) x := by
    intro x hx
    have hpow := (Real.hasDerivAt_rpow_const (x := x) (p := 1 - a)
      (Or.inl hx.ne')).div_const (1 - a)
    have hderiv : (1 - a) * x ^ ((1 - a) - 1) / (1 - a) = x ^ (-a) := by
      simpa using mul_div_cancel_left₀ _ (by linarith)
    convert hpow using 1
    simpa [Gp] using hderiv.symm
  have hleft : IntegrableOn (g * Gp) (Ioi 0) := by
    assumption
  have hright : IntegrableOn (gp * G) (Ioi 0) := by
    exact beta_ibp_derivative_integrable p a hp ha ha₂
  have hlimits := beta_product_tends_zero p a hp ha ha₂
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
   
    hgderiv hGderiv hleft hright hlimits.1
      hlimits.2
  have hbetaSub :
      (∫ v : ℝ in Ioi 0, v ^ (1 - a) * (1 + v) ^ (-(p + 1))) =
        ∫ t : ℝ in Ioc 0 1, t ^ ((2 - a) - 1) * (1 - t) ^ ((p + a - 1) - 1) := by
    simpa only [show (2 - a) - 1 = 1 - a by ring,
      show (2 - a) + (p + a - 1) = p + 1 by ring] using beta_change_variables (2 - a) (p + a - 1)
  have hxpos : 0 < 2 - a := by linarith
  have hypos : 0 < p + a - 1 := by linarith
  have hbetaC := Complex.betaIntegral_eq_Gamma_mul_div
    ((2 - a : ℝ) : ℂ) ((p + a - 1 : ℝ) : ℂ)
    (by exact hxpos) (by exact hypos)
  rw [betaIntegral_ofReal] at hbetaC
  have hbetaR :
      (∫ t : ℝ in Ioc 0 1, t ^ ((2 - a) - 1) * (1 - t) ^ ((p + a - 1) - 1)) =
      Real.Gamma (2 - a) * Real.Gamma (p + a - 1) / Real.Gamma (p + 1) := by
    apply Complex.ofReal_injective
    have hbetaC' := hbetaC
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hbetaC'
    conv at hbetaC' => rhs; rhs; rhs; rhs; equals p + 1 => ring
    simpa [Complex.ofReal_mul, Complex.ofReal_div] using hbetaC'
  have hparts :
      (∫ v : ℝ in Ioi 0, g v * Gp v) =
        -(((-p) / (1 - a)) *
          (∫ v : ℝ in Ioi 0, v ^ (1 - a) * (1 + v) ^ (-(p + 1)))) := by
    rw [hibp]
    have hfun : gp * G = fun v =>
        ((-p) / (1 - a)) * (v ^ (1 - a) * (1 + v) ^ (-(p + 1))) := by
      funext v
      dsimp [gp, G]
      have hane : 1 - a ≠ 0 := by linarith
      rw [show -p - 1 = -(p + 1) by ring]
      field_simp [hane]
    conv_lhs => rhs; equals ((-p) / (1 - a)) *
      (∫ v : ℝ in Ioi 0, v ^ (1 - a) * (1 + v) ^ (-(p + 1))) =>
      rw [Pi.mul_def] at hfun
      rw [hfun, integral_const_mul]
    simp
  rw [hbetaSub.trans hbetaR] at hparts
  conv at hparts => rhs; equals Real.Gamma (1 - a) * Real.Gamma (p + a - 1) / Real.Gamma p =>
    rw [show 2 - a = (1 - a) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one hp.ne']
    field_simp [hp.ne', ne_of_gt (Real.Gamma_pos_of_pos hp), (by linarith : 1 - a ≠ 0)]
  assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory Metric Set

/-! Uniform second-order tail bounds for the corrected planar Taylor numerator. -/

private theorem rpow_lipschitz_on {p : ℝ} (hp : p < 0) :
    LipschitzOnWith (-p * (1/4 : ℝ) ^ (p - 1)).toNNReal
      (· ^ p) (Icc (1/4 : ℝ) (9/4)) := by
  apply (convex_Icc (1/4 : ℝ) _).lipschitzOnWith_of_nnnorm_deriv_le
  · intro x hx
    exact (Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)))).differentiableAt
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hpow : x ^ (p - 1) ≤ (1/4) ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.coe_toNNReal _ (mul_nonneg (le_of_lt (neg_pos.mpr hp)) (Real.rpow_nonneg (by norm_num) _))]
    rw [Real.deriv_rpow_const, Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _)]
    bound

private def segmentNormSq (u z : ℂ) (t : ℝ) : ℝ :=
  Complex.normSq (u - (t : ℂ) * z)

private theorem segmentNormSq_formula (u z : ℂ) (t : ℝ) :
    segmentNormSq u z t = ‖u‖ ^ 2 - 2 * t * (z * star u).re + t ^ 2 * ‖z‖ ^ 2 := by
  dsimp [segmentNormSq]
  rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hstar : star (t * z) = t * star z := by simp
  simp only [starRingEnd_apply, hstar]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring_nf

private theorem segmentNormSq_hasDerivAt (u z : ℂ) (t : ℝ) :
    HasDerivAt (segmentNormSq u z) (2 * t * ‖z‖ ^ 2 - 2 * (z * star u).re) t := by
  conv => arg 1; equals fun s => ‖u‖ ^ 2 - 2 * s * (z * star u).re + s ^ 2 * ‖z‖ ^ 2 =>
    funext s
    exact segmentNormSq_formula u z s
  convert (((hasDerivAt_const t (‖u‖ ^ 2)).sub
    ((hasDerivAt_id t).const_mul (2 * (z * star u).re))).add
    (((hasDerivAt_id t).pow 2).const_mul (‖z‖ ^ 2))) using 1
  · ext s
    simp
    ring_nf
  · simp
    ring_nf

private def segmentRpow (k : ℝ) (u z : ℂ) (t : ℝ) : ℝ :=
  segmentNormSq u z t ^ (k / 2)

private theorem unitSegment_normSq_bounds (w : ℂ) (hw : ‖w‖ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    1 / 4 ≤ segmentNormSq 1 w t ∧ segmentNormSq 1 w t ≤ 9 / 4 := by
  have hv := (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
  rw [← abs_of_nonneg ht.1, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul] at hv
  have hlow : 1 / 2 ≤ ‖(1 : ℂ) - (t : ℂ) * w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
    rw [norm_one] at h
    refine le_trans ?_ h
    linarith
  have hupp : ‖(1 : ℂ) - (t : ℂ) * w‖ ≤ 3 / 2 := by
    have h := norm_sub_le (1 : ℂ) ((t : ℂ) * w)
    rw [norm_one] at h
    linarith only [h, hv]
  rw [show segmentNormSq 1 w t = ‖1 - t * w‖ ^ 2 by
    simp [segmentNormSq, Complex.normSq_eq_norm_sq]]
  have hlo2 := pow_le_pow_left₀ (by norm_num) hlow 2
  have hup2 := pow_le_pow_left₀ (norm_nonneg _) hupp 2
  exact ⟨by linarith, by linarith⟩

private def unitTaylorPath (k : ℝ) (w : ℂ) (t : ℝ) : ℝ :=
  segmentRpow k 1 w t - 1 + k * t * w.re

private theorem unitTaylorPath_deriv_bound (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖k * ((segmentNormSq 1 w t ^ (k / 2 - 1) - 1) *
      (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2)‖ ≤
      (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) * ‖w‖ ^ 2 := by
  let p : ℝ := k / 2 - 1
  let L : ℝ := (-p) * (1 / 4) ^ (p - 1)
  have hp : p < 0 := by dsimp [p]; linarith only [hk₂]
  have hL : 0 ≤ L := by
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hbounds := unitSegment_normSq_bounds w hw ht
  have hqmem := hbounds
  have hone : 1 ∈ Icc (1 / 4 : ℝ) (9 / 4) := by norm_num
  have hpowdiff : |segmentNormSq 1 w t ^ p - 1| ≤ L * |segmentNormSq 1 w t - 1| := by
    have hLip := rpow_lipschitz_on hp
    have h := hLip.norm_sub_le hqmem hone
    rw [Real.coe_toNNReal _ hL] at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    rw [Real.one_rpow] at h
    exact h
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ := ht.2
  have hs := norm_nonneg w
  have hRe := Complex.abs_re_le_norm w
  have hss : ‖w‖ ^ 2 ≤ (1 / 2) * ‖w‖ := by
    linarith only [mul_le_mul_of_nonneg_left hw hs]
  have hts := by
    exact mul_le_of_le_one_left (sq_nonneg ‖w‖) ht₁
  have htSq : t ^ 2 ≤ 1 := pow_le_one₀ ht₀ ht₁
  have hqdiff : |segmentNormSq 1 w t - 1| ≤ (5 / 2) * ‖w‖ := by
    conv_lhs => rhs; equals -(2 * (t * w.re)) + t ^ 2 * ‖w‖ ^ 2 =>
      rw [segmentNormSq_formula]
      simp
      ring
    trans |-(2 * (t * w.re))| + |t ^ 2 * ‖w‖ ^ 2|
    · exact abs_add_le _ _
    refine le_of_eq_of_le (b := 2 * |t * w.re| + t ^ 2 * ‖w‖ ^ 2) ?_ ?_
    · simp
    refine le_of_le_of_eq (b := 2 * ‖w‖ + (1 / 2) * ‖w‖) ?_ ?_
    · linarith only [(by
        calc
          |t * w.re| = t * |w.re| := by rw [abs_mul, abs_of_nonneg ht₀]
          _ ≤ |w.re| := mul_le_of_le_one_left (abs_nonneg _) ht₁
          _ ≤ ‖w‖ := hRe), hss, mul_le_of_le_one_left (sq_nonneg ‖w‖) htSq]
    ring
  have hlin : |t * ‖w‖ ^ 2 - w.re| ≤ (3 / 2) * ‖w‖ := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg (mul_nonneg ht₀ (sq_nonneg _))]
    refine le_of_le_of_eq (b := (1 / 2) * ‖w‖ + ‖w‖) ?_ ?_
    · linarith
    ring
  have hpowdiff' : |segmentNormSq 1 w t ^ p - 1| ≤ (5 / 2) * L * ‖w‖ := by
    refine le_trans hpowdiff ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hqdiff hL) ?_
    ring
  have hlast : |t * ‖w‖ ^ 2| ≤ ‖w‖ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg ht₀ (sq_nonneg _))]
    exact hts
  have hmain : |(segmentNormSq 1 w t ^ p - 1) *
      (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2| ≤
        ((15 / 4) * L + 1) * ‖w‖ ^ 2 := by
    trans |segmentNormSq 1 w t ^ p - 1| *
      |t * ‖w‖ ^ 2 - w.re| + |t * ‖w‖ ^ 2|
    · calc
        _ ≤ |(segmentNormSq 1 w t ^ p - 1) * (t * ‖w‖ ^ 2 - w.re)| +
            |t * ‖w‖ ^ 2| := abs_add_le _ _
        _ = _ := by simp
    refine le_of_le_of_eq (b := ((5 / 2 : ℝ) * L * ‖w‖) * ((3 / 2 : ℝ) * ‖w‖) + ‖w‖ ^ 2) ?_ ?_
    · gcongr
    ring
  rw [Real.norm_eq_abs]
  have hk_nonneg : 0 ≤ k := le_of_lt hk
  rw [abs_mul, abs_of_nonneg hk_nonneg]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hmain hk_nonneg) ?_
  grind

/-- The normalized corrected Taylor remainder is quadratically small on the half-unit disk. -/
theorem norm_unit_taylor_remainder_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) :
    |‖1 - w‖ ^ k - 1 + k * w.re| ≤
      (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) * ‖w‖ ^ 2 := by
  let D : ℝ → ℝ := fun t =>
    k * ((segmentNormSq 1 w t ^ (k / 2 - 1) - 1) *
      (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2)
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment' (by
    intro t ht
    have h :
        HasDerivAt (unitTaylorPath k w)
          (k * ((segmentNormSq 1 w t ^ (k / 2 - 1) - 1) *
            (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2)) t := by
      have hbounds := unitSegment_normSq_bounds w hw ht
      have hp :
          HasDerivAt (segmentRpow k 1 w)
            (k * segmentNormSq 1 w t ^ (k / 2 - 1) *
              (t * ‖w‖ ^ 2 - (w * star 1).re)) t := by
        unfold segmentRpow
        change HasDerivAt ((· ^ (k / 2)) ∘ segmentNormSq 1 w) _ _
        convert (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le (by norm_num) hbounds.1).ne')).comp t (segmentNormSq_hasDerivAt 1 w t) using 1
        all_goals ring_nf
      have hlinear : HasDerivAt (k * · * w.re) (k * w.re) t := by
        convert (hasDerivAt_id t).const_mul (k * w.re) using 1
        · ext s
          simp
          ring
        · ring
      unfold unitTaylorPath
      convert (hp.sub_const 1).add hlinear using 1
      · simp [star_one]
        ring_nf
    exact h.hasDerivWithinAt) (by
    intro t ht
    simpa [D] using unitTaylorPath_deriv_bound k hk hk₂ w hw (Ico_subset_Icc_self ht))
    _ (right_mem_Icc.2 (by norm_num))
  have hzero : unitTaylorPath k w 0 = 0 := by
    simp [unitTaylorPath, segmentRpow, segmentNormSq]
  have hone : unitTaylorPath k w 1 = ‖1 - w‖ ^ k - 1 + k * w.re := by
    simp [unitTaylorPath, segmentRpow, segmentNormSq, Complex.normSq_eq_norm_sq]
    calc
      (‖1 - w‖ ^ 2) ^ (k / 2) =
          (‖1 - w‖ ^ (2 : ℝ)) ^ (k / 2) := by simp
      _ = ‖1 - w‖ ^ (2 * (k / 2)) :=
        (Real.rpow_mul (norm_nonneg _) 2 _).symm
    ring
  simpa [hzero, hone, Real.norm_eq_abs] using hmean

/-- The corrected numerator has a pointwise quadratic tail bound, with no angular averaging. -/
theorem abs_planarTaylorNumerator_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (z u : ℂ) (hu : u ≠ 0) (hlarge : 2 * ‖z‖ ≤ ‖u‖) :
    |‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k *
      (z / u + star z / star u).re| ≤
      (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) *
        ‖u‖ ^ k * ‖z / u‖ ^ 2 := by
  let w := z / u
  have hlinear : (z / u + star z / star u).re = 2 * w.re := by
    conv_lhs => arg 1; arg 2; equals star w =>
      dsimp [w]
      simp
    simp [Complex.add_re]
    ring
  conv_lhs => rhs; equals ‖u‖ ^ k * (‖1 - w‖ ^ k - 1 + k * w.re) =>
    conv_lhs => arg 1; arg 1; equals ‖u‖ ^ k * ‖1 - w‖ ^ k =>
      have heq : u - z = u * (1 - w) := by
        dsimp [w]
        field_simp [hu]
      rw [heq, norm_mul, Real.mul_rpow (norm_nonneg u) (norm_nonneg (1 - w))]
    rw [hlinear]
    ring
  have hunit := norm_unit_taylor_remainder_le k hk hk₂ w (by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hu)).2
    linarith only [hlarge])
  have hnorm := Real.rpow_nonneg (norm_nonneg u) k
  rw [abs_mul, abs_of_nonneg hnorm]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hunit hnorm) ?_
  ring

private theorem rpow_tail_normalize (r s k β : ℝ) (hr : 0 < r) :
    r ^ k * (s / r) ^ 2 / r ^ β = s ^ 2 * r ^ (k - 2 - β) := by
  have hpow1 : r ^ k / r ^ 2 = r ^ (k - 2) := by
    simpa using (Real.rpow_sub hr k (2 : ℝ)).symm
  have hpow2 :=
    (Real.rpow_sub hr (k - 2) β).symm
  grind

private theorem measurable_nonneg_rpow {f : ℂ → ℝ} (hf : Measurable f)
    (hfn : ∀ u, 0 ≤ f u) (p : ℝ) : Measurable (f · ^ p) := by
  have hrepr : (f · ^ p) =
      fun u => if f u = 0 then 0 ^ p else Real.exp (p * Real.log (f u)) := by
    funext u
    by_cases hu : f u = 0
    · simp [hu]
    · rw [ite_eq_right hu,
        Real.rpow_def_of_pos (lt_of_le_of_ne (hfn u) (Ne.symm hu))]
      congr 1
      ring
  fun_prop

private theorem measurable_complex_norm_rpow (p : ℝ) :
    Measurable (fun u : ℂ => ‖u‖ ^ p) :=
  measurable_nonneg_rpow (by fun_prop) norm_nonneg p

private theorem measurable_planarTaylorRemainder (k β : ℝ) (z : ℂ) :
    Measurable (DOZZ.planarTaylorRemainder k β z) := by
  unfold DOZZ.planarTaylorRemainder
  fun_prop

theorem integrableOn_planarTaylorRemainder_tail (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) (z : ℂ) (hz : z ≠ 0) :
    IntegrableOn (DOZZ.planarTaylorRemainder k β z)
      (ball 0 (2 * ‖z‖))ᶜ volume := by
  let C := k * (1 + (15 / 4) *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
  have hr : 0 < 2 * ‖z‖ := by positivity
  have hrad :=
    (integrableOn_norm_rpow_ball_compl_iff (k - 2 - β) _ hr).2 (by linarith only [hβ])
  apply (hrad.const_mul (C * ‖z‖ ^ 2)).mono' (measurable_planarTaylorRemainder k β z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with u hu
  have hlarge : 2 * ‖z‖ ≤ ‖u‖ := by
    by_contra h
    have : ‖u‖ < 2 * ‖z‖ := lt_of_not_ge h
    exact hu (by simpa using this)
  have hu : u ≠ 0 := by
    intro hu0
    subst u
    linarith only [(by simpa using hlarge), hr]
  /- The full Taylor kernel inherits the same pointwise tail comparison. -/
  have hpoint :
      |DOZZ.planarTaylorRemainder k β z u| ≤
        (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))) *
          ‖z‖ ^ 2 * ‖u‖ ^ (k - 2 - β) := by
    have hr := norm_pos_iff.mpr hu
    change |(‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k *
        (z / u + star z / star u).re) / ‖u‖ ^ β| ≤ _
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hr β)]
    refine le_of_le_of_eq (div_le_div_of_nonneg_right (abs_planarTaylorNumerator_le k hk (lt_trans hβ hβ₂) z u hu hlarge) (Real.rpow_nonneg hr.le β)) ?_
    rw [norm_div]
    have hpower := rpow_tail_normalize ‖u‖ ‖z‖ k β hr
    grind
  assumption

private theorem abs_planarTaylorNumerator_local_le (k : ℝ) (hk : 0 < k)
    (z u : ℂ) (hu : u ≠ 0) (hball : ‖u‖ < 2 * ‖z‖) :
    |‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k *
      (z / u + star z / star u).re| ≤
      (3 * ‖z‖) ^ k + ‖u‖ ^ k + k * ‖z‖ * ‖u‖ ^ (k - 1) := by
  have hr := norm_pos_iff.mpr hu
  let w := z / u
  have hlin : |(z / u + star z / star u).re| ≤ 2 * (‖z‖ / ‖u‖) := by
    conv_lhs => arg 1; arg 1; arg 2; equals star w =>
      dsimp [w]
      simp
    trans ‖w + star w‖
    · exact Complex.abs_re_le_norm _
    refine le_of_le_of_eq (norm_add_le _ _) ?_
    simp [two_mul]
    rw [norm_div]
  have hcounter : |(k / 2) * ‖u‖ ^ k *
      (z / u + star z / star u).re| ≤ k * ‖z‖ * ‖u‖ ^ (k - 1) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k / 2) * ‖u‖ ^ k)]
    refine le_of_le_of_eq (b := (k / 2) * ‖u‖ ^ k * (2 * (‖z‖ / ‖u‖))) ?_ ?_
    · gcongr
    trans k * (‖u‖ ^ k * (‖z‖ / ‖u‖))
    · ring
    rw [show ‖u‖ ^ k * (‖z‖ / ‖u‖) = ‖z‖ * ‖u‖ ^ (k - 1) by
      conv_rhs => arg 2; equals ‖u‖ ^ k / ‖u‖ =>
        simpa using Real.rpow_sub hr k 1
      field_simp [hr.ne']]; ring
  have hshift' : |‖u - z‖ ^ k| ≤ (3 * ‖z‖) ^ k := by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) k)]
    have hnorm : ‖u - z‖ ≤ 3 * ‖z‖ := by
      refine le_trans (norm_sub_le _ _) ?_
      linarith
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (le_of_lt hk)
  have hrad' := abs_of_nonneg (Real.rpow_nonneg hr.le k)
  refine le_trans (abs_add_le _ _) ?_
  trans |‖u - z‖ ^ k| + |‖u‖ ^ k| +
    k * ‖z‖ * ‖u‖ ^ (k - 1)
  · grind
  bound

private theorem abs_planarTaylorRemainder_local_le (k β : ℝ)
    (hk : 0 < k) (hβ : k < β)
    (z u : ℂ) (hball : ‖u‖ < 2 * ‖z‖) :
    |DOZZ.planarTaylorRemainder k β z u| ≤
      (3 * ‖z‖) ^ k * ‖u‖ ^ (-β) +
        ‖u‖ ^ (k - β) + k * ‖z‖ * ‖u‖ ^ (k - 1 - β) := by
  by_cases hu : u = 0
  · subst u
    simp [DOZZ.planarTaylorRemainder, Real.zero_rpow, ne_of_gt hk,
      ne_of_gt (lt_trans hk hβ), ne_of_lt (by linarith : k - β < 0),
      ne_of_lt (by linarith : k - 1 - β < 0)]
  · have hr := norm_pos_iff.mpr hu
    have hden := Real.rpow_pos_of_pos hr β
    change |(‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k *
      (z / u + star z / star u).re) / ‖u‖ ^ β| ≤ _
    rw [abs_div, abs_of_pos hden]
    refine le_of_le_of_eq (div_le_div_of_nonneg_right (abs_planarTaylorNumerator_local_le k hk z u hu hball) hden.le) ?_
    rw [← (Real.rpow_sub hr (k - 1) β).symm, ← (Real.rpow_sub hr k β).symm]
    conv_rhs => arg 1; arg 1; arg 2; equals 1 / ‖u‖ ^ β =>
      trans ‖u‖ ^ (0 - β)
      · ring
      refine Eq.trans (Real.rpow_sub hr 0 β) ?_
      simp
    ring

/-- The corrected Taylor kernel is absolutely integrable in the convergence window of
`DOZZ.planar_taylor_integral`. -/
theorem integrable_planarTaylorRemainder (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) :
    ∀ z : ℂ, Integrable (DOZZ.planarTaylorRemainder k β z) volume := by
  intro z
  by_cases hz : z = 0
  · subst z
    conv_lhs => ext u; simp [DOZZ.planarTaylorRemainder]
    fun_prop
  · have integrableOn_planarTaylorRemainder_ball :
        IntegrableOn (DOZZ.planarTaylorRemainder k β z)
          (ball (0 : ℂ) (2 * ‖z‖)) volume := by
      let R := 2 * ‖z‖
      have hR : 0 < R := by positivity
      have h₀ :=
        ((integrableOn_norm_rpow_ball_iff (-β) R hR).2 (by linarith only [hβ₂])).const_mul ((3 * ‖z‖) ^ k)
      have h₁ :=
        (integrableOn_norm_rpow_ball_iff (k - β) R hR).2 (by linarith only [hβ₂, hk])
      have h₂ :=
        ((integrableOn_norm_rpow_ball_iff (k - 1 - β) R hR).2 (by linarith only [hβlin])).const_mul (k * ‖z‖)
      apply ((h₀.add h₁).add h₂).mono' (measurable_planarTaylorRemainder k β z).aestronglyMeasurable
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
      rw [Real.norm_eq_abs]
      have hpoint := abs_planarTaylorRemainder_local_le k β hk hβ z u (by
        dsimp [R] at hu
        simpa [Metric.mem_ball, dist_zero_right] using hu)
      assumption
    rw [← integrableOn_univ, ← Set.union_compl_self (ball 0 (2 * ‖z‖)),
      integrableOn_union]
    exact ⟨integrableOn_planarTaylorRemainder_ball, integrableOn_planarTaylorRemainder_tail k β hk hβ hβ₂ z hz⟩

end DOZZ.Proofs
