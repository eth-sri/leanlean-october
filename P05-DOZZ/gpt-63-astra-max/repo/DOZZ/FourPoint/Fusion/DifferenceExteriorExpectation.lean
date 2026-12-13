/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Analytic.NormalizedObservableIncrement
public import DOZZ.FourPoint.Fusion.LocalR1Scaling
public import DOZZ.FourPoint.TwoRootedExponents

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Integrability of signed Taylor time integrals -/

/-- A measurable spatial expectation with a power bound gives an integrable Taylor time
integrand. The value at time zero is irrelevant. -/
theorem fusion_time_integrable_of_power_bound (F : ℂ → ℂ) (hFm : Measurable F)
    (C e r : ℝ) (he : -1 < e)
    (hF : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ‖F w‖ ≤ C * ‖w‖ ^ e)
    (z : ℂ) (hz : z ≠ 0) (hzr : ‖z‖ ≤ r) :
    IntegrableOn (fun t => (1 - t : ℝ) * F (t * z)) (Icc 0 1) volume := by
  have hmeas : Measurable (fun t => (1 - t : ℝ) * F (t * z)) :=
    (Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
      (hFm.comp (Complex.measurable_ofReal.mul_const z))
  apply ((time_rpow_integral e he).1.const_mul (C * ‖z‖ ^ e)).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht ht0
  have htz : ‖t * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have htr : ‖t * z‖ ≤ r := by
    exact htz ▸ (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzr
  have hfn := hF _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) htr
  rw [htz, Real.mul_rpow ht.1 (norm_nonneg _)] at hfn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht.1])) ?_
  refine le_of_le_of_eq hfn ?_
  ring

/-- Integrable local and exterior expectations can be split inside the time integral. -/
theorem fusion_time_split (F L E : ℂ → ℂ) (z : ℂ)
    (hL : IntegrableOn (fun t => (1 - t : ℝ) * L (t * z)) (Icc 0 1) volume)
    (hE : IntegrableOn (fun t => (1 - t : ℝ) * E (t * z)) (Icc 0 1) volume)
    (h : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), F (t * z) = L (t * z) + E (t * z)) :
    (∫ t in Icc 0 1, (1 - t : ℝ) * F (t * z)) =
      (∫ t in Icc 0 1, (1 - t : ℝ) * L (t * z)) +
      (∫ t in Icc 0 1, (1 - t : ℝ) * E (t * z)) := by
  refine Eq.trans ?_ (integral_add hL hE)
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht, mul_add]

/-! # Signed interpolation of positive inverse masses -/

/-- Fundamental theorem of calculus for an inverse power along the positive mass segment. -/
theorem fusion_inverse_interpolation (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b ^ (-p) - a ^ (-p) = -p * (b - a) *
      (∫ t in Icc 0 1, (t * b + (1 - t) * a) ^ (-p - 1)) := by
  let f := fun t => t * b + (1 - t) * a
  have hfpos : ∀ t ∈ Icc 0 1, 0 < f t := by
    intro t ht
    dsimp only [f]
    have h1 := mul_nonneg ht.1 hb.le
    have h2 := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
    by_cases ht0 : t = 0
    · subst t; simpa using ha
    · have h := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hb
      linarith
  have hfc : Continuous f := by fun_prop
  have hd : ∀ t ∈ uIcc 0 1, HasDerivAt (f · ^ (-p))
      (-p * (b - a) * f t ^ (-p - 1)) t := by
    intro t ht
    have hf : HasDerivAt f (b - a) t := by
      convert (hasDerivAt_id t).mul_const b |>.add
        (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const a) using 1 <;> simp [f, Pi.add_def, sub_eq_add_neg]
    convert hf.rpow_const (Or.inl (hfpos t (by simpa using ht)).ne') using 1; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    exact hfc.continuousOn.rpow_const (fun t ht => Or.inl (hfpos t (by simpa using ht)).ne'))
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at h
  grind

/-! # Fubini for signed inverse-mass interpolation -/

/-- Both the interpolation derivative and its absolute value have finite time integrals. -/
theorem fusion_inverse_interpolation_integrable (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => -p * (b - a) * (t * b + (1 - t) * a) ^ (-p - 1)) (Icc 0 1) volume ∧
    (∫ t in Icc 0 1, ‖-p * (b - a) * (t * b + (1 - t) * a) ^ (-p - 1)‖) =
      |b ^ (-p) - a ^ (-p)| := by
  have hpos : ∀ t ∈ Icc 0 1, 0 < t * b + (1 - t) * a := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t; simpa using ha
    · have h1 := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hb
      have h2 := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
      linarith
  have hc : ContinuousOn (fun t => (t * b + (1 - t) * a) ^ (-p - 1)) (Icc 0 1) := by
    apply ContinuousOn.rpow_const
    · fun_prop
    · grind
  refine ⟨(hc.integrableOn_Icc).const_mul _, ?_⟩
  have hnonneg : 0 ≤ ∫ t in Icc 0 1, (t * b + (1 - t) * a) ^ (-p - 1) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Real.rpow_nonneg (hpos t ht).le _
  rw [integral_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (hpos t ht).le _)]), integral_const_mul, fusion_inverse_interpolation a b p ha hb, abs_mul, abs_mul, abs_of_nonneg hnonneg]
  simp
/-- Absolute time integration and the two endpoint inverse moments supply the integrability
needed for Fubini. -/
theorem fusion_inverse_expectation_interpolation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (a b : Ω → ℝ) (p : ℝ)
    (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P)
    (hpos : ∀ᵐ ω ∂P, 0 < a ω ∧ 0 < b ω)
    (hai : Integrable (a · ^ (-p)) P)
    (hbi : Integrable (b · ^ (-p)) P) :
    (∫ ω, b ω ^ (-p) ∂P) - (∫ ω, a ω ^ (-p) ∂P) =
      ∫ t in Icc (0 : ℝ) 1, ∫ ω, -p * (b ω - a ω) *
        (t * b ω + (1 - t) * a ω) ^ (-p - 1) ∂P := by
  let T := volume.restrict (Icc (0 : ℝ) 1)
  let D := fun q : Ω × ℝ => -p * (b q.1 - a q.1) *
    (q.2 * b q.1 + (1 - q.2) * a q.1) ^ (-p - 1)
  have ham : AEStronglyMeasurable (fun q : Ω × ℝ => a q.1) (P.prod T) :=
    ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hbm : AEStronglyMeasurable (fun q : Ω × ℝ => b q.1) (P.prod T) :=
    hb.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have htm : AEStronglyMeasurable (fun q : Ω × ℝ => q.2) (P.prod T) :=
    measurable_snd.aestronglyMeasurable
  refine Eq.trans (integral_sub hbi hai).symm ?_
  refine Eq.trans ?_ (integral_integral_swap (by
    apply (integrable_prod_iff (((hbm.sub ham).const_mul (-p)).mul
      (((htm.mul hbm).add ((aestronglyMeasurable_const.sub htm).mul ham)).aemeasurable.pow_const _).aestronglyMeasurable)).mpr
    constructor
    · filter_upwards [hpos] with ω hω
      exact (fusion_inverse_interpolation_integrable (a ω) _ p hω.1 hω.2).1
    · apply (hbi.sub hai).norm.congr
      filter_upwards [hpos] with ω hω
      exact (fusion_inverse_interpolation_integrable _ _ p hω.1 hω.2).2.symm))
  apply integral_congr_ae
  filter_upwards [hpos] with ω hω
  rw [fusion_inverse_interpolation _ _ p hω.1 hω.2, ← integral_const_mul]

/-! # First-order control of the exterior degenerate numerator -/

/-- A real power is Lipschitz on the positive half-unit chart, with an explicit derivative bound. -/
theorem fusion_rpow_halfChart_lipschitz (k r : ℝ) (hr : r ∈ Icc (1 / 2) (3 / 2)) :
    |r ^ k - 1| ≤
      (|k| * max ((1 / 2) ^ (k - 1)) ((3 / 2) ^ (k - 1))) * |r - 1| := by
  let C := |k| * max ((1 / 2) ^ (k - 1)) ((3 / 2) ^ (k - 1))
  have hd (u : ℝ) (hu : u ∈ Icc (1 / 2) (3 / 2)) :
      DifferentiableAt ℝ (· ^ k) u :=
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))).differentiableAt
  have hb (u : ℝ) (hu : u ∈ Icc (1 / 2) (3 / 2)) :
      ‖deriv (· ^ k) u‖ ≤ C := by
    rw [Real.deriv_rpow_const, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases he : 0 ≤ k - 1
    · exact (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 he).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 (le_of_not_ge he)).trans (le_max_left _ _)
  simpa only [Real.one_rpow, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _)
    (show 1 ∈ Icc (1 / 2) (3 / 2) by norm_num) hr

/-- Away from zero, the numerator difference is bounded by the zero-insertion numerator
 times a first-order displacement. -/
theorem fusion_difference_exterior_numerator (k : ℝ) (z x : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (hx : 1 / 2 ≤ ‖x‖) :
    |‖x - z‖ ^ k - ‖x‖ ^ k| ≤
      (2 * (|k| * max ((1 / 2) ^ (k - 1)) ((3 / 2) ^ (k - 1)))) *
        ‖z‖ * ‖x‖ ^ k := by
  have hx0 : 0 < ‖x‖ := by linarith
  let r := ‖x - z‖ / ‖x‖
  have hd : |r - 1| ≤ ‖z‖ / ‖x‖ := by
    rw [show r - 1 = (‖x - z‖ - ‖x‖) / ‖x‖ by dsimp [r]; field_simp,
      abs_div, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    simpa only [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - z) x
  conv_lhs => rhs; equals (r ^ k - 1) * ‖x‖ ^ k =>
    rw [sub_mul, one_mul, ← Real.mul_rpow (by positivity : 0 ≤ r) hx0.le]
    rw [div_mul_cancel₀ _ hx0.ne']
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    _ ≤ (|k| * max ((1 / 2 : ℝ) ^ (k - 1)) ((3 / 2 : ℝ) ^ (k - 1))) *
        (2 * ‖z‖) * ‖x‖ ^ k :=
      mul_le_mul_of_nonneg_right ((fusion_rpow_halfChart_lipschitz k r (by
        constructor
        · apply (le_div_iff₀ hx0).mpr
          have h := norm_sub_norm_le x z
          linarith
        · apply (div_le_iff₀ hx0).mpr
          have h := norm_sub_le x z
          linarith)).trans
        (mul_le_mul_of_nonneg_left (hd.trans (by
          apply (div_le_iff₀ hx0).mpr
          nlinarith [norm_nonneg z])) (by positivity))) (Real.rpow_nonneg hx0.le _)
    _ = _ := by ring

/-! # Positive finite unrooted masses in the punctured fusion chart -/

theorem fusion_gammaHalfMass_pos_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ 0 ∧
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ≠ ⊤ := by
  have hz1 : z ≠ 1 := by
    intro he
    rw [he, norm_one] at hz4
    norm_num at hz4
  refine coulomb_mass_pos_finite_ae P X hX γ hγ hγ2 M hM ![z, 0, 1] ?_
    ![-γ / 2, α₁, α₂] α₃ (by
      intro j
      fin_cases j
      · change -γ / 2 < _
        unfold Q
        have : 0 < 2 / γ := by positivity
        linarith
      · change α₁ < _
        unfold Q
        linarith
      · exact hα₂) hα₃
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-! # Quadratic exterior Taylor errors -/

/-- A bounded exterior spatial expectation gives a quadratic Taylor error, which is little-o
of every power below two. No value at the origin is required. -/
theorem fusion_quadratic_time_error (E : ℂ → ℂ) (a : ℂ) (κ C : ℝ)
    (hC : 0 ≤ C) (hκ : κ < 2)
    (hE : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → ‖E z‖ ≤ C) :
    IsComplexLittleOAtZero κ (fun z => a * z ^ 2 *
      (∫ t in Icc 0 1, (1 - t : ℝ) * E (t * z))) := by
  apply power_bound_littleO _ κ (2 - κ) (‖a‖ * C) (1 / 4) (by linarith) (by norm_num)
  intro z hz hz4
  have hb := time_integral_bound E C 0 _ hC (by norm_num) (by norm_num)
    (fun w hw hw4 => by simpa using hE w hw hw4) z hz hz4
  simp only [Real.rpow_zero, mul_one, zero_add, div_one] at hb
  rw [norm_mul, norm_mul, norm_pow]
  conv_rhs => rhs; rhs; ring
  rw [Real.rpow_two]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
  ring
/-- A bounded exterior spatial expectation gives a quadratic Taylor error, which is little-o
of every power below two. No value at the origin is required. -/
theorem fusion_mixed_quadratic_time_error (E : ℂ → ℂ) (a : ℂ) (κ C : ℝ)
    (hC : 0 ≤ C) (hκ : κ < 2)
    (hE : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → ‖E z‖ ≤ C) :
    IsComplexLittleOAtZero κ (fun z => a * z * star z *
      (∫ t in Icc 0 1, (1 - t : ℝ) * E (t * z))) := by
  apply power_bound_littleO _ κ (2 - κ) (‖a‖ * C) (1 / 4) (by linarith) (by norm_num)
  intro z hz hz4
  have hb := time_integral_bound E C 0 _ hC (by norm_num) (by norm_num)
    (fun w hw hw4 => by simpa using hE w hw hw4) z hz hz4
  simp only [Real.rpow_zero, mul_one, zero_add, div_one] at hb
  rw [norm_mul, norm_mul, norm_mul, norm_star]
  conv_rhs => rhs; rhs; ring
  rw [Real.rpow_two]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
  ring

/-! # Uniform bounds on the signed exterior expectation -/

/-- The exterior rooted Taylor expectation is uniformly bounded by the preceding inverse moment. -/
theorem fusion_exteriorR1_expectation_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      Integrable (fun ω => (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball 0 (1 / 2))ᶜ,
          gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 ∂M ω)) P ∧
      ‖∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball 0 (1 / 2))ᶜ,
          gammaHalfKernel γ α₁ α₂ α₃ z x / (x - z) ^ 2 ∂M ω) ∂P‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] α₃ p hp
  refine ⟨16 * C, by positivity, ?_⟩
  intro z hz hz4
  let I := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
  have hIm : AEMeasurable I P := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _
  have hzunit : ∀ j : Fin 3, ‖(![z, 0, 1]) j‖ ≤ 1 := by
    intro j
    fin_cases j
    · change ‖z‖ ≤ 1; linarith
    · simp
    · simp
  have hib := hbound _ hzunit
  have hit := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hib
  have hmaj :=
    (integrable_toReal_of_lintegral_ne_top (hIm.pow_const _) hit).const_mul 16
  let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
  let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2
  have hf : Measurable f := (Complex.measurable_ofReal.comp
    ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)
  have hdom : ∀ᵐ ω ∂P, ‖((I ω ^ (-p - 1)).toReal : ℂ) * (∫ x in B, f x ∂M ω)‖ ≤
      16 * (I ω ^ (-p)).toReal := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    simpa only [show -p - 1 + 1 = -p by ring] using
      fusion_exterior_inverse_integral_bound γ α₁ α₂ α₃ (-p - 1) z hz4 _ hω.1 hω.2.lt_top hωz hω0 hω1
  refine ⟨hmaj.mono' ((Complex.measurable_ofReal.comp_aemeasurable (hIm.pow_const _).ennreal_toReal).mul ?_).aestronglyMeasurable hdom, ?_⟩
  · obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
    have he' : (fun ω => ∫ x, B.indicator f x ∂N ω) =ᵐ[P]
        (fun ω => ∫ x in B, f x ∂M ω) := by
      filter_upwards [he] with ω hω
      rw [hω, integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet.compl)]
    exact (fusion_measurable_integral_finite_family N hN hfN _
      ((hf.indicator Metric.isOpen_ball.measurableSet.compl).comp measurable_snd)).aemeasurable.congr he'
  refine le_trans (norm_integral_le_of_norm_le hmaj hdom) ?_
  rw [integral_const_mul, integral_toReal (hIm.pow_const _) (ae_lt_top' (hIm.pow_const _) hit)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hib).trans_eq (ENNReal.toReal_ofReal hC.le)

/-! # Uniform bounds on the signed exterior expectation -/

/-- The exterior rooted Taylor expectation is uniformly bounded by the preceding inverse moment. -/
theorem fusion_exteriorR2_expectation_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      Integrable (fun ω => ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
          (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω)) P ∧
      ‖∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
          (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω) ∂P‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] α₃ p hp
  refine ⟨16 * C, by positivity, ?_⟩
  intro z hz hz4
  let I := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
  have hIm : AEMeasurable I P := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _
  have hzunit : ∀ j : Fin 3, ‖(![z, 0, 1]) j‖ ≤ 1 := by
    intro j
    fin_cases j
    · change ‖z‖ ≤ 1; linarith
    · simp
    · simp
  have hib := hbound _ hzunit
  have hit := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hib
  have hmaj :=
    (integrable_toReal_of_lintegral_ne_top (hIm.pow_const _) hit).const_mul 16
  let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
  let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
  have hf : Measurable f := (Complex.measurable_ofReal.comp
    ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (measurable_const.prodMk measurable_id))).div (Complex.measurable_ofReal.comp ((measurable_id.sub_const z).norm.pow_const 2))
  have hdom : ∀ᵐ ω ∂P, ‖((I ω ^ (-p - 1)).toReal : ℂ) * (∫ x in B, f x ∂M ω)‖ ≤
      16 * (I ω ^ (-p)).toReal := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    simpa only [show -p - 1 + 1 = -p by ring] using
      fusion_exterior_mixed_inverse_integral_bound γ α₁ α₂ α₃ (-p - 1) z hz4 _ hω.1 hω.2.lt_top hωz hω0 hω1
  refine ⟨hmaj.mono' ((Complex.measurable_ofReal.comp_aemeasurable (hIm.pow_const _).ennreal_toReal).mul ?_).aestronglyMeasurable hdom, ?_⟩
  · obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
    have he' : (fun ω => ∫ x, B.indicator f x ∂N ω) =ᵐ[P]
        (fun ω => ∫ x in B, f x ∂M ω) := by
      filter_upwards [he] with ω hω
      rw [hω, integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet.compl)]
    exact (fusion_measurable_integral_finite_family N hN hfN _
      ((hf.indicator Metric.isOpen_ball.measurableSet.compl).comp measurable_snd)).aemeasurable.congr he'
  refine le_trans (norm_integral_le_of_norm_le hmaj hdom) ?_
  rw [integral_const_mul, integral_toReal (hIm.pow_const _) (ae_lt_top' (hIm.pow_const _) hit)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hib).trans_eq (ENNReal.toReal_ofReal hC.le)

/-! # Exterior comparison for the signed mass difference -/

/-- The signed exterior kernel has a first-order bound by the zero-insertion mass density. -/
theorem fusion_difference_exterior_kernel_bound (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (hx : 1 / 2 ≤ ‖x‖) :
    |fusionDifferenceKernel γ α₁ α₂ α₃ z x| ≤
      (2 * (|γ ^ 2 / 2| * max ((1 / 2) ^ (γ ^ 2 / 2 - 1))
        ((3 / 2) ^ (γ ^ 2 / 2 - 1)))) * ‖z‖ * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  let F := normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) /
    (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))
  have hF : 0 ≤ F := by simp [F, normPlus]; positivity
  conv_lhs => rhs; equals (‖x - z‖ ^ (γ ^ 2 / 2) - ‖x‖ ^ (γ ^ 2 / 2)) * F =>
    unfold fusionDifferenceKernel gammaHalfKernel
    simp only [sub_zero]
    ring
  rw [abs_mul, abs_of_nonneg hF]
  conv_rhs => rhs; equals ‖x‖ ^ (γ ^ 2 / 2) * F =>
    simp [gammaHalfKernel, sub_zero]
    ring
  exact (mul_le_mul_of_nonneg_right (fusion_difference_exterior_numerator _ z x hz hx) hF).trans_eq (by ring)
/-- The zero-insertion exterior density is controlled by the moving density. -/
theorem fusion_gammaHalfKernel_exterior_compare (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hz : ‖z‖ ≤ 1 / 4) (hx : 1 / 2 ≤ ‖x‖) :
    gammaHalfKernel γ α₁ α₂ α₃ 0 x ≤
      2 ^ (γ ^ 2 / 2) * gammaHalfKernel γ α₁ α₂ α₃ z x := by
  have hp : ‖x‖ ^ (γ ^ 2 / 2) ≤ 2 ^ (γ ^ 2 / 2) * ‖x - z‖ ^ (γ ^ 2 / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by
      have h := norm_sub_norm_le x z
      linarith) (by positivity)
  have hF : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) /
      (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂)) := by unfold normPlus; positivity
  unfold gammaHalfKernel
  simp only [sub_zero]
  convert mul_le_mul_of_nonneg_right hp hF using 1 <;> ring

/-! # The unrooted positive KRV mass segment -/

def fusionUnrootedSegment (γ α₁ α₂ α₃ t : ℝ) (z : ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal t * coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ +
    ENNReal.ofReal (1 - t) * coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃
/-- The segment inverse power is a measurable functional of its measure. -/
theorem fusionUnrootedSegment_measurable (γ α₁ α₂ α₃ t s : ℝ) (z : ℂ) :
    Measurable (fusionUnrootedSegment γ α₁ α₂ α₃ t z · ^ s) :=
  (((fusion_measurable_coulombMass γ _ _ α₃).const_mul _).add
    ((fusion_measurable_coulombMass γ _ _ α₃).const_mul _)).pow_const s
/-- The coincident zero-insertion mass is positive and finite almost surely. -/
theorem fusion_zeroMass_pos_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ≠ 0 ∧
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ≠ ⊤ := by
  filter_upwards [coulomb_mass_pos_finite_ae P X hX γ hγ hγ2 M hM ![0, 1] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all) ![α₁ - γ / 2, α₂] α₃ (by
    intro j
    fin_cases j
    · change α₁ - _ < _
      unfold Q
      linarith
    · exact hα₂) hα₃,
    gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM (α₁ - γ / 2) α₂ α₃,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω he h0 h1
  have hmass := coulombMass_at_zero_eq_rho γ (γ / 2) α₁ α₂ α₃ _ h0 h1
  simp only [← neg_div] at hmass
  rw [hmass, he]
  exact hω
/-- All nonpositive segment moments are uniformly bounded over the time interval and unit roots. -/
theorem fusionUnrootedSegment_inverse_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 1, ∀ z : ℂ, ‖z‖ ≤ 1 →
      (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p) ∂P) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] α₃ p hp
  refine ⟨C + C, by linarith, ?_⟩
  intro t ht z hz
  refine le_trans (lintegral_mono fun ω => fusion_convexMass_inverse_bound _ _ t _ ht (by linarith)) ?_
  rw [lintegral_add_left' ((gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _).pow_const _) _]
  exact le_of_le_of_eq (add_le_add (hb _ (by
    intro j; fin_cases j
    · exact hz
    · simp
    · simp)) (hb _ (by intro j; fin_cases j <;> simp))) (ENNReal.ofReal_add hC.le hC.le).symm

/-! # Measurability of signed spatial segment integrands -/

/-- Signed spatial integrals times segment inverse powers are measurable almost surely. -/
theorem fusion_segment_spatial_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ t s : ℝ) (z : ℂ) (f : ℂ → ℝ) (hf : Measurable f) :
    AEStronglyMeasurable (fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal *
      ∫ x, f x ∂M ω) P := by
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  exact (((fusionUnrootedSegment_measurable γ α₁ α₂ α₃ t s z).comp hN).ennreal_toReal.mul (fusion_measurable_real_integral_finite_family N hN hfN _ (hf.comp measurable_snd))).aestronglyMeasurable.congr (he.mono fun ω h => by
    simp [h])
/-- Spatial segment expectations are measurable in interpolation time. -/
theorem fusion_segment_time_expectation_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (z : ℂ) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (fun t : ℝ => ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal *
      (∫ x, f x ∂M ω) ∂P) := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  have heq : (fun t => ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal *
      (∫ x, f x ∂M ω) ∂P) =
      fun t => ∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (N ω) ^ s).toReal * (∫ x, f x ∂N ω) ∂P := by
    funext t
    apply integral_congr_ae
    filter_upwards [he] with ω h
    rw [h]
  exact heq ▸ ((((((ENNReal.measurable_ofReal.comp measurable_fst).mul (((fusion_measurable_coulombMass γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).comp hN).comp measurable_snd)).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_fst)).mul (((fusion_measurable_coulombMass γ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃).comp hN).comp measurable_snd))).pow_const s).ennreal_toReal).mul
    ((fusion_measurable_real_integral_finite_family N hN hfN _ (hf.comp measurable_snd)).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-! # Signed rooting for the positive KRV mass segment -/

/-- Rooting the unrooted segment gives exactly the two moving rooted endpoints. -/
theorem fusionUnrootedSegment_rooted_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ t : ℝ) (y z : ℂ) :
    ∀ᵐ ω ∂P, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ (y * z) (M ω)) =
      fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) := by
  filter_upwards [fusionPairMass_eq_rooted_ae true P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z,
    fusionPairMass_eq_rooted_ae false P X hX γ hγ hγ2 M hM α₁ α₂ α₃ y z] with ω h1 h0
  simp [fusionUnrootedSegment, fusionInterpolatedMass, h1, h0, fusionInsertion]
/-- The rooted inverse expectation is bounded uniformly at every spatial root. -/
theorem fusionUnrootedSegment_rooted_inverse_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ s : ℝ) (hs : s ≤ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ∀ u : ℂ,
      (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P) ≤ C := by
  obtain ⟨C, hC, hb⟩ := fusionInterpolatedMass_inverse_uniform P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs
  refine ⟨C, hC, ?_⟩
  intro t ht z hz hz1 u
  have he : (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P) =
      ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t (u / z) z (M ω) ^ s ∂P := by
    apply lintegral_congr_ae
    filter_upwards [fusionUnrootedSegment_rooted_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ t (u / z) z] with ω hω
    simpa only [div_mul_cancel₀ _ hz] using congrArg (· ^ s) hω
  exact he ▸ hb t ht _ z hz1
/-- An integrable signed reference observable can be rooted against the segment inverse power. -/
theorem fusion_segment_rooting {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (t : ℝ) (ht : t ∈ Icc 0 1) (s : ℝ) (hs : s < 0)
    (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4)
    (f : ℂ → ℝ) (hfm : Measurable f) (hfi : Integrable f gmcReferenceMeasure) :
    Integrable (fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal * (∫ x, f x ∂M ω)) P ∧
    Integrable (fun u => f u * (∫⁻ ω,
      fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P).toReal) gmcReferenceMeasure ∧
    (∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s).toReal * (∫ x, f x ∂M ω) ∂P) =
      ∫ u, f u * (∫⁻ ω,
        fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ s ∂P).toReal ∂gmcReferenceMeasure := by
  /- Finite endpoint masses make a negative segment power nonzero almost surely. -/
  have fusionUnrootedSegment_inverse_ne_zero_ae :
      ∀ᵐ ω ∂P, fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ s ≠ 0 := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4,
      fusion_zeroMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃] with ω hωz hω0
    intro he
    rcases ENNReal.rpow_eq_zero_iff.mp he with ⟨_, hp⟩ | ⟨ht, _⟩
    · linarith
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωz.2,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω0.2⟩ ht
  let G := (fusionUnrootedSegment γ α₁ α₂ α₃ t z · ^ s)
  have hG := fusionUnrootedSegment_measurable γ α₁ α₂ α₃ t s z
  obtain ⟨C, hC, hb⟩ := fusionUnrootedSegment_rooted_inverse_uniform P X hX γ hγ hγ2 M hM α₁ α₂ α₃ s hs.le
  have habs : (∫⁻ u, ENNReal.ofReal |f u| * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P) ∂gmcReferenceMeasure) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun u => mul_le_mul' le_rfl (hb t ht z hz (by linarith) u)) ?_
    exact lt_of_eq_of_lt (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (by fun_prop))) (ENNReal.mul_lt_top (by
      have h := hfi.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at h
      assumption) hC)
  exact fusion_rooted_real_integral P X hX γ hγ hγ2 M hM f hfm ((fusion_rooted_spatial_integrable P X hX γ hγ hγ2 M hM (fun u => (f u : ℂ))
    (Complex.measurable_ofReal.comp hfm) G hG
    (fusionUnrootedSegment_inverse_ne_zero_ae)
    (by simpa using habs)).mono fun ω h => by
    convert h.re using 1) G hG habs

/-! # Exact signed spatial scaling in the KRV formula -/

/-- The literal local rooted reference integral has the exact signed difference scaling. -/
theorem fusion_difference_reference_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ t s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    (∫ x in Metric.ball 0 (1 / 2), fusionDifferenceKernel γ α₁ α₂ α₃ z x *
      (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ x (M ω)) ^ s ∂P).toReal) =
      ‖z‖ ^ (2 + γ ^ 2 / 2 - γ * α₁) *
        ∫ y : ℂ, planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  let F := B.indicator (fun x : ℂ => fusionDifferenceKernel γ α₁ α₂ α₃ z x *
    (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ x (M ω)) ^ s ∂P).toReal)
  have hp : ∀ y : ℂ, F (y * z) = ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) *
      (planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
        fusionInterpolatedFactor P M γ α₁ α₂ α₃ s t y z) := by
    intro y
    by_cases hy : ‖y * z‖ < 1 / 2
    · have fusion_difference_kernel_scaled :
          fusionDifferenceKernel γ α₁ α₂ α₃ z (y * z) =
            ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) *
              planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y * ‖y * z - 1‖ ^ (-γ * α₂) := by
        rw [fusion_difference_kernel_local γ α₁ α₂ α₃ z (y * z) hy]
        have he : planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) z (y * z) =
            ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) * planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y := by
          unfold planarDifferenceKernel
          rw [show y * z - z = (y - 1) * z by ring, norm_mul, norm_mul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_sub (norm_pos_iff.mpr hz)]
          ring
        rw [he, mul_assoc]
      have hyB : y * z ∈ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hy
      simp only [F, Set.indicator_of_mem hyB,
        fusion_difference_kernel_scaled]
      have he : (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ (y * z) (M ω)) ^ s ∂P) =
          ∫⁻ ω, fusionInterpolatedMass γ α₁ α₂ α₃ t y z (M ω) ^ s ∂P := by
        apply lintegral_congr_ae
        filter_upwards [fusionUnrootedSegment_rooted_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ t y z] with ω hω
        rw [hω]
      simp only [he, fusionInterpolatedFactor, ite_eq_left hy]
      ring
    · have hyB : y * z ∉ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hy
      simp only [F, Set.indicator_of_notMem hyB, fusionInterpolatedFactor, ite_eq_right hy, mul_zero]
  /- Real spatial change of variables by a nonzero complex multiplier. -/
  have h : (∫ x : ℂ, F x) = ‖z‖ ^ 2 * ∫ y : ℂ, F (y * z) := by
    exact Complex.ofReal_inj.mp (by
      simpa [integral_complex_ofReal, Complex.ofReal_mul] using fusion_integral_mul_complex (fun x => (F x : ℂ)) z hz)
  rw [funext hp, integral_const_mul] at h
  conv_rhs => lhs; equals ‖z‖ ^ (2 : ℕ) * ‖z‖ ^ (γ ^ 2 / 2 - γ * α₁) =>
    symm
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
    congr 1
    ring
  rw [mul_assoc]
  exact Eq.trans (integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)).symm h

/-! # Bounding the exterior signed difference by one inverse moment -/

def fusionExteriorDifferenceConstant (γ : ℝ) : ℝ :=
  (2 * (|γ ^ 2 / 2| * max ((1 / 2 : ℝ) ^ (γ ^ 2 / 2 - 1))
    ((3 / 2 : ℝ) ^ (γ ^ 2 / 2 - 1)))) * (2 : ℝ) ^ (γ ^ 2 / 2)
/-- The exterior absolute spatial mass consumes one inverse order uniformly in time. -/
theorem fusion_difference_exterior_absolute_bound (γ α₁ α₂ α₃ t p : ℝ)
    (ht : t ∈ Icc 0 1) (hp : 0 ≤ p) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4)
    (μ : Measure ℂ) (hzμ : μ {z} = 0) (h0μ : μ {0} = 0) (h1μ : μ {1} = 0) :
    (∫⁻ x in (Metric.ball 0 (1 / 2))ᶜ,
      ENNReal.ofReal |fusionDifferenceKernel γ α₁ α₂ α₃ z x| ∂μ) *
        fusionUnrootedSegment γ α₁ α₂ α₃ t z μ ^ (-p - 1) ≤
      ENNReal.ofReal (fusionExteriorDifferenceConstant γ * ‖z‖) *
        fusionUnrootedSegment γ α₁ α₂ α₃ t z μ ^ (-p) := by
  let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
  let J := ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ
  let C := (2 : ℝ) ^ (γ ^ 2 / 2)
  let D := 2 * (|γ ^ 2 / 2| * max ((1 / 2) ^ (γ ^ 2 / 2 - 1))
    ((3 / 2) ^ (γ ^ 2 / 2 - 1)))
  have hD : 0 ≤ D := by positivity
  have hC : 0 ≤ C := by positivity
  have hC1 : 1 ≤ ENNReal.ofReal C := by
    apply (ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))).trans'
    norm_num
  have hJ0 : J ≤ coulombMass γ μ ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ := fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ 0 μ h0μ h0μ h1μ ▸ setLIntegral_le_lintegral _ _
  have hA : (∫⁻ x in B, ENNReal.ofReal |fusionDifferenceKernel γ α₁ α₂ α₃ z x| ∂μ) ≤
      ENNReal.ofReal (D * ‖z‖) * J := by
    calc
      _ ≤ ∫⁻ x in B, ENNReal.ofReal (D * ‖z‖ * gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
        exact ENNReal.ofReal_le_ofReal (fusion_difference_exterior_kernel_bound γ α₁ α₂ α₃ z x hz (by simpa [B, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx))
      _ = _ := by
        simp only [ENNReal.ofReal_mul (mul_nonneg hD (norm_nonneg _))]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  apply fusion_linear_inverse_mass_bound _ _ _ p hp
  refine le_trans hA ?_
  refine le_of_le_of_eq (mul_le_mul' le_rfl (fusion_convex_mass_majorant J _ _ _ t ht (by
    trans ENNReal.ofReal C * ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ
    · refine le_of_le_of_eq (b := ∫⁻ x in B, ENNReal.ofReal (C * gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) ?_ ?_
      · apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
        have hx' : 1 / 2 ≤ ‖x‖ := by simpa [B, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
        exact ENNReal.ofReal_le_ofReal (fusion_gammaHalfKernel_exterior_compare γ α₁ α₂ α₃ z x hz hx')
      simp only [ENNReal.ofReal_mul hC]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    exact fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z μ hzμ h0μ h1μ ▸ mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    (hJ0.trans (le_mul_of_one_le_left' hC1)))) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hD (norm_nonneg _))]
  congr 2
  dsimp only [fusionExteriorDifferenceConstant, D, C]
  ring

/-! # A uniform first-order exterior error for KRV -/

/-- The signed exterior expectation is integrable and uniformly of order the root displacement. -/
theorem fusion_difference_exterior_expectation_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      Integrable (fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball 0 (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω)) P ∧
      ‖∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball 0 (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC, hb⟩ := fusionUnrootedSegment_inverse_uniform P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
  let D := fusionExteriorDifferenceConstant γ
  have hD : 0 ≤ D := by dsimp [D, fusionExteriorDifferenceConstant]; positivity
  refine ⟨D * C, mul_nonneg hD hC.le, ?_⟩
  intro t ht z hz hz4
  let I := fun ω => fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω)
  let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
  let f := fusionDifferenceKernel γ α₁ α₂ α₃ z
  have hfm : Measurable f := by
    have hm : Measurable (fun x : ℂ => (z, x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp hm
  have hIm : AEMeasurable (fun ω => I ω ^ (-p)) P :=
    ((gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _).const_mul _ |>.add
      ((gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _).const_mul _)).pow_const _
  have hib := hb t ht z (by linarith)
  have hit := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hib
  have hmaj : Integrable (fun ω => (D * ‖z‖) * (I ω ^ (-p)).toReal) P :=
    (integrable_toReal_of_lintegral_ne_top hIm hit).const_mul _
  have hm := fusion_segment_spatial_aestronglyMeasurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ t (-p - 1) z
    (B.indicator f) (hfm.indicator Metric.isOpen_ball.measurableSet.compl)
  simp only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet.compl)] at hm
  have hd : ∀ᵐ ω ∂P, ‖(I ω ^ (-p - 1)).toReal * (∫ x in B, f x ∂M ω)‖ ≤
      (D * ‖z‖) * (I ω ^ (-p)).toReal := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4,
      fusion_zeroMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hzI h0I hωz hω0 hω1
    have hIf := fusion_convexMass_pos_finite _ _ t ht hzI.1 hzI.2 h0I.1 h0I.2
    have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero hIf.1 hIf.2)) (fusion_difference_exterior_absolute_bound γ α₁ α₂ α₃ t p ht hp z hz4 _ hωz hω0 hω1)
    change ((∫⁻ x in B, ENNReal.ofReal |f x| ∂M ω) * I ω ^ (-p - 1)).toReal ≤
      (ENNReal.ofReal (D * ‖z‖) * I ω ^ (-p)).toReal at hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hD (norm_nonneg z))] at hbound
    simp
    refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_lintegral_norm f) ENNReal.toReal_nonneg) ?_
    simpa [mul_comm] using hbound
  refine ⟨hmaj.mono' hm hd, ?_⟩
  refine le_trans (norm_integral_le_of_norm_le hmaj hd) ?_
  rw [integral_const_mul, integral_toReal hIm (ae_lt_top' hIm hit)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hib).trans_eq (ENNReal.toReal_ofReal hC.le))
    (mul_nonneg hD (norm_nonneg _))) ?_
  ring

/-! # Signed interpolation of the actual GMC inverse expectations -/

/-- The two finite GMC inverse expectations differ by the signed segment integral. -/
theorem fusion_mass_expectation_interpolation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (p : ℝ) (hp : 0 ≤ p) (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p) ∂P).toReal -
      (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal =
      -p * ∫ t in Icc 0 1, ∫ ω,
        (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
          (∫ x, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P := by
  let _ : IsProbabilityMeasure P := hX.1
  let a := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃
  let b := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
  have ha := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![-γ / 2, α₁, α₂] ![0, 0, 1] α₃
  have hb := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
  have hap := fusion_zeroMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃
  have hbp := fusion_gammaHalfMass_pos_finite_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ z hz hz4
  obtain ⟨C, _, hbound⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ2 M hM ![-γ / 2, α₁, α₂] α₃ p hp
  have hav : ∀ j : Fin 3, ‖(![0, 0, 1] : Fin 3 → ℂ) j‖ ≤ 1 := by intro j; fin_cases j <;> simp
  have hbv : ∀ j : Fin 3, ‖(![z, 0, 1]) j‖ ≤ 1 := by
    intro j; fin_cases j
    · change ‖z‖ ≤ 1; linarith
    · simp
    · simp
  have hat := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound _ hav)
  have hbt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound _ hbv)
  have hi := fusion_inverse_expectation_interpolation P (fun ω => (a ω).toReal) (fun ω => (b ω).toReal) p
    ha.ennreal_toReal.aestronglyMeasurable hb.ennreal_toReal.aestronglyMeasurable (by
      filter_upwards [hap, hbp] with ω haω hbω
      exact ⟨ENNReal.toReal_pos haω.1 haω.2, ENNReal.toReal_pos hbω.1 hbω.2⟩) (by
      simpa [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top (ha.pow_const _) hat) (by
      simpa [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top (hb.pow_const _) hbt)
  conv at hi => lhs; rhs; equals (∫⁻ ω, a ω ^ (-p) ∂P).toReal =>
    simpa [ENNReal.toReal_rpow] using integral_toReal (ha.pow_const _) (ae_lt_top' (ha.pow_const _) hat)
  conv at hi => lhs; lhs; equals (∫⁻ ω, b ω ^ (-p) ∂P).toReal =>
    simpa [ENNReal.toReal_rpow] using integral_toReal (hb.pow_const _) (ae_lt_top' (hb.pow_const _) hbt)
  rw [hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hap, hbp,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω haω hbω hωz hω0 hω1
  rw [← ENNReal.toReal_rpow]
  conv_rhs => rhs; lhs; lhs; equals t * (b ω).toReal + (1 - t) * (a ω).toReal =>
    rw [fusionUnrootedSegment, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbω.2)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top haω.2)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
    rfl
  rw [(fusion_difference_mass_integral γ α₁ α₂ α₃ z (M ω) hωz hω0 hω1 hbω.2 haω.2).2]
  ring

/-! # Negligibility of the signed KRV exterior error -/

/-! # Rooting and scaling the literal local mass difference -/

/-- The local signed mass difference has exactly the rescaled rooted segment integral. -/
theorem fusion_localDifference_rooting_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 + 1 / γ < α₁) (hα₁ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (p : ℝ) (hp : 0 ≤ p)
    (t : ℝ) (ht : t ∈ Icc 0 1) (z : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    (∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
      (∫ x in Metric.ball 0 (1 / 2), fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P) =
      ‖z‖ ^ (γ * (Q γ - α₁)) *
        ∫ y : ℂ, planarDifferenceKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
          fusionInterpolatedFactor P M γ α₁ α₂ α₃ (-p - 1) t y z := by
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hf : Measurable (fusionDifferenceKernel γ α₁ α₂ α₃ z) := by
    have hm : Measurable (fun x : ℂ => (z, x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp hm
  obtain ⟨hk, hβ, hβ2, _, _⟩ := fusion_difference_parameters γ α₁ hγ hlo hα₁
  have h := (fusion_segment_rooting P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃
    t ht (-p - 1) (by linarith) z hz hz4 (B.indicator (fusionDifferenceKernel γ α₁ α₂ α₃ z))
    (hf.indicator Metric.isOpen_ball.measurableSet) (fusion_difference_local_integrable γ α₁ α₂ α₃ hk hβ hβ2 z hz)).2.2
  conv at h => rhs; rhs; equals B.indicator (fun u => fusionDifferenceKernel γ α₁ α₂ α₃ z u *
    (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (gmcRootedMeasure γ u (M ω)) ^ (-p - 1) ∂P).toReal) =>
    funext u
    by_cases hu : u ∈ B
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu, zero_mul]
  rw [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at h
  rw [gmcReferenceMeasure_restrict_unit_chart B Metric.isOpen_ball.measurableSet
    (fun x hx => by
      have hx' := hx
      simp [B, Metric.mem_ball, dist_zero_right] at hx'
      linarith)] at h
  simp only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] at h
  rw [h, fusion_difference_reference_scaled P X hX γ hγ hγ2 M hM α₁ α₂ α₃ t _ z hz,
    ← fusion_exponent_eq γ α₁ hγ.ne']

end DOZZ.Proofs
