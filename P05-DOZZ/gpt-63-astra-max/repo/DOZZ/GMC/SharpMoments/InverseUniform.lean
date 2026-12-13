/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.SharpMoments.GluedFieldGaussian

@[expose] public noncomputable section

section

/-! # The circle-average field at a fixed radius as a Gaussian field

At each radius the circle average is a jointly measurable centered Gaussian field on the plane,
and every cutoff chaos mass is the corresponding continuum Wick mass against the reference
measure. Its covariance is the double circle average of the equator kernel, which on a bounded
chart is `log (1 / max ‖x - y‖ e^{-r})` up to a uniform constant, and which is nonnegative as soon
as the two circles stay within unit distance. These are the inputs for every Kahane comparison
of cutoff chaoses. -/

open MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

open CirclePotential

/-- The circle average at a fixed radius is a jointly measurable centered Gaussian field. -/
theorem circleAverage_isCenteredGaussianField
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) :
    IsCenteredGaussianField P (fun ω x => Xc ω x r) :=
  ⟨hXc.1 r, fun _ x => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
    (fun i => (x i, r))⟩

/-- A cutoff chaos mass on a measurable set is the continuum Wick mass of the circle field
against the restricted reference measure. -/
theorem regularizedGMC_apply_eq_fieldChaosMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) (ω : Ω) :
    regularizedGMC P Xc γ r ω A =
      fieldChaosMass P (fun ω x => Xc ω x r) (gmcReferenceMeasure.restrict A)
        (fun _ => 1) γ ω := by
  let _ := hX.1
  rw [regularizedGMC_mass_eq_wick_lintegral P X Xc hXc γ r A hA ω, fieldChaosMass]
  apply lintegral_congr
  intro x
  simp [gmcCircleWickDensity]

/-- A weighted cutoff chaos mass on a measurable set is the continuum Wick mass of the circle
field with that weight against the restricted reference measure. -/
theorem regularizedGMC_weighted_eq_fieldChaosMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) (w : ℂ → ℝ≥0) (hw : Measurable w) (ω : Ω) :
    (∫⁻ x in A, (w x : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) =
      fieldChaosMass P (fun ω x => Xc ω x r) (gmcReferenceMeasure.restrict A) w γ ω := by
  let _ := hX.1
  have hW : Measurable (gmcCircleWickDensity P Xc γ r ω) :=
    (measurable_gmcCircleWickDensity P X Xc hXc γ r).comp
      (measurable_const.prodMk measurable_id)
  rw [regularizedGMC_eq_reference_withDensity_PositiveRoot P X Xc hXc γ r ω, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ hW (by fun_prop), fieldChaosMass]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, gmcCircleWickDensity]
  ac_rfl

/-- The covariance of two circle averages at a common radius is the double circle average of
the equator kernel. -/
theorem circleField_covariance_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (x y : ℂ) (r : ℝ) :
    ∫ ω, Xc ω x r * Xc ω y r ∂P = circleKernel x r y r :=
  isCircleAverage_covariance P X hX Xc hXc x y r r

/-- On a bounded chart the circle covariance is at most `log (1 / max ‖x - y‖ e^{-r})` plus the
uniform chart remainder. -/
theorem circleField_covariance_le_log
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∫ ω, Xc ω x r * Xc ω y r ∂P ≤
      Real.log (1 / max ‖x - y‖ (Real.exp (-r))) + (Real.log 3 + 2 * Real.log (1 + R)) := by
  rw [circleField_covariance_eq P X hX Xc hXc x y r]
  have h := abs_circleKernel_sub_log_le R hR x y hx hy r r hr hr
  grind

/-- On a bounded chart the circle covariance is at least `log (1 / max ‖x - y‖ e^{-r})` minus the
uniform chart remainder. -/
theorem circleField_covariance_ge_log
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    Real.log (1 / max ‖x - y‖ (Real.exp (-r))) - (Real.log 3 + 2 * Real.log (1 + R)) ≤
      ∫ ω, Xc ω x r * Xc ω y r ∂P := by
  rw [circleField_covariance_eq P X hX Xc hXc x y r]
  have h := abs_circleKernel_sub_log_le R hR x y hx hy r r hr hr
  grind

/-- Circle covariances are nonnegative as soon as the two circles stay within unit distance. -/
theorem circleField_covariance_nonneg
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (x y : ℂ) (r : ℝ)
    (hclose : ‖x - y‖ + 2 * Real.exp (-r) ≤ 1) :
    0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P := by
  rw [circleField_covariance_eq P X hX Xc hXc x y r, circleKernel_eq]
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hreg : 0 ≤ regAvg y r := by
    unfold regAvg
    have hI : CircleIntegrable (fun v => Real.log (normPlus v)) y (Real.exp (-r)) :=
      continuous_log_normPlus.continuousOn.circleIntegrable'
    have := Real.circleAverage_mono (circleIntegrable_const 0 y _) hI
      (fun v _ => log_normPlus_nonneg v)
    rwa [Real.circleAverage_const] at this
  have hpoint : ∀ u ∈ Metric.sphere x |Real.exp (-r)|, 0 ≤ innerPot y r u := by
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
    have huy : ‖u - y‖ ≤ 1 := by
      have := norm_sub_le_norm_sub_add_norm_sub u x y
      linarith
    have hlog :=
      Real.log_nonpos (le_max_of_le_right ha.le) (max_le huy (by linarith [norm_nonneg (x - y)]))
    unfold innerPot
    linarith [log_normPlus_nonneg u]
  have := Real.circleAverage_mono (circleIntegrable_const 0 x _) (continuous_innerPot y r).continuousOn.circleIntegrable' hpoint
  rwa [Real.circleAverage_const] at this

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! # Reverse Jensen for negative powers and bounded-cutoff inverse moments

For a finite nonzero measure `ν` and `q > 0`, Hölder's inequality with the two factors `f ^ a`
and `f ^ (-a)` for `a = q / (q + 1)` bounds the `(-q)`-th power of `∫ f dν` by
`ν univ ^ (-q - 1) * ∫ f ^ (-q) dν`. Applied pointwise in the sample to the Wick density of the
regularized GMC, and combined with the exact Gaussian moments of the Wick density, this bounds
every inverse moment of the cutoff mass of a set of positive finite reference mass.
-/

/-- Algebraic rearrangement of the Hölder bound into the reverse Jensen inequality. -/
theorem reverseJensen_rearrange (N J I : ℝ≥0∞) (q : ℝ) (hq : 0 < q)
    (hN0 : N ≠ 0) (hNt : N ≠ ⊤) (hJt : J ≠ ⊤)
    (h : N ≤ J ^ (q / (q + 1)) * I ^ (1 / (q + 1))) :
    J ^ (-q) ≤ N ^ (-q - 1) * I := by
  have hq1 : 0 < q + 1 := by linarith
  have h1 : N ^ (q + 1) ≤ J ^ q * I := by
    have h2 := ENNReal.rpow_le_rpow h hq1.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hq1.ne', one_div_mul_cancel hq1.ne', ENNReal.rpow_one] at h2
  rw [show -q - 1 = -(q + 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
  calc (J ^ q)⁻¹ = (N ^ (q + 1))⁻¹ * N ^ (q + 1) * (J ^ q)⁻¹ := by
        rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN0) hNt).ne' (ENNReal.rpow_ne_top_of_nonneg hq1.le hNt), one_mul]
    _ ≤ (N ^ (q + 1))⁻¹ * (J ^ q * I) * (J ^ q)⁻¹ := by gcongr
    _ = (N ^ (q + 1))⁻¹ * I * (J ^ q * (J ^ q)⁻¹) := by ring
  rw [ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (by
    rintro rfl
    rw [ENNReal.zero_rpow_of_pos (div_pos hq hq1), zero_mul] at h
    exact hN0 (le_zero_iff.mp h))) hJt).ne' (ENNReal.rpow_ne_top_of_nonneg hq.le hJt), mul_one]

/-- Reverse Jensen for negative powers: for a finite nonzero measure, the `(-q)`-th power of the
integral is at most `ν univ ^ (-q-1)` times the integral of the `(-q)`-th power. -/
theorem ennreal_lintegral_rpow_neg_le
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (f : S → ℝ≥0∞) (hf : AEMeasurable f ν) (q : ℝ) (hq : 0 < q) :
    (∫⁻ x, f x ∂ν) ^ (-q) ≤ ν Set.univ ^ (-q - 1) * ∫⁻ x, f x ^ (-q) ∂ν := by
  /- Hölder step of reverse Jensen: if `f` is almost everywhere finite and nonzero, then
`ν univ ≤ (∫ f)^(q/(q+1)) * (∫ f^(-q))^(1/(q+1))`. -/
  have reverseJensen_measure_univ_le_holder (h0 : ∀ᵐ x ∂ν, f x ≠ 0) (htop : ∀ᵐ x ∂ν, f x ≠ ⊤) :
      ν Set.univ ≤
        (∫⁻ x, f x ∂ν) ^ (q / (q + 1)) * (∫⁻ x, f x ^ (-q) ∂ν) ^ (1 / (q + 1)) := by
    have hq1 : 0 < q + 1 := by linarith
    have hone : ∀ᵐ x ∂ν, f x ^ (q / (q + 1)) * (f x ^ (-q)) ^ (1 / (q + 1)) = 1 := by
      filter_upwards [h0, htop] with x hx0 hxt
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hx0 hxt]
      conv_lhs => arg 2; equals 0 =>
        field_simp
        ring
      rw [ENNReal.rpow_zero]
    refine le_of_eq_of_le lintegral_one.symm ?_
    exact le_of_eq_of_le (lintegral_congr_ae (hone.mono fun _ hx => hx.symm)) (ENNReal.lintegral_mul_norm_pow_le hf (hf.pow_const (-q)) (div_nonneg hq.le hq1.le) (div_nonneg zero_le_one hq1.le) (by grind))
  have hN0 : ν Set.univ ≠ 0 := fun h => hν (Measure.measure_univ_eq_zero.mp h)
  have hNt : ν Set.univ ≠ ⊤ := measure_ne_top ν _
  by_cases hI : ∫⁻ x, f x ^ (-q) ∂ν = ⊤
  · rw [hI, ENNReal.mul_top (by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hN0 h
    · exact hNt h)]
    exact le_top
  by_cases hJ : ∫⁻ x, f x ∂ν = ⊤
  · rw [hJ, ENNReal.top_rpow_of_neg (by linarith)]
    exact zero_le
  exact reverseJensen_rearrange _ _ _ q hq hN0 hNt hJ
    (reverseJensen_measure_univ_le_holder (by
      filter_upwards [ae_lt_top' (hf.pow_const _) hI] with x hx hx0
      rw [hx0, ENNReal.zero_rpow_of_neg (by linarith)] at hx
      exact lt_irrefl _ hx) (by
      filter_upwards [ae_lt_top' hf hJ] with x hx using hx.ne))

/-- At a fixed cutoff, every inverse moment of the cutoff mass of a set of positive finite
reference mass is bounded by the reference mass and the largest circle variance on the set. -/
theorem regularizedGMC_inverse_moment_le_variance
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r q V : ℝ) (hq : 0 < q)
    (A : Set ℂ) (hA : MeasurableSet A) (hA0 : gmcReferenceMeasure A ≠ 0)
    (hAtop : gmcReferenceMeasure A ≠ ⊤)
    (hV : ∀ x ∈ A, gaussianVariance P (fun ω => Xc ω x r) ≤ V) :
    ∫⁻ ω, (regularizedGMC P Xc γ r ω A) ^ (-q) ∂P ≤
      (gmcReferenceMeasure A) ^ (-q) * ENNReal.ofReal (Real.exp (γ ^ 2 * (q ^ 2 + q) / 2 * V)) := by
  have hP := hX.1
  trans (gmcReferenceMeasure A) ^ (-q - 1) *
    ∫⁻ ω, ∫⁻ x in A, (gmcCircleWickDensity P Xc γ r ω x) ^ (-q)
      ∂gmcReferenceMeasure ∂P
  · have reverseJensen_mass_rpow_neg_le (ω : Ω) :
        (regularizedGMC P Xc γ r ω A) ^ (-q) ≤
          (gmcReferenceMeasure A) ^ (-q - 1) *
            ∫⁻ x in A, (gmcCircleWickDensity P Xc γ r ω x) ^ (-q) ∂gmcReferenceMeasure := by
      have hfin : IsFiniteMeasure (gmcReferenceMeasure.restrict A) :=
        ⟨by simpa using hAtop.lt_top⟩
      have hν0 : gmcReferenceMeasure.restrict A ≠ 0 := by
        intro h
        apply hA0
        rw [← Measure.restrict_apply_univ, h]
        rfl
      have hW : AEMeasurable (gmcCircleWickDensity P Xc γ r ω)
          (gmcReferenceMeasure.restrict A) :=
        ((measurable_gmcCircleWickDensity P X Xc hXc γ r).comp
          (measurable_const.prodMk measurable_id)).aemeasurable
      rw [regularizedGMC_mass_eq_wick_lintegral P X Xc hXc γ r A hA ω]
      have h := ennreal_lintegral_rpow_neg_le (gmcReferenceMeasure.restrict A) hν0 _ hW q hq
      rwa [Measure.restrict_apply_univ] at h
    exact le_of_le_of_eq (lintegral_mono (reverseJensen_mass_rpow_neg_le)) (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.mpr hA0) hAtop))
  refine le_of_le_of_eq (b := (gmcReferenceMeasure A) ^ (-q - 1) *
    (ENNReal.ofReal (Real.exp (γ ^ 2 * (q ^ 2 + q) / 2 * V)) * gmcReferenceMeasure A)) ?_ ?_
  · gcongr
    /- Integrating the Wick density moments over a set on which the circle variance is bounded by
`V` bounds the double integral of the `(-q)`-th power of the Wick density. -/
    have hP : IsProbabilityMeasure P := hX.1
    have hfin : IsFiniteMeasure (gmcReferenceMeasure.restrict A) :=
      ⟨by simpa using hAtop.lt_top⟩
    have hmeas : Measurable (Function.uncurry fun (ω : Ω) (x : ℂ) =>
        (gmcCircleWickDensity P Xc γ r ω x) ^ (-q)) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (measurable_gmcCircleWickDensity P X Xc hXc γ r)
    rw [lintegral_lintegral_swap hmeas.aemeasurable, ← setLIntegral_const _ _]
    apply setLIntegral_mono' hA
    intro x hx
    rw [gmcCircleWickDensity_moment P X hX Xc hXc γ r (-q) x]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    conv_lhs => arg 1; equals γ ^ 2 * (q ^ 2 + q) / 2 => ring
    bound
  conv_rhs => arg 1; equals gmcReferenceMeasure A ^ (-q - 1) * gmcReferenceMeasure A =>
    trans gmcReferenceMeasure A ^ (-q - 1) * gmcReferenceMeasure A ^ (1 : ℝ)
    · trans gmcReferenceMeasure A ^ ((-q - 1) + 1)
      · ring
      exact ENNReal.rpow_add _ _ hA0 hAtop
    simp
  ring

/-! # Laplace transforms of cutoff masses and their small-value tails

The small-deviation recursion for the cutoff reference mass is run on its Laplace transform
`x ↦ E exp (-eˣ M_r(A))`, which is bounded by one and antitone in `x`. This file records its basic
properties, the conversion between Laplace transforms, small-value probabilities and negative
moments, and the a-priori bound strictly below one that Paley–Zygmund gives uniformly in the
cutoff. -/

/-- Laplace transform of the cutoff mass of `A` at level `exp x`. -/
def cutoffLaplace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (A : Set ℂ) (x : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(Real.exp x) * (regularizedGMC P Xc γ r ω A).toReal) ∂P

theorem measurable_regularizedGMC_apply_toReal
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) :
    Measurable (fun ω => (regularizedGMC P Xc γ r ω A).toReal) :=
  ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe hA).comp (regularizedGMC_measurable P X hX Xc hXc γ r))

theorem cutoffLaplace_integrand_le_one (s m : ℝ) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    Real.exp (-s * m) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith)

theorem integrable_cutoffLaplace_integrand
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun ω => Real.exp (-s * (regularizedGMC P Xc γ r ω A).toReal)) P := by
  let _ : IsProbabilityMeasure P := hX.1
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
  · exact (Real.measurable_exp.comp ((measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r
      A hA).const_mul _)).aestronglyMeasurable
  · simpa using cutoffLaplace_integrand_le_one s _ hs ENNReal.toReal_nonneg

theorem cutoffLaplace_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (A : Set ℂ) (x : ℝ) :
    0 ≤ cutoffLaplace P Xc γ r A x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem cutoffLaplace_le_one
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (A : Set ℂ) (x : ℝ) :
    cutoffLaplace P Xc γ r A x ≤ 1 := by
  let _ : IsProbabilityMeasure P := hX.1
  unfold cutoffLaplace
  refine le_of_le_of_eq (b := ∫ _ω, 1 ∂P) ?_ ?_
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (integrable_const 1) (Eventually.of_forall fun ω => ?_)
    exact cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le ENNReal.toReal_nonneg
  simp

theorem cutoffLaplace_antitone
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) :
    Antitone (cutoffLaplace P Xc γ r A) := by
  intro x y hxy
  unfold cutoffLaplace
  refine integral_mono (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r A hA _
    (Real.exp_pos y).le) (integrable_cutoffLaplace_integrand P X hX Xc hXc γ r A hA _
    (Real.exp_pos x).le) (fun ω => ?_)
  gcongr

/-- Small values of a nonnegative random variable cost at most `e` times its Laplace transform at
the reciprocal level. -/
theorem measure_toReal_le_le_exp_mul_laplace
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → ℝ) (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω) (x : ℝ) :
    P {ω | m ω ≤ Real.exp (-x)} ≤
      ENNReal.ofReal (Real.exp 1 * ∫ ω, Real.exp (-Real.exp x * m ω) ∂P) := by
  have hint : Integrable (fun ω => Real.exp (-Real.exp x * m ω)) P := by
    refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp
      (hm.const_mul _)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simpa using cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le (hm0 ω)
  have hset : MeasurableSet {ω | m ω ≤ Real.exp (-x)} := measurableSet_le hm measurable_const
  have hpoint : ∀ ω, {ω | m ω ≤ Real.exp (-x)}.indicator 1 ω ≤
      Real.exp 1 * Real.exp (-Real.exp x * m ω) := by
    intro ω
    by_cases hω : m ω ≤ Real.exp (-x)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | m ω ≤ Real.exp (-x)} from hω), Pi.one_apply,
        ← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hmul :=
        mul_le_mul_of_nonneg_left hω (Real.exp_pos x).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | m ω ≤ Real.exp (-x)} from hω)]
      positivity
  conv_lhs => equals ENNReal.ofReal (∫ ω, {ω | m ω ≤ Real.exp (-x)}.indicator 1 ω ∂P) =>
    rw [integral_indicator_one hset, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  exact integral_mono ((integrable_const 1).indicator hset) (hint.const_mul _) hpoint

/-- Gaussian-type negative moments give Gaussian small-value tails (Chernoff). -/
theorem measure_le_exp_neg_of_negMoment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y P) (a b : ℝ) (hb : 0 < b)
    (hmom : ∀ q : ℝ, 0 < q → ∫⁻ ω, Y ω ^ (-q) ∂P ≤ ENNReal.ofReal (Real.exp (a * q + b * q ^ 2)))
    (t : ℝ) (ht : a < t) :
    P {ω | Y ω ≤ ENNReal.ofReal (Real.exp (-t))} ≤
      ENNReal.ofReal (Real.exp (-(t - a) ^ 2 / (4 * b))) := by
  set q : ℝ := (t - a) / (2 * b) with hqdef
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  refine le_trans (measure_mono (by
    intro ω hω
    have h1 : (ENNReal.ofReal (Real.exp (-t))) ^ (-q) ≤ Y ω ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hω hq.le)
    have h2 : (ENNReal.ofReal (Real.exp (-t))) ^ (-q) = ENNReal.ofReal (Real.exp (q * t)) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring
    rwa [h2] at h1)) ?_
  trans (∫⁻ ω, Y ω ^ (-q) ∂P) / ENNReal.ofReal (Real.exp (q * t))
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact mul_meas_ge_le_lintegral₀ (hY.pow_const (-q)) (ENNReal.ofReal (Real.exp (q * t)))
  refine le_of_le_of_eq (b := ENNReal.ofReal (Real.exp (a * q + b * q ^ 2)) / ENNReal.ofReal (Real.exp (q * t))) ?_ ?_
  · gcongr
    exact hmom q hq
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2
  rw [hqdef]
  field_simp
  ring

/-! # Exact scaling of cutoff Laplace transforms

On the exact logarithmic chart, the cutoff mass of a subdisk `B(a, cR)` has the law of
`c² e^{γ w - γ² log(1/c)/2}` times the mass of `B(0, R)` at the coarser cutoff, with an independent
Gaussian `w` of variance `log (1/c)`. For Laplace transforms in the logarithmic level this is a
Gaussian average of shifted reference Laplace transforms. -/

/-- The Laplace transform of a subdisk mass is a Gaussian average of shifted reference Laplace
transforms at the source cutoff. -/
theorem cutoffLaplace_affine_ball_scaling
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {a : ℂ} {c R r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) (y : ℝ) :
    cutoffLaplace P Xc γ (r - Real.log c) (Metric.ball a (c * R)) y =
      ∫ w, cutoffLaplace P Xc γ r (Metric.ball 0 R)
        (y + 2 * Real.log c + γ ^ 2 / 2 * Real.log c + γ * w)
        ∂gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩ := by
  classical
  let G := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let _ : IsProbabilityMeasure P := hX.1
  let _ : IsProbabilityMeasure G := by
    simpa [G] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
  let _ : IsProbabilityMeasure (P.prod G) := inferInstance
  let scaleFactor : ℝ → ℝ := fun w =>
    c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  have hscale : Measurable scaleFactor := by
    fun_prop
  let t : Ω → Fin 1 → ℝ := fun ω _ =>
    (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let s : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    scaleFactor q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal
  have hLaw := regularizedGMC_affine_openBall_mass_law_CutoffScale P X hX γ Xc hXc
    (a := a) (c := c) (R := R) hc hc1 hR hRsmall hTsmall hsourceCut htargetCut
  have hball0 : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
  let ψ : (Fin 1 → ℝ) → ℝ := fun v => Real.exp (-Real.exp y * v 0)
  have hψ : Measurable ψ := by
    fun_prop
  -- Integrals of `ψ` against the two equal laws agree.
  have hint : Integrable (fun q : Ω × ℝ => Real.exp (-(Real.exp y) * (scaleFactor q.2 *
      (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal))) (P.prod G) := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun q => ?_)
    · exact (Real.measurable_exp.comp (((hscale.comp measurable_snd).mul
        ((measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r _ hball0).comp
          measurable_fst)).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply cutoffLaplace_integrand_le_one _ _ (Real.exp_pos y).le
      positivity
  conv_lhs => equals ∫ v, ψ v ∂Measure.map t P =>
    rw [integral_map (Measurable.aemeasurable (by
      rw [measurable_pi_iff]
      intro _
      exact measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ _ _ Metric.isOpen_ball.measurableSet)) hψ.aestronglyMeasurable]
    rfl
  conv_lhs => rw [hLaw]
  rw [integral_map (Measurable.aemeasurable (by
    rw [measurable_pi_iff]
    intro _
    exact (hscale.comp measurable_snd).mul
      ((measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r _ hball0).comp measurable_fst))) hψ.aestronglyMeasurable,
    integral_prod_symm (μ := P) (ν := G) _ hint]
  apply integral_congr_ae
  filter_upwards [] with w
  apply integral_congr_ae
  filter_upwards [] with ω
  congr 1
  conv_rhs => lhs; rhs; equals Real.exp y * scaleFactor w =>
    symm
    dsimp [scaleFactor]
    rw [show c ^ 2 = Real.exp (2 * Real.log c) by
          rw [show 2 * Real.log c = Real.log c + Real.log c by ring, Real.exp_add,
            Real.exp_log hc]
          ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  ring

/-! # Gaussian decay of cutoff Laplace transforms at bounded cutoff

At a cutoff in a bounded range, the circle variance on a reference ball is bounded uniformly by the
chart constant, so every inverse moment of the cutoff mass has Gaussian growth in the order. The
Chernoff bound turns this into a Gaussian small-value tail, which gives Gaussian decay in the
logarithmic level of the Laplace transform of the cutoff mass, with constants uniform in the
cutoff. -/

/-! ### Real-variable estimates -/

/-- Real-variable core. For `b > 0` there are constants `A` and `c > 0`, depending only on `a` and
`b`, such that every `L ≤ 1` which is at most the Gaussian tail
`exp (-(x / 2 - a) ^ 2 / (4 * b))` plus the double exponential `exp (-exp (x / 2))` whenever
`a < x / 2` satisfies `L ≤ A * exp (-c * x ^ 2)` for all `x ≥ 0`. -/
theorem laplaceBase_real_core (a b : ℝ) (hb : 0 < b) :
    ∃ A c : ℝ, 0 < c ∧ ∀ L x : ℝ, 0 ≤ x → L ≤ 1 →
      (a < x / 2 → L ≤ Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) + Real.exp (-Real.exp (x / 2))) →
      L ≤ A * Real.exp (-c * x ^ 2) := by
  have hb32 : 0 < 1 / (32 * b) := by positivity
  set c : ℝ := min (1 / (32 * b)) (1 / 8)
  have hc0 : 0 < c := lt_min hb32 (by norm_num)
  have hc1 : c ≤ 1 / (32 * b) := min_le_left _ _
  have hc2 : c ≤ 1 / 8 := min_le_right _ _
  refine ⟨Real.exp (a ^ 2 / (4 * b)) + 1 + Real.exp (c * (2 * a) ^ 2), c, hc0,
    fun L x hx hL h => ?_⟩
  set E : ℝ := Real.exp (-c * x ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  by_cases hax : a < x / 2
  · have h1 := h hax
    /- A shifted Gaussian is bounded by a constant multiple of a Gaussian of smaller variance. -/
    have h2 :
        Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) ≤
          Real.exp (a ^ 2 / (4 * b)) * Real.exp (-(x ^ 2 / (32 * b))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h : a ^ 2 / (4 * b) + -(x ^ 2 / (32 * b)) - (-(x / 2 - a) ^ 2 / (4 * b)) =
          (x - 4 * a) ^ 2 / (32 * b) := by
        field_simp
        ring
      have h2 : 0 ≤ (x - 4 * a) ^ 2 / (32 * b) := by positivity
      linarith
    /- The double exponential `exp (-exp (x / 2))` has Gaussian decay, since `exp y ≥ y ^ 2 / 2`. -/
    have h3 : Real.exp (-Real.exp (x / 2)) ≤ Real.exp (-(x ^ 2 / 8)) := by
      refine Real.exp_le_exp.mpr ?_
      have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith)
      linarith
    have h4 : Real.exp (-(x ^ 2 / (32 * b))) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hc1 (sq_nonneg x)
      have e : 1 / (32 * b) * x ^ 2 = x ^ 2 / (32 * b) := by ring
      linarith
    have h5 : Real.exp (-(x ^ 2 / 8)) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hc2 (sq_nonneg x)
      have e : 1 / 8 * x ^ 2 = x ^ 2 / 8 := by ring
      linarith
    have h6 : Real.exp (a ^ 2 / (4 * b)) * Real.exp (-(x ^ 2 / (32 * b))) ≤
        Real.exp (a ^ 2 / (4 * b)) * E :=
      mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    have h7 : 0 ≤ Real.exp (c * (2 * a) ^ 2) * E := (mul_pos (Real.exp_pos _) hE0).le
    linarith
  · have hxa : x ≤ 2 * a := by linarith
    have hx2 : x ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ hx hxa 2
    have h1 : 1 ≤ Real.exp (c * (2 * a) ^ 2) * E := by
      rw [hE, ← Real.exp_add]
      apply Real.one_le_exp
      have hmul := mul_nonneg hc0.le (sub_nonneg.mpr hx2)
      linarith
    have h2 : 0 ≤ Real.exp (a ^ 2 / (4 * b)) * E := (mul_pos (Real.exp_pos _) hE0).le
    linarith

/-! ### From small-value tails to the Laplace transform -/

/-- A nonnegative variable `m` has Laplace transform at level `exp x` at most the probability that
`m ≤ exp (-(x / 2))` plus the double exponential `exp (-exp (x / 2))`. -/
theorem laplaceBase_integral_le_measureReal_add
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → ℝ) (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω) (x : ℝ) :
    ∫ ω, Real.exp (-Real.exp x * m ω) ∂P ≤
      P.real {ω | m ω ≤ Real.exp (-(x / 2))} + Real.exp (-Real.exp (x / 2)) := by
  have hset : MeasurableSet {ω | m ω ≤ Real.exp (-(x / 2))} :=
    measurableSet_le hm measurable_const
  have hint : Integrable (fun ω => Real.exp (-Real.exp x * m ω)) P := by
    refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp
      (hm.const_mul _)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simpa using cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le (hm0 ω)
  have hind : Integrable ({ω | m ω ≤ Real.exp (-(x / 2))}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hset
  have hpoint : ∀ ω, Real.exp (-Real.exp x * m ω) ≤
      {ω | m ω ≤ Real.exp (-(x / 2))}.indicator 1 ω + Real.exp (-Real.exp (x / 2)) := by
    intro ω
    have hpos : 0 < Real.exp (-Real.exp (x / 2)) := Real.exp_pos _
    by_cases hω : m ω ≤ Real.exp (-(x / 2))
    · rw [Set.indicator_of_mem (show ω ∈ {ω | m ω ≤ Real.exp (-(x / 2))} from hω), Pi.one_apply]
      have h1 := cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le (hm0 ω)
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | m ω ≤ Real.exp (-(x / 2))} from hω), zero_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul :=
        mul_lt_mul_of_pos_left (not_le.mp hω) (Real.exp_pos x)
      rw [← Real.exp_add] at hmul
      conv at hmul => lhs; rhs; equals x / 2 => ring
      linarith
  refine le_of_le_of_eq (b := ∫ ω, ({ω | m ω ≤ Real.exp (-(x / 2))}.indicator 1 ω +
    Real.exp (-Real.exp (x / 2))) ∂P) ?_ ?_
  · exact integral_mono hint (hind.add (integrable_const _)) hpoint
  simp [integral_add hind (integrable_const _), integral_indicator_one hset]

/-- For an almost surely finite `Y`, the event that the real part is at most `ε` is almost
surely contained in the event `Y ≤ ofReal ε`. -/
theorem laplaceBase_measure_toReal_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ≥0∞) (hY : ∀ᵐ ω ∂P, Y ω ≠ ⊤)
    (ε : ℝ) (hε : 0 ≤ ε) :
    P {ω | (Y ω).toReal ≤ ε} ≤ P {ω | Y ω ≤ ENNReal.ofReal ε} := by
  refine measure_mono_ae ?_
  filter_upwards [hY] with ω hω h
  exact (ENNReal.le_ofReal_iff_toReal_le hω hε).mpr h

/-- Gaussian-type negative moments of the cutoff mass of `A` bound its Laplace transform at level
`exp x`, once `a < x / 2`, by the Chernoff small-value tail plus the double exponential. -/
theorem laplaceBase_cutoffLaplace_le_of_negMoment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) (a b : ℝ) (hb : 0 < b)
    (hmom : ∀ q : ℝ, 0 < q → ∫⁻ ω, (regularizedGMC P Xc γ r ω A) ^ (-q) ∂P ≤
      ENNReal.ofReal (Real.exp (a * q + b * q ^ 2)))
    (x : ℝ) (hx : a < x / 2) :
    cutoffLaplace P Xc γ r A x ≤
      Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) + Real.exp (-Real.exp (x / 2)) := by
  have hP := hX.1
  have hLaplace := laplaceBase_integral_le_measureReal_add P _
    (measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r A hA)
    (fun _ => ENNReal.toReal_nonneg) x
  have hchernoff := measure_le_exp_neg_of_negMoment P _ ((Measure.measurable_coe hA).comp (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable a b hb hmom (x / 2) hx
  have hae : ∀ᵐ ω ∂P, regularizedGMC P Xc γ r ω A ≠ ⊤ := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    exact measure_ne_top _ _
  have hsub := laplaceBase_measure_toReal_le P _ hae (Real.exp (-(x / 2))) (Real.exp_pos _).le
  have htail : P.real {ω | (regularizedGMC P Xc γ r ω A).toReal ≤ Real.exp (-(x / 2))} ≤
      Real.exp (-(x / 2 - a) ^ 2 / (4 * b)) := le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub.trans hchernoff)) (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  unfold cutoffLaplace
  linarith

/-- On a set of positive finite reference mass where the circle variance is at most `V`, the
inverse moments of the cutoff mass have Gaussian growth in the order, with linear coefficient
`b - log σ` and quadratic coefficient `b`, where `b = γ² V / 2` and `σ` is the reference mass. -/
theorem laplaceBase_negMoment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r V : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) (hA0 : gmcReferenceMeasure A ≠ 0)
    (hAtop : gmcReferenceMeasure A ≠ ⊤)
    (hV : ∀ x ∈ A, gaussianVariance P (fun ω => Xc ω x r) ≤ V) (a b : ℝ)
    (hb : b = γ ^ 2 * V / 2) (ha : a = b - Real.log (gmcReferenceMeasure A).toReal)
    (q : ℝ) (hq : 0 < q) :
    ∫⁻ ω, (regularizedGMC P Xc γ r ω A) ^ (-q) ∂P ≤
      ENNReal.ofReal (Real.exp (a * q + b * q ^ 2)) := by
  refine (regularizedGMC_inverse_moment_le_variance P X hX Xc hXc γ r q V hq A hA hA0 hAtop
    hV).trans (le_of_eq ?_)
  have hσ := ENNReal.toReal_pos hA0 hAtop
  rw [← ENNReal.ofReal_toReal hAtop, ENNReal.ofReal_rpow_of_pos hσ,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.le _), Real.rpow_def_of_pos hσ, ← Real.exp_add]
  grind

/-! ### The reference ball -/

/-- A ball in the unit chart has positive reference mass. This is the statement of
`gmc_reference_ball_intensity_pos`, reproved from `gmcReferenceMeasure_restrict_unit_chart` so that
this module does not import `ReferenceIntensity`. -/
theorem laplaceBase_ball_pos {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    0 < gmcReferenceMeasure (Metric.ball 0 R) := by
  have hv := congrArg (· Set.univ) (gmcReferenceMeasure_restrict_unit_chart _
    Metric.isOpen_ball.measurableSet fun x hx => (mem_ball_zero_iff.mp hx).le.trans hR1)
  simp only [Measure.restrict_apply_univ] at hv
  exact hv ▸ Metric.measure_ball_pos volume 0 hR

/-- A ball has finite reference mass. -/
theorem laplaceBase_ball_ne_top (R : ℝ) :
    gmcReferenceMeasure (Metric.ball 0 R) ≠ ⊤ :=
  ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))

/-- The chart remainder is strictly positive on a positive radius. -/
theorem laplaceBase_chartRemainder_pos {R : ℝ} (hR : 0 < R) :
    0 < gmcCircleChartRemainder R :=
  add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))

/-! # A uniform a-priori bound on cutoff Laplace transforms

The cutoff reference mass has exact mean `σ(D)` and a `p`-th moment bounded uniformly in the
cutoff for some `1 < p < 4/γ²`. Paley–Zygmund then gives a fixed positive probability that the
mass exceeds `σ(D)/2`, so its Laplace transform stays a fixed amount below one at large levels,
uniformly in the cutoff. This is the a-priori input that starts the small-deviation recursion. -/

/-- With a uniform `p`-th moment bound, the cutoff mass of a set exceeds half its reference mass
with probability bounded below uniformly in the cutoff. -/
theorem regularizedGMC_half_mass_prob_lower
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ p : ℝ) (hp : 1 < p)
    (A : Set ℂ) (hA : MeasurableSet A) (hA0 : gmcReferenceMeasure A ≠ 0)
    (hAtop : gmcReferenceMeasure A ≠ ⊤) (C : ℝ≥0∞) (hC : C < ⊤) :
    ∃ π₀ : ℝ, 0 < π₀ ∧ ∀ r : ℝ,
      gmcMassMoment P (regularizedGMC P Xc γ r) A p ≤ C →
      ENNReal.ofReal π₀ ≤
        P {ω | ENNReal.ofReal ((1 / 2) * (gmcReferenceMeasure A).toReal) <
          regularizedGMC P Xc γ r ω A} := by
  let _ : IsProbabilityMeasure P := hX.1
  set σ : ℝ := (gmcReferenceMeasure A).toReal with hσdef
  have hσ := ENNReal.toReal_pos hA0 hAtop
  set K : ℝ := C.toReal + 1 with hKdef
  have hK : 0 < K := by positivity
  refine ⟨((1 - 1 / 2) * σ) ^ (p / (p - 1)) / K ^ (1 / (p - 1)), ?_, fun r hr => ?_⟩
  · apply div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hK _)
  · refine paley_zygmund_lintegral P (fun ω => regularizedGMC P Xc γ r ω A) ((Measure.measurable_coe hA).comp (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable p (1 / 2) σ K hp
      (by norm_num) (by norm_num) hσ hK ?_ (by
        trans C
        · exact le_of_eq_of_le rfl hr
        exact le_of_eq_of_le (ENNReal.ofReal_toReal hC.ne).symm (ENNReal.ofReal_le_ofReal (by linarith)))
    conv_rhs => equals gmcReferenceMeasure A =>
      have h := regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r
        (A.indicator 1) (measurable_one.indicator hA)
      simp only [lintegral_indicator_one hA] at h
      exact h
    rw [hσdef, ENNReal.ofReal_toReal hAtop]

/-- Uniformly in the cutoff, the Laplace transform of a reference-ball mass stays a fixed amount
below one up to a doubly exponentially small error. -/
theorem cutoffLaplace_apriori
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (R : ℝ) (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∃ π₀ : ℝ, 0 < π₀ ∧ ∀ r : ℝ, 0 ≤ r → ∀ x : ℝ,
      cutoffLaplace P Xc γ r (Metric.ball 0 R) x ≤
        1 - π₀ + Real.exp (-(Real.exp x) *
          ((1 / 2) * (gmcReferenceMeasure (Metric.ball (0 : ℂ) R)).toReal)) := by
  let _ : IsProbabilityMeasure P := hX.1
  set D : Set ℂ := Metric.ball 0 R with hDdef
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD0 : gmcReferenceMeasure D ≠ 0 :=
    (gmc_reference_ball_intensity_pos hR (by linarith)).ne'
  have hDtop : gmcReferenceMeasure D ≠ ⊤ :=
    ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))
  obtain ⟨p, hp, hpc⟩ := gmc_subcritical_higher_order_exists hγ hγ2
  obtain ⟨C, hC, hCbound⟩ := regularizedGMC_reference_positive_moment_uniform P X hX Xc hXc γ p
    hγ hp hpc hR hRsmall
  obtain ⟨π₀, hπ₀, hprob⟩ := regularizedGMC_half_mass_prob_lower P X hX Xc hXc γ p hp D hD hD0
    hDtop C hC
  refine ⟨π₀, hπ₀, fun r hr x => ?_⟩
  set h : ℝ := (1 / 2) * (gmcReferenceMeasure D).toReal with hhdef
  let m : Ω → ℝ := fun ω => (regularizedGMC P Xc γ r ω D).toReal
  have hm : Measurable m := measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D hD
  let E : Set Ω := {ω | h < m ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  -- the ENNReal event is contained in `E` up to the null set where the mass is infinite
  have hfin := regularizedGMC_finite_ae P X hX Xc hXc γ r
  have hPE : ENNReal.ofReal π₀ ≤ P E :=
    (hprob r (hCbound r hr)).trans (measure_mono_ae (by
      filter_upwards [hfin] with ω hω hlt
      have hne : regularizedGMC P Xc γ r ω D ≠ ⊤ := measure_ne_top _ _
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hne).mp hlt
      exact this))
  have hPEreal : π₀ ≤ P.real E := by
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hPE
  have hpoint : ∀ ω, Real.exp (-Real.exp x * m ω) ≤
      Eᶜ.indicator 1 ω + Real.exp (-Real.exp x * h) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), zero_add]
      apply Real.exp_le_exp.mpr
      have : h ≤ m ω := le_of_lt hω
      nlinarith [Real.exp_pos x]
    · rw [Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply]
      have h1 : Real.exp (-Real.exp x * m ω) ≤ 1 :=
        cutoffLaplace_integrand_le_one _ _ (Real.exp_pos x).le ENNReal.toReal_nonneg
      linarith [Real.exp_pos (-Real.exp x * h)]
  have hint : Integrable (fun ω => Real.exp (-Real.exp x * m ω)) P :=
    integrable_cutoffLaplace_integrand P X hX Xc hXc γ r D hD _ (Real.exp_pos x).le
  trans ∫ ω, (Eᶜ.indicator 1 ω + Real.exp (-Real.exp x * h)) ∂P
  · exact le_of_eq_of_le rfl (integral_mono hint (((integrable_const 1).indicator hE.compl).add (integrable_const _)) hpoint)
  rw [integral_add ((integrable_const 1).indicator hE.compl) (integrable_const _),
    integral_indicator_one hE.compl, integral_const, probReal_univ, one_smul,
    probReal_compl_eq_one_sub hE]
  linarith

/-! # The two-branch small-deviation recursion at finite cutoff

The reference disk `D = B(0, 1/8)` contains the two separated subdisks `D₁ = B(-1/16, 1/32)` and
`D₂ = B(1/16, 1/32)`. A Kahane comparison with two independent copies of the field on the two
subdisks and a common Gaussian scalar bounds the Laplace transform of the reference mass by a
Gaussian average of the product of the two subdisk Laplace transforms (the *two-branch
inequality*). Exact scaling turns each subdisk transform into a Gaussian average of the reference
transform at the cutoff `r - log 4`, and splitting off Gaussian lower tails gives the quadratic
recursion
`L_r(x) ≤ A e^{-c x²} + (1 + ε) L_{r - log 4}(3x/4 + a)²`. -/

/-- Center of the left subdisk. -/
def invSubCenterLeft : ℂ := ((-(1 / 16) : ℝ) : ℂ)

/-- Center of the right subdisk. -/
def invSubCenterRight : ℂ := (((1 / 16) : ℝ) : ℂ)

theorem norm_invSubCenterLeft : ‖invSubCenterLeft‖ = 1 / 16 := by
  simp [invSubCenterLeft]

theorem norm_invSubCenterRight : ‖invSubCenterRight‖ = 1 / 16 := by
  simp [invSubCenterRight]

/-- The Gaussian lower tail of a scaled centered Gaussian, in real form. -/
theorem gaussianReal_scaled_lower_tail_toReal (v : ℝ≥0) (hv : 0 < v) (γ u : ℝ)
    (hγ : 0 < γ) (hu : 0 ≤ u) :
    (gaussianReal 0 v {ξ | γ * ξ < -u}).toReal ≤ Real.exp (-u ^ 2 / (2 * γ ^ 2 * v)) := by
  conv_lhs => rhs; rhs; equals Set.Iio (-u / γ) =>
    ext ξ
    change γ * ξ < -u ↔ ξ < -u / γ
    rw [lt_div_iff₀ hγ]
    constructor <;> intro h <;> linarith
  have h := gaussianReal_lower_tail_bound v (-u / γ) hv (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)
  conv at h => rhs; rhs; rhs; equals -u ^ 2 / (2 * γ ^ 2 * v) => field_simp
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h

/-- The subdisk Laplace transform is a Gaussian average of the reference transform at the
coarser cutoff `r - log 4`. -/
theorem cutoffLaplace_invSubdisk_scaling
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (a : ℂ) (ha : ‖a‖ = 1 / 16) (r : ℝ) (hr : Real.log 4 + 1 ≤ r) (y : ℝ) :
    cutoffLaplace P Xc γ r (Metric.ball a (1 / 4 * (1 / 8))) y =
      ∫ w, cutoffLaplace P Xc γ (r - Real.log 4) (Metric.ball 0 (1 / 8))
        (y + 2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) + γ * w)
        ∂gaussianReal 0 ⟨-Real.log (1 / 4),
          neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))⟩ := by
  have hlog : Real.log (1 / 4) = -Real.log 4 := by
    simp
  have hr' : 1 ≤ r - Real.log 4 := by linarith
  have hexp : Real.exp (-(r - Real.log 4)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(r - Real.log 4)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp 1
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hexp2 : Real.exp (-r) ≤ 1 / 2 := by
    have : Real.exp (-r) ≤ Real.exp (-(r - Real.log 4)) :=
      Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
    linarith
  have hsource : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 (1 / 8)},
      ‖x.1‖ + Real.exp (-(r - Real.log 4)) ≤ 1 := by
    intro x
    have hx : ‖x.1‖ ≤ 1 / 8 := by simpa using x.2
    linarith
  have htarget : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 (1 / 8)},
      ‖a + (1 / 4 : ℝ) • x.1‖ + Real.exp (-(r - Real.log 4 - Real.log (1 / 4))) ≤ 1 := by
    intro x
    have hx : ‖x.1‖ ≤ 1 / 8 := by simpa using x.2
    have hcut : r - Real.log 4 - Real.log (1 / 4) = r := by rw [hlog]; ring
    rw [hcut]
    have hnorm : ‖a + (1 / 4 : ℝ) • x.1‖ ≤ 1 / 16 + 1 / 4 * (1 / 8) := by
      refine le_trans (norm_add_le _ _) ?_
      simp
      linarith
    linarith
  have h := cutoffLaplace_affine_ball_scaling P X hX γ Xc hXc (a := a) (c := 1 / 4)
    (R := 1 / 8) (r := r - Real.log 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hsource htarget y
  convert h using 2
  symm
  rw [hlog]; ring

/-- The quadratic recursion step: the two-branch inequality at cutoff `r` bounds the reference
Laplace transform by a Gaussian error and the square of the transform at cutoff `r - log 4`. -/
theorem cutoffLaplace_recursion_step
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (C : ℝ≥0) (hC : 0 < C)
    (r : ℝ) (hr : Real.log 4 + 1 ≤ r)
    (h2B : ∀ x : ℝ, cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
      ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * C / 2) *
        cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C)
    (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : 0 ≤ x) :
    cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
      Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) +
        (1 + 1 / ε) * Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) +
        (1 + ε) * cutoffLaplace P Xc γ (r - Real.log 4) (Metric.ball 0 (1 / 8))
          (3 / 4 * x + (2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) -
            γ ^ 2 * C / 2)) ^ 2 := by
  set L' : ℝ → ℝ := cutoffLaplace P Xc γ (r - Real.log 4) (Metric.ball 0 (1 / 8)) with hL'
  set v₂ : ℝ≥0 := ⟨-Real.log (1 / 4), neg_nonneg.mpr (Real.log_nonpos (by norm_num)
    (by norm_num))⟩ with hv₂
  set c₁ : ℝ := 2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) with hc₁
  set a : ℝ := c₁ - γ ^ 2 * C / 2 with ha
  -- both subdisk transforms are the same Gaussian average
  have hsub : ∀ (b : ℂ), ‖b‖ = 1 / 16 → ∀ y,
      cutoffLaplace P Xc γ r (Metric.ball b (1 / 4 * (1 / 8))) y =
        ∫ w, L' (y + c₁ + γ * w) ∂gaussianReal 0 v₂ := by
    intro b hb y
    rw [cutoffLaplace_invSubdisk_scaling P X hX γ Xc hXc b hb r hr y]
    apply integral_congr_ae
    filter_upwards [] with w
    congr 1
    ring
  have hprod : ∀ ξ : ℝ,
      cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * C / 2) *
        cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
          (x + γ * ξ - γ ^ 2 * C / 2) =
      (∫ w, L' (x + a + γ * ξ + γ * w) ∂gaussianReal 0 v₂) ^ 2 := by
    intro ξ
    have harg : ∀ w : ℝ, x + γ * ξ - γ ^ 2 * C / 2 + c₁ + γ * w = x + a + γ * ξ + γ * w := by
      intro w
      ring
    rw [hsub _ norm_invSubCenterLeft, hsub _ norm_invSubCenterRight, integral_congr_ae (ae_of_all _ fun w => congrArg L' (harg w)), sq]
  have hsplit := gaussianSplit_two_branch L' (cutoffLaplace_antitone P X hX Xc hXc γ _ _ Metric.isOpen_ball.measurableSet) (fun y => cutoffLaplace_nonneg P Xc γ _ _ y) (fun y => cutoffLaplace_le_one P X hX Xc γ _ _ y) γ C v₂ x a (x / 8) ε hε
  have htail₁ := gaussianReal_scaled_lower_tail_toReal C hC γ (x / 8) hγ (by positivity)
  have hv₂val : ((v₂ : ℝ≥0) : ℝ) = Real.log 4 := by
    rw [hv₂]
    simp [NNReal.toReal, one_div, Real.log_inv, neg_neg]
  have htail₂ := gaussianReal_scaled_lower_tail_toReal v₂ (by
    rw [← NNReal.coe_pos, hv₂val]
    exact Real.log_pos (by norm_num)) γ (x / 8) hγ (by positivity)
  rw [hv₂val] at htail₂
  have hsq₂ : (gaussianReal 0 v₂ {w | γ * w < -(x / 8)}).toReal ^ 2 ≤
      Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) := by
    conv_rhs => equals Real.exp (-(x / 8) ^ 2 / (2 * γ ^ 2 * Real.log 4)) ^ 2 =>
      symm
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htail₂ 2
  conv at hsplit => rhs; lhs; rhs; rhs; lhs; rhs; equals 3 / 4 * x + (2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) - γ ^ 2 * C / 2) =>
    ring
  have hcoef : 0 ≤ 1 + 1 / ε := by positivity
  refine le_trans ((h2B x).trans_eq (integral_congr_ae (ae_of_all _ hprod))) ?_
  refine le_trans hsplit ?_
  rw [show Real.exp (-(x / 8) ^ 2 / (2 * γ ^ 2 * C)) = Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) by
    congr 1
    ring] at htail₁
  have := mul_le_mul_of_nonneg_left hsq₂ hcoef
  linarith

/-! # Inverse moments of the reference mass, uniformly in the cutoff

Given the two-branch inequality at every fine cutoff, the supremum over all cutoffs of the
reference Laplace transforms satisfies the quadratic recursion of `InverseRecursion` at fine
cutoffs and the Gaussian base bound at coarse cutoffs. Paley–Zygmund keeps it below one, so it
tends to zero and then decays stretched-exponentially. Small-value probabilities inherit this
decay, and every inverse moment of the cutoff reference mass is bounded uniformly in the cutoff. -/

/-- The supremum over cutoffs of the reference Laplace transforms. -/
def cutoffLaplaceSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (A : Set ℂ) (x : ℝ) : ℝ :=
  ⨆ r : Set.Ici (0 : ℝ), cutoffLaplace P Xc γ r A x

theorem cutoffLaplaceSup_bddAbove
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (A : Set ℂ) (x : ℝ) :
    BddAbove (Set.range fun r : Set.Ici (0 : ℝ) => cutoffLaplace P Xc γ r A x) :=
  ⟨1, by rintro _ ⟨r, rfl⟩; exact cutoffLaplace_le_one P X hX Xc γ r A x⟩

theorem le_cutoffLaplaceSup
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (A : Set ℂ) (r : ℝ) (hr : 0 ≤ r) (x : ℝ) :
    cutoffLaplace P Xc γ r A x ≤ cutoffLaplaceSup P Xc γ A x :=
  le_ciSup (cutoffLaplaceSup_bddAbove P X hX Xc γ A x) ⟨r, hr⟩

theorem cutoffLaplaceSup_le_of_forall
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ : ℝ) (A : Set ℂ) (x b : ℝ)
    (h : ∀ r : ℝ, 0 ≤ r → cutoffLaplace P Xc γ r A x ≤ b) :
    cutoffLaplaceSup P Xc γ A x ≤ b :=
  ciSup_le fun r => h r r.2

/-- The supremum Laplace transform satisfies the quadratic recursion with a Gaussian error. -/
theorem cutoffLaplaceSup_recursion
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (C : ℝ≥0) (hC : 0 < C)
    (h2B : ∀ r : ℝ, Real.log 4 + 1 ≤ r → ∀ x : ℝ,
      cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
        ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) *
          cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C)
    (ε : ℝ) (hε : 0 < ε) (A₂ c₂ : ℝ) (hc₂ : 0 < c₂)
    (hbase : ∀ r : ℝ, 0 ≤ r → r ≤ Real.log 4 + 1 → ∀ x : ℝ, 0 ≤ x →
      cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤ A₂ * Real.exp (-c₂ * x ^ 2)) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
      cutoffLaplaceSup P Xc γ (Metric.ball 0 (1 / 8)) x ≤
        A * Real.exp (-c * x ^ 2) + (1 + ε) * cutoffLaplaceSup P Xc γ (Metric.ball 0 (1 / 8))
          (3 / 4 * x - -(2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) -
            γ ^ 2 * C / 2)) ^ 2 := by
  set D : Set ℂ := Metric.ball 0 (1 / 8) with hD
  set a : ℝ := 2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) - γ ^ 2 * C / 2 with ha
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hCr : 0 < C := hC
  set k₁ : ℝ := 1 / (128 * γ ^ 2 * C) with hk₁
  set k₂ : ℝ := 1 / (64 * γ ^ 2 * Real.log 4) with hk₂
  have hk₁pos : 0 < k₁ := by positivity
  have hk₂pos : 0 < k₂ := by positivity
  set c : ℝ := min c₂ (min k₁ k₂) with hc
  have hcpos : 0 < c := lt_min hc₂ (lt_min hk₁pos hk₂pos)
  set A : ℝ := 1 + (1 + 1 / ε) + |A₂| with hA
  have hεinv : 0 ≤ 1 / ε := by positivity
  have hApos : 0 ≤ A := by positivity
  refine ⟨A, c, hApos, hcpos, fun x hx => ?_⟩
  have hdecay : ∀ k : ℝ, c ≤ k → Real.exp (-k * x ^ 2) ≤ Real.exp (-c * x ^ 2) := by
    intro k hk
    apply Real.exp_le_exp.mpr
    have := sq_nonneg x
    nlinarith
  have hGsq : ∀ r : ℝ, 1 ≤ r →
      cutoffLaplace P Xc γ r D (3 / 4 * x + a) ^ 2 ≤
        cutoffLaplaceSup P Xc γ D (3 / 4 * x - -a) ^ 2 := by
    intro r hr
    simpa using pow_le_pow_left₀ (cutoffLaplace_nonneg P Xc γ r D _)
      (le_cutoffLaplaceSup P X hX Xc γ D r (by linarith) _) 2
  have hGnn : 0 ≤ cutoffLaplaceSup P Xc γ D (3 / 4 * x - -a) ^ 2 := sq_nonneg _
  refine cutoffLaplaceSup_le_of_forall P Xc γ D x _ (fun r hr => ?_)
  by_cases hrbig : Real.log 4 + 1 ≤ r
  · have hstep := cutoffLaplace_recursion_step P X hX γ hγ Xc hXc C hC r hrbig (h2B r hrbig)
      ε hε x hx
    have hr1 : 1 ≤ r - Real.log 4 := by linarith
    have h1 : Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) ≤ Real.exp (-c * x ^ 2) := by
      conv_lhs => arg 1; equals -k₁ * x ^ 2 => ring
      exact hdecay k₁ ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) ≤ Real.exp (-c * x ^ 2) := by
      conv_lhs => arg 1; equals -k₂ * x ^ 2 => ring
      exact hdecay k₂ ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := hGsq _ hr1
    have hexp : 0 ≤ Real.exp (-c * x ^ 2) := (Real.exp_pos _).le
    have hA₂ : 0 ≤ |A₂| * Real.exp (-c * x ^ 2) := mul_nonneg (abs_nonneg _) hexp
    refine le_trans hstep ?_
    trans Real.exp (-c * x ^ 2) + (1 + 1 / ε) * Real.exp (-c * x ^ 2) +
      (1 + ε) * cutoffLaplaceSup P Xc γ D (3 / 4 * x - -a) ^ 2
    · gcongr
    linarith
  · have hb := hbase r hr (le_of_lt (lt_of_not_ge hrbig)) x hx
    have hexp : 0 ≤ Real.exp (-c * x ^ 2) := (Real.exp_pos _).le
    have hA₂ : A₂ * Real.exp (-c₂ * x ^ 2) ≤ |A₂| * Real.exp (-c * x ^ 2) := by
      bound
    have hAle : |A₂| * Real.exp (-c * x ^ 2) ≤ A * Real.exp (-c * x ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hexp
      linarith
    have hε1 : 0 ≤ (1 + ε) * cutoffLaplaceSup P Xc γ D (3 / 4 * x - -a) ^ 2 :=
      mul_nonneg (by linarith) hGnn
    linarith

/-- Given the two-branch inequality at every fine cutoff, every inverse moment of the cutoff mass
of the reference disk is bounded uniformly in the cutoff. -/
theorem regularizedGMC_reference_inverse_moment_uniform_of_twoBranch
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (C : ℝ≥0) (hC : 0 < C)
    (h2B : ∀ r : ℝ, Real.log 4 + 1 ≤ r → ∀ x : ℝ,
      cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
        ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) *
          cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C)
    (q : ℝ) (hq : 0 < q) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  /- At cutoffs in a bounded range, the Laplace transform of a reference-ball mass has Gaussian
decay in the logarithmic level, uniformly in the cutoff. -/
  have cutoffLaplace_le_gaussian_bounded_cutoff (R T : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
      (hT : 0 ≤ T) :
      ∃ A c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → r ≤ T → ∀ x : ℝ, 0 ≤ x →
        cutoffLaplace P Xc γ r (Metric.ball 0 R) x ≤ A * Real.exp (-c * x ^ 2) := by
    have hDm : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = γ ^ 2 * (T + gmcCircleChartRemainder R) / 2 := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ,
        a = b - Real.log (gmcReferenceMeasure (Metric.ball 0 R)).toReal := ⟨_, rfl⟩
    have hbpos := hb ▸ div_pos (mul_pos (pow_pos hγ 2) (add_pos_of_nonneg_of_pos hT (laplaceBase_chartRemainder_pos hR))) two_pos
    obtain ⟨A, c, hc, hcore⟩ := laplaceBase_real_core a b hbpos
    refine ⟨A, c, hc, fun r hr0 hrT x hx0 => ?_⟩
    exact hcore _ x hx0 (cutoffLaplace_le_one P X hX Xc γ r _ x) fun hax =>
      laplaceBase_cutoffLaplace_le_of_negMoment P X hX Xc hXc γ r _ hDm a b hbpos (fun q hq =>
        laplaceBase_negMoment_le P X hX Xc hXc γ r _ _ hDm (laplaceBase_ball_pos hR hR1).ne' (laplaceBase_ball_ne_top R) (fun y hy =>
          gmcCircle_variance_le_coarse_chart P X hX Xc hXc R r T hR.le hr0 hrT y
            (mem_ball_zero_iff.mp hy).le) a b hb ha q hq) x hax
  let _ : IsProbabilityMeasure P := hX.1
  set D : Set ℂ := Metric.ball 0 (1 / 8) with hD
  have hDmeas : MeasurableSet D := Metric.isOpen_ball.measurableSet
  -- a-priori bound below one
  obtain ⟨π₀, hπ₀, hPZ⟩ := cutoffLaplace_apriori P X hX Xc hXc γ hγ hγ2 (1 / 8) (by norm_num)
    (by norm_num)
  set π : ℝ := min π₀ 1 with hπdef
  have hπ := lt_min hπ₀ one_pos
  set h₀ : ℝ := (1 / 2) * (gmcReferenceMeasure D).toReal with hh₀
  have hh₀pos : 0 < h₀ := mul_pos (by norm_num) (ENNReal.toReal_pos (gmc_reference_ball_intensity_pos (by norm_num) (by norm_num)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))))
  -- base bound at coarse cutoffs
  obtain ⟨A₂, c₂, hc₂, hbase⟩ := cutoffLaplace_le_gaussian_bounded_cutoff
    (1 / 8) (Real.log 4 + 1) (by norm_num) (by norm_num) (by positivity)
  -- recursion for the supremum
  set ε : ℝ := π / 4 with hε
  obtain ⟨A, c, hA, hc, hrec⟩ := cutoffLaplaceSup_recursion P X hX γ hγ Xc hXc C hC h2B ε (by positivity)
    A₂ c₂ hc₂ hbase
  set G : ℝ → ℝ := cutoffLaplaceSup P Xc γ D with hG
  set c₀ : ℝ := -(2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) - γ ^ 2 * C / 2) with hc₀
  have hGanti : Antitone (cutoffLaplaceSup P Xc γ D) := by
    intro x y hxy
    refine cutoffLaplaceSup_le_of_forall P Xc γ D y _ (fun r hr => ?_)
    exact (cutoffLaplace_antitone P X hX Xc hXc γ r D hDmeas hxy).trans
      (le_cutoffLaplaceSup P X hX Xc γ D r hr x)
  have hG0 : ∀ x, 0 ≤ G x := fun x => (cutoffLaplace_nonneg P Xc γ 0 D x).trans
    (le_cutoffLaplaceSup P X hX Xc γ D 0 le_rfl x)
  have hrec' :=
    hrec
  -- G tends to zero
  have hsmall : ∀ᶠ x in atTop, G x ≤ 1 - π / 2 := by
    have hlim : Tendsto (fun x => Real.exp (-Real.exp x * h₀)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      have := Real.tendsto_exp_atTop.atTop_mul_const hh₀pos
      exact (tendsto_neg_atTop_atBot.comp this).congr (fun x => by simp)
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < π / 2))] with x hx
    refine cutoffLaplaceSup_le_of_forall P Xc γ D x _ (fun r hr => ?_)
    have := hPZ r hr x
    have hπle : π ≤ π₀ := min_le_left _ _
    linarith
  -- stretched-exponential decay
  obtain ⟨C', d, β, hd, hβ, hstretch⟩ := quadRec_stretched_exp G hGanti hG0 (quadRec_tendsto_zero G _ hGanti hG0 _ c₀ _
    0 _ (by norm_num) (by linarith)
    (by nlinarith) (by
      have h1 : Tendsto (-c * · ^ 2) atTop atBot := by
        have := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
        exact (tendsto_neg_atTop_atBot.comp this).congr (fun x => by simp)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A) hrec' hsmall) _ c₀ A
    _ c 0 (by norm_num) (by norm_num) hA (by linarith) hc hrec'
  -- tail of the cutoff mass
  obtain ⟨K, hK⟩ := lintegral_rpow_neg_le_of_stretched_tail (Real.exp 1 * C') d β q hd hβ hq
  refine ⟨K, fun r hr => ?_⟩
  apply hK P (regularizedGMC P Xc γ r · D) ((Measure.measurable_coe hDmeas).comp (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable
  intro x hx
  refine le_trans (measure_mono (by
    intro ω hω
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hω)) ?_
  refine le_trans (measure_toReal_le_le_exp_mul_laplace P _
    (measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D hDmeas)
    (fun _ => ENNReal.toReal_nonneg) x) ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
  exact (le_cutoffLaplaceSup P X hX Xc γ D r hr x).trans (hstretch x hx)

end DOZZ.Proofs
