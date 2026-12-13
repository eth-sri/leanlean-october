/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The actual two-sided radial path and its polar projection

The continuous modification of the circle averages yields a continuous path on the full real
line. Its two halves are Brownian and independent. This construction uses the same probability
space and the actual circle-average witness of the field.

The GMC has a measurable finite version. Joint integration against a finite measure then makes
its radial Wick projection almost everywhere measurable. Its bounded-interval masses are finite
without any moment assumption. These results supply the radial and measurability clauses of the
lateral decomposition; independence of the projection requires identification with the chaos of
the lateral field.
-/

/-- Pack the circle averages at the origin into a full continuous radial path. -/
def originRadialPath {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ)
    (ω : Ω) : TwoSidedPath :=
  ContinuousMap.mkD (fun s => Xc ω 0 s) 0

/-- One common continuity event identifies the packed path at every real radius. -/
theorem originRadialPath_eval_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Xc : Ω → ℂ → ℝ → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, originRadialPath Xc ω s = Xc ω 0 s := by
  filter_upwards [hcont] with ω hω s
  apply ContinuousMap.mkD_apply_of_continuous
  fun_prop

/-- Dense real evaluations detect almost-everywhere measurability of full radial paths. -/
theorem aemeasurable_twoSidedPath_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → TwoSidedPath}
    (hA : ∀ s, AEMeasurable (A · s) P) : AEMeasurable A P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let _ := hDc.to_subtype
  let E : TwoSidedPath → (D → ℝ) := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval (ContinuousMap.measurable_eval ·.1)
  apply (hmE.measurableEmbedding (by
    intro p q hpq
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq))).aemeasurable_comp_iff.mp
  measurability

/-- The packed origin path is measurable up to a null set under the circle-average witness. -/
theorem originRadialPath_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    AEMeasurable (originRadialPath Xc) P := by
  apply aemeasurable_twoSidedPath_of_eval
  intro s
  exact (hc.2.1 0 s).aemeasurable.congr
    ((originRadialPath_eval_ae hcont).mono (fun ω hω => (hω s).symm))

/-- The radial path starts at the equator pin on the same probability space. -/
theorem originRadialPath_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    ∀ᵐ ω ∂P, originRadialPath Xc ω 0 = 0 := by
  filter_upwards [originRadialPath_eval_ae hcont,
    circleAverage_equator_ae_eq_zero X Xc hc] with ω hω hzero
  exact (hω 0).trans hzero

/-- Both halves of the packed path have the Brownian path law. -/
theorem originRadialPath_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IsBrownianReal (fun t ω => originRadialPath Xc ω t) P ∧
      IsBrownianReal (fun t ω => originRadialPath Xc ω (-t)) P := by
  have hpre := circleAverage_origin_preBrownian P X Xc hX hc
  have heq := originRadialPath_eval_ae hcont
  constructor
  · refine ⟨hpre.1.congr (fun t => heq.mono (fun ω hω => (hω t).symm)), ?_⟩
    exact ae_of_all P (fun ω => (originRadialPath Xc ω).continuous.comp NNReal.continuous_coe)
  · refine ⟨hpre.2.1.congr (fun t => heq.mono (fun ω hω => (hω (-t)).symm)), ?_⟩
    exact ae_of_all P (fun ω =>
      (originRadialPath Xc ω).continuous.comp NNReal.continuous_coe.neg)

/-- The two full half-path coordinate families are independent. -/
theorem originRadialPath_halves_indep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IndepFun (fun ω => fun t : ℝ≥0 => originRadialPath Xc ω t)
      (fun ω => fun t : ℝ≥0 => originRadialPath Xc ω (-t)) P := by
  apply (circleAverage_origin_preBrownian P X Xc hX hc).2.2.1.congr
  · filter_upwards [originRadialPath_eval_ae hcont] with ω hω
    exact funext (fun t => (hω t).symm)
  · filter_upwards [originRadialPath_eval_ae hcont] with ω hω
    exact funext (fun t => (hω (-t)).symm)

/-- The radial Wick weight, including its zero value at the origin. -/
def lateralRadialWeight (γ : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (if ‖x‖ = 0 then 0 else
    Real.exp (-γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖|))

/-- Joint measurability includes the radial path, charge, and spatial parameter. -/
theorem measurable_lateralRadialWeight :
    Measurable (fun p : (ℝ × TwoSidedPath) × ℂ =>
      lateralRadialWeight p.1.1 p.1.2 p.2) := by
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.ite
  · measurability
  · exact measurable_const
  · have hQ : Measurable Q := by
      unfold Q
      fun_prop
    fun_prop

/-- Polar projection is jointly measurable on finite plane measures. -/
theorem measurable_lateralProjectedGMC_finite :
    Measurable (fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      lateralProjectedGMC p.1.1 p.1.2 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let ρ : ℂ → ℝ := fun x => -Real.log ‖x‖
  have hρ : Measurable ρ := measurable_neg.comp (Real.measurable_log.comp measurable_norm)
  have hpre := hS.preimage hρ
  convert measurable_lintegral_finiteMeasure_parameter (measurable_lateralRadialWeight.indicator
    (hpre.preimage measurable_snd)) using 1
  funext p
  unfold lateralProjectedGMC
  rw [Measure.map_apply hρ hS, withDensity_apply _ hpre, ← lintegral_indicator hpre]
  rfl

/-- An arbitrary GMC version is almost-everywhere measurable as a measure. -/
theorem equatorGFF_GMC_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) : AEMeasurable M P := by
  obtain ⟨N, hNm, _, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  exact hNm.aemeasurable.congr (hMN.mono (fun _ hω => hω.symm))

/-- Removing the radial Wick factor preserves measure-valued AE measurability. -/
theorem lateralProjectedGMC_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (M : Ω → Measure ℂ) (hMm : AEMeasurable M P)
    (hMf : ∀ ω, IsFiniteMeasure (M ω)) :
    AEMeasurable (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P := by
  let N : Ω → FiniteMeasure ℂ := fun ω => ⟨M ω, hMf ω⟩
  have hN := @AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ M P hMm
      {μ | IsFiniteMeasure μ} hMf
  have hγa : AEMeasurable (fun _ => γ) P := aemeasurable_const
  have hr := measurable_lateralProjectedGMC_finite.comp_aemeasurable ((hγa.prodMk hA).prodMk hN)
  assumption

/-- The polar projection assigns no mass to the plane origin, before taking its pushforward. -/
theorem lateralRadialWeight_zero (γ : ℝ) (A : TwoSidedPath) :
    lateralRadialWeight γ A 0 = 0 := by
  simp [lateralRadialWeight]

/-- Reinserting the radial factor cancels the removal weight exactly. -/
theorem lateralRadialWeight_cancel (γ : ℝ) (A : TwoSidedPath) (x : ℂ) :
    lateralRadialWeight γ A x *
      ENNReal.ofReal (Real.exp (γ * A (-Real.log ‖x‖) - γ * Q γ * |Real.log ‖x‖|)) =
        if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx, lateralRadialWeight]
  · simp only [lateralRadialWeight, norm_ne_zero_iff.mpr hx, hx, reduceIte,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp

/-- The forward radial Wick factor on the full cylinder. -/
def lateralForwardWeight (γ : ℝ) (A : TwoSidedPath) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * A s - γ * Q γ * |s|))

/-- The forward factor is measurable for every continuous radial path. -/
theorem measurable_lateralForwardWeight (γ : ℝ) (A : TwoSidedPath) :
    Measurable (lateralForwardWeight γ A) := by
  unfold lateralForwardWeight
  fun_prop

/-- The projected chaos recovers every nonnegative radial test of the original plane chaos,
with its possible atom at the origin removed. No lateral-law assertion is used in this identity. -/
theorem lateralProjectedGMC_reinsert_lintegral (γ : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, lateralForwardWeight γ A s * f s ∂lateralProjectedGMC γ A M) =
      ∫⁻ x, if x = 0 then 0 else f (-Real.log ‖x‖) ∂M := by
  have hg : Measurable (fun s => lateralForwardWeight γ A s * f s) :=
    (measurable_lateralForwardWeight γ A).mul hf
  rw [lateralProjectedGMC_lintegral_eq γ A M _ hg]
  apply lintegral_congr
  intro x
  change lateralRadialWeight γ A x *
    _ = _
  rw [← mul_assoc]
  have hforward : lateralForwardWeight γ A (-Real.log ‖x‖) =
      ENNReal.ofReal (Real.exp (γ * A (-Real.log ‖x‖) - γ * Q γ * |Real.log ‖x‖|)) := by
    simp [lateralForwardWeight, abs_neg]
  simp [hforward, lateralRadialWeight_cancel]

/-- The charge coefficient is exactly the polar Jacobian plus the radial Wick variance. -/
theorem gamma_mul_Q_eq (γ : ℝ) (hγ : γ ≠ 0) : γ * Q γ = 2 + γ ^ 2 / 2 := by
  unfold Q
  field_simp

end DOZZ.Proofs

section

/-!
# The origin lateral field on the whole punctured plane

Subtract the radial Bochner average from every smooth test supported away from the origin.
The resulting test family and all origin circles belong to the same closed Gaussian space.
The concentric covariance identifies the radial average as the orthogonal radial projection.
Consequently the entire real radial process is independent of the whole lateral test family.

No pointwise lateral noise is defined: lateral coordinates are evaluations of the distribution
against smooth compact tests. The covariance calculation applies to tests on either side of the
equator and to tests crossing it.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

namespace DOZZ.Proofs

/-- Scalar concentric covariance written in plane coordinates. -/
def originRadialCovariance (s : ℝ) (w : ℂ) : ℝ :=
  min s (-Real.log ‖w‖) + max 0 (-s) + max 0 (Real.log ‖w‖)

/-- The plane potential of one origin circle is precisely the radial covariance. -/
theorem origin_circleKernelPotential_eq (s : ℝ) (w : ℂ) (hw : w ≠ 0) :
    (∫ v, gffKernel w v ∂circleMeasure 0 s) = originRadialCovariance s w := by
  have hnorm := norm_pos_iff.mpr hw
  rw [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_origin_eq_max,
    zero_sub, norm_neg, neg_log_max_exp_eq_min hnorm]
  unfold originRadialCovariance
  conv_lhs => lhs; rhs; equals max 0 (Real.log ‖w‖) =>
    unfold normPlus
    rcases le_total 1 ‖w‖ with hn | hn
    · rw [max_eq_right hn, max_eq_right (Real.log_nonneg hn)]
    · rw [max_eq_left hn, Real.log_one,
        max_eq_left (Real.log_nonpos hnorm.le hn)]
  ring

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual radial/circle covariance has the same scalar plane kernel. -/
theorem origin_circle_radial_covariance (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (s : ℝ) (w : ℂ) :
    covariance (Xc · 0 s)
      (Xc · 0 (-Real.log ‖w‖)) P = originRadialCovariance s w := by
  simp [circleAverage_covariance_integral P X Xc hX hc, integral_integral_gffKernel_origin,
    originRadialCovariance, neg_neg]

end

/-- The equator pin terms are the positive parts of the logarithmic radius. -/
theorem log_normPlus_eq_max_log {w : ℂ} (hw : w ≠ 0) :
    Real.log (normPlus w) = max 0 (Real.log ‖w‖) := by
  unfold normPlus
  rcases le_total 1 ‖w‖ with hn | hn
  · rw [max_eq_right hn, max_eq_right (Real.log_nonneg hn)]
  · rw [max_eq_left hn, Real.log_one, max_eq_left (Real.log_nonpos (norm_pos_iff.mpr hw).le hn)]

/-- Subtracting the radial covariance cancels the two equator pin terms pointwise. -/
theorem origin_lateralKernel_cancellation {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0) :
    gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v =
      -Real.log ‖w - v‖ + Real.log (max ‖w‖ ‖v‖) := by
  conv_lhs => rhs; equals -Real.log (max ‖w‖ ‖v‖) + Real.log (normPlus w) + Real.log (normPlus v) =>
    rw [originRadialCovariance, neg_neg,
      min_neg_log_eq_neg_log_max (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hv),
      log_normPlus_eq_max_log hw, log_normPlus_eq_max_log hv]
  rw [gffKernel]
  ring

/-- The lateral kernel is a logarithm of the scale-free separation. -/
theorem origin_lateralKernel_normalized {w v : ℂ}
    (hw : w ≠ 0) (hv : v ≠ 0) (hsep : w ≠ v) :
    gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v =
      Real.log (max ‖w‖ ‖v‖ / ‖w - v‖) := by
  rw [origin_lateralKernel_cancellation hw hv,
    Real.log_div (ne_of_gt ((norm_pos_iff.mpr hw).trans_le (le_max_left _ _)))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsep))]
  ring

/-- Common plane dilation corresponds to real cylinder translation and rotation. The exact
lateral covariance is invariant, including across the equator. -/
theorem origin_lateralKernel_dilation
    (c w v : ℂ) (hc : c ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0) (hsep : w ≠ v) :
    gffKernel (c * w) (c * v) -
      originRadialCovariance (-Real.log ‖c * w‖) (c * v) =
        gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v := by
  rw [origin_lateralKernel_normalized (mul_ne_zero hc hw) (mul_ne_zero hc hv) (by
    intro h
    exact hsep (mul_left_cancel₀ hc h)),
    origin_lateralKernel_normalized hw hv hsep]
  congr 1
  rw [← mul_sub, norm_mul, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Intensity and translated moments of the lateral measure

The exact interval intensity determines the entire expected measure. This gives the first
moment of every nonnegative Borel test and null mass at every fixed interval endpoint.
Stationarity gives exact equality of interval moments at every real translate and for every
real exponent. Bounding a compact exponent range reduces to bounding its two endpoint moments;
the reduction covers negative orders and the extended-real values zero and infinity.
-/

/-- Any fixed Lebesgue-null Borel set has zero lateral mass almost surely. -/
theorem lateralGMC_null_set_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (S : Set ℝ) (hS : MeasurableSet S) (hnull : volume S = 0) :
    ∀ᵐ ω ∂P, Z ω S = 0 := by
  /- The mean of each measurable set mass is its flat reference mass. -/
  have hm : AEMeasurable (Z · S) P :=
    (Measure.measurable_coe hS).comp_aemeasurable hZ.2.2.2.1
  apply (lintegral_eq_zero_iff' hm).1
  trans ENNReal.ofReal (2 * Real.pi) * volume S
  · have lateralGMC_bind_eq_volume : P.bind Z = ENNReal.ofReal (2 * Real.pi) • volume := by
      have hI : ∀ a b : ℝ, a < b →
          (P.bind Z) (Ioc a b) = ENNReal.ofReal (2 * Real.pi * (b - a)) := by
        intro a b hab
        exact Measure.bind_apply measurableSet_Ioc hZ.2.2.2.1 ▸ (by
            rcases hZ with ⟨_, _, _, _, _, _, _, hinterval, _⟩
            exact hinterval a b hab)
      apply Measure.ext_of_Ioc'
      · intro a b hab
        exact hI a b hab ▸ ENNReal.ofReal_ne_top
      · intro a b hab
        rw [hI a b hab, Measure.smul_apply, Real.volume_Ioc, smul_eq_mul,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    rw [← Measure.bind_apply hS hZ.2.2.2.1,
      lateralGMC_bind_eq_volume, Measure.smul_apply, smul_eq_mul]
  rw [hnull, mul_zero]

/-- Each deterministic endpoint has zero mass, without asserting an uncountable common event. -/
theorem lateralGMC_singleton_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (a : ℝ) : ∀ᵐ ω ∂P, Z ω {a} = 0 :=
  lateralGMC_null_set_ae P γ Z hZ {a} (measurableSet_singleton a) (measure_singleton a)

/-- A fixed closed interval and its open-closed version agree almost surely. -/
theorem lateralGMC_Icc_eq_Ioc_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (a b : ℝ) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, Z ω (Icc a b) = Z ω (Ioc a b) := by
  filter_upwards [lateralGMC_singleton_ae P γ Z hZ a] with ω hω
  rw [show Icc a b = {a} ∪ Ioc a b by
    ext x
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · grind
    · rintro (rfl | hx)
      · exact ⟨le_rfl, hab⟩
      · grind,
    measure_union (by simp) measurableSet_Ioc, hω, zero_add]

/-- A deterministic real translate has exactly the same interval moment, for positive,
zero, and negative exponents. -/
theorem lateralGMC_interval_moment_translation_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (a b q t : ℝ) :
    (∫⁻ ω, Z ω (Ioc (a + t) (b + t)) ^ q ∂P) =
      ∫⁻ ω, Z ω (Ioc a b) ^ q ∂P := by
  let F : Measure ℝ → ℝ≥0∞ := fun μ => μ (Ioc a b) ^ q
  have hF : Measurable F :=
    ENNReal.continuous_rpow_const.measurable.comp (Measure.measurable_coe measurableSet_Ioc)
  let T : Measure ℝ → Measure ℝ := fun μ => μ.map (· + (-t))
  have hpoint (ω : Ω) : F (T (Z ω)) = Z ω (Ioc (a + t) (b + t)) ^ q := by
    dsimp [F, T]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioc, show (· + (-t)) ⁻¹' Ioc a b = Ioc (a + t) (b + t) by
      ext s
      simp only [mem_preimage, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]]
  calc
    _ = ∫⁻ ω, F (T (Z ω)) ∂P := lintegral_congr (fun ω => (hpoint ω).symm)
    _ = ∫⁻ μ, F μ ∂P.map (fun ω => T (Z ω)) :=
      (lintegral_map' hF.aemeasurable ((Measure.measurable_map _ (by fun_prop)).comp_aemeasurable hZ.2.2.2.1)).symm
    _ = ∫⁻ μ, F μ ∂P.map Z := by rw [hZ.2.2.2.2.2.1 (-t)]
    _ = ∫⁻ ω, Z ω (Ioc a b) ^ q ∂P := lintegral_map' hF.aemeasurable hZ.2.2.2.1

/-- Every exponent between two real endpoints is bounded by the sum of their powers,
including at the extended-real boundary values. -/
theorem ennreal_rpow_le_endpoint_sum (x : ℝ≥0∞) {l q u : ℝ} (hl : l ≤ q) (hu : q ≤ u) :
    x ^ q ≤ x ^ l + x ^ u := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx hl).trans (le_add_right le_rfl)
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hu).trans (le_add_left le_rfl)

/-- Choose two exponents strictly enclosing the compact moment set, with one common positive
subcritical margin for the upper endpoint over the entire compact charge set. -/
theorem lateralGMC_compact_moment_endpoints
    (Kγ Kq : Set ℝ) (hKγ : IsCompact Kγ) (hKq : IsCompact Kq)
    (hγne : Kγ.Nonempty) (hqne : Kq.Nonempty)
    (hγ : ∀ γ ∈ Kγ, 0 < γ) (hq : ∀ γ ∈ Kγ, ∀ q ∈ Kq, q < 4 / γ ^ 2) :
    ∃ l u δ : ℝ, 0 < δ ∧
      (∀ q ∈ Kq, l < q ∧ q < u) ∧ (∀ γ ∈ Kγ, u + δ ≤ 4 / γ ^ 2) := by
  /- Compact strict subcritical parameter ranges have a quantitative uniform margin. -/
  have lateralGMC_compact_moment_margin : ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Kγ, ∀ q ∈ Kq, q + δ ≤ 4 / γ ^ 2 := by
    let D : ℝ × ℝ → ℝ := fun p => 4 / p.1 ^ 2 - p.2
    have hc : ContinuousOn D (Kγ ×ˢ Kq) := (continuousOn_const.div (continuous_fst.pow 2).continuousOn
        (fun p hp => pow_ne_zero 2 (hγ _ hp.1).ne')).sub continuous_snd.continuousOn
    obtain ⟨p, hp, hmin⟩ := (hKγ.prod hKq).exists_isMinOn (hγne.prod hqne) hc
    have hd : 0 < D p := sub_pos.mpr (hq _ hp.1 _ hp.2)
    refine ⟨D p, hd, ?_⟩
    intro γ hγm q hqm
    have h := hmin (show (γ, q) ∈ Kγ ×ˢ Kq from ⟨hγm, hqm⟩)
    grind
  obtain ⟨qlo, hlo, hmin⟩ := hKq.exists_isMinOn hqne continuous_id.continuousOn
  obtain ⟨qhi, hhi, hmax⟩ := hKq.exists_isMaxOn hqne continuous_id.continuousOn
  obtain ⟨δ, hδ, hmargin⟩ := lateralGMC_compact_moment_margin
  refine ⟨qlo - 1, qhi + δ / 2, δ / 2, by positivity, ?_, ?_⟩
  · intro q hqm
    have hloq : qlo ≤ q := hmin hqm
    have hhiq : q ≤ qhi := hmax hqm
    constructor <;> linarith
  · intro γ hγm
    grind

/-- Fixed closed-interval masses have exactly the same moments as their open-closed versions. -/
theorem lateralGMC_Icc_moment_eq_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (a b q : ℝ) (hab : a ≤ b) :
    (∫⁻ ω, Z ω (Icc a b) ^ q ∂P) = ∫⁻ ω, Z ω (Ioc a b) ^ q ∂P := by
  apply lintegral_congr_ae
  filter_upwards [lateralGMC_Icc_eq_Ioc_ae P γ Z hZ a b hab] with ω hω
  rw [hω]

/-- Finite interval mass holds on one common event for every deterministic translate. -/
theorem lateralGMC_interval_mass_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤ := by
  filter_upwards [hZ.2.2.2.2.1] with ω hω a b
  exact (measure_mono Ioc_subset_Icc_self).trans_lt (hω a b)

/-!
# Annular comparison for a given lateral chaos

Removing and reinserting the radial weight compares lateral interval mass with plane annulus
mass. The continuous radial path supplies a measurable compact-window bound. Independence,
already present in the source lateral predicate, factors the comparison at every real moment
order. No change of regularization or construction of a new lateral chaos is used here.
The transfer includes positive orders above one and every inverse order.
-/

/-- The plane annulus corresponding to a logarithmic interval, with the origin excluded. -/
def lateralLogAnnulus (a b : ℝ) : Set ℂ :=
  {x | x ≠ 0 ∧ -Real.log ‖x‖ ∈ Ioc a b}

/-- The annulus is a Borel set even when its interval is empty. -/
theorem measurableSet_lateralLogAnnulus (a b : ℝ) :
    MeasurableSet (lateralLogAnnulus a b) := (measurableSet_singleton 0).compl.inter
    (measurableSet_Ioc.preimage
      (measurable_neg.comp (Real.measurable_log.comp measurable_norm)))

/-- A measurable pathwise bound for the absolute forward radial exponent on a compact window. -/
def lateralWindowBound (γ a b : ℝ) (A : TwoSidedPath) : ℝ :=
  |γ| * ‖A.restrict (Icc a b)‖ + |γ * Q γ| * max |a| |b|

/-- Compact-window bounds vary continuously with the full radial path. -/
theorem continuous_lateralWindowBound (γ a b : ℝ) :
    Continuous (lateralWindowBound γ a b) := by
  exact (continuous_const.mul
    (continuous_norm.comp (ContinuousMap.continuous_restrict _))).add continuous_const

/-- Every compact-window exponent bound is nonnegative. -/
theorem lateralWindowBound_nonneg (γ a b : ℝ) (A : TwoSidedPath) :
    0 ≤ lateralWindowBound γ a b A := by
  unfold lateralWindowBound
  positivity

/-- The forward weight lies between positive reciprocal bounds on every compact window. -/
theorem lateralForwardWeight_window_bounds (γ a b : ℝ) (A : TwoSidedPath)
    (s : ℝ) (hs : s ∈ Icc a b) :
    ENNReal.ofReal (Real.exp (-lateralWindowBound γ a b A)) ≤
        lateralForwardWeight γ A s ∧
      lateralForwardWeight γ A s ≤
        ENNReal.ofReal (Real.exp (lateralWindowBound γ a b A)) := by
  /- The compact norm controls every exponent on the specified interval. -/
  have abs_lateralForwardExponent_le : abs (γ * A s - γ * Q γ * |s|) ≤ lateralWindowBound γ a b A := by
    refine le_trans (abs_sub _ _) ?_
    refine le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left ((A.restrict (Icc a b)).norm_coe_le_norm ⟨s, hs⟩) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (by
        apply abs_le.mpr
        constructor
        · exact le_trans (neg_le_neg (le_max_left _ _))
            (le_trans (neg_abs_le a) hs.1)
        · exact le_trans hs.2 (le_trans (le_abs_self b) (le_max_right _ _))) (abs_nonneg _)))
    simp
  have h := abs_le.mp (abs_lateralForwardExponent_le)
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.1),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)⟩

/-- Reinsertion on an interval is exactly annulus mass; no no-atom hypothesis at zero is needed. -/
theorem lateralProjectedGMC_reinsert_interval (γ a b : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) :
    (∫⁻ s in Ioc a b, lateralForwardWeight γ A s ∂lateralProjectedGMC γ A M) =
      M (lateralLogAnnulus a b) := by
  rw [← lintegral_indicator measurableSet_Ioc]
  conv_lhs => rhs; equals fun s => lateralForwardWeight γ A s * (Ioc a b).indicator (fun _ => 1) s =>
    funext s
    by_cases hs : s ∈ Ioc a b <;> simp [hs]
  rw [lateralProjectedGMC_reinsert_lintegral γ A M _
    (measurable_const.indicator measurableSet_Ioc)]
  conv_lhs => rhs; equals (lateralLogAnnulus a b).indicator (fun _ => 1) =>
    funext x
    by_cases hx : x = 0
    · have hm : x ∉ lateralLogAnnulus a b := (·.1 hx)
      rw [indicator_of_notMem hm]
      simp [hx]
    · by_cases hs : -Real.log ‖x‖ ∈ Ioc a b
      · have hm : x ∈ lateralLogAnnulus a b := ⟨hx, hs⟩
        simp [hx, indicator_of_mem hs, indicator_of_mem hm]
      · have hm : x ∉ lateralLogAnnulus a b := (hs ·.2)
        simp [hx, indicator_of_notMem hs, indicator_of_notMem hm]
  rw [lintegral_indicator (measurableSet_lateralLogAnnulus a b), setLIntegral_const, one_mul]

/-- Annulus mass is bounded above and below by the same projected interval mass, with the
measurable radial-window factor. This deterministic identity is valid for every plane measure. -/
theorem lateralProjectedGMC_annular_mass_bounds (γ a b : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) :
    ENNReal.ofReal (Real.exp (-lateralWindowBound γ a b A)) *
        lateralProjectedGMC γ A M (Ioc a b) ≤ M (lateralLogAnnulus a b) ∧
      M (lateralLogAnnulus a b) ≤
        ENNReal.ofReal (Real.exp (lateralWindowBound γ a b A)) *
          lateralProjectedGMC γ A M (Ioc a b) := by
  rw [← lateralProjectedGMC_reinsert_interval]
  constructor
  · rw [← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro s hs
    exact (lateralForwardWeight_window_bounds γ a b A s ⟨hs.1.le, hs.2⟩).1
  · rw [← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro s hs
    exact (lateralForwardWeight_window_bounds γ a b A s ⟨hs.1.le, hs.2⟩).2

/-- Exponentiation of a positive finite exponential factor agrees with the real exponential. -/
theorem ennreal_exp_rpow (x q : ℝ) :
    ENNReal.ofReal (Real.exp x) ^ q = ENNReal.ofReal (Real.exp (x * q)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]

/-- A reciprocal exponential sandwich yields a moment comparison at every real order,
including negative orders and zero masses. Finite masses avoid the extended zero-times-infinity
exception when distributing a negative power. -/
theorem ennreal_rpow_le_of_exp_sandwich (x y : ℝ≥0∞) (C q : ℝ)
    (hy : y ≠ ⊤)
    (hl : ENNReal.ofReal (Real.exp (-C)) * y ≤ x)
    (hu : x ≤ ENNReal.ofReal (Real.exp C) * y) :
    ENNReal.ofReal (Real.exp (-|q| * C)) * y ^ q ≤ x ^ q := by
  by_cases hq : 0 ≤ q
  · have h := ENNReal.rpow_le_rpow hl hq
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hy,
      ennreal_exp_rpow] at h
    rw [abs_of_nonneg hq]
    grind
  · have hq' : 0 ≤ -q := by linarith
    have h := ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hu hq')
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hy,
      ennreal_exp_rpow] at h
    grind

/-- Attenuation used to factor a moment comparison without inverse radial factors. -/
def lateralMomentAttenuation (γ a b q : ℝ) (A : TwoSidedPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-|q| * lateralWindowBound γ a b A))

/-- The attenuation is measurable on the full continuous-path carrier. -/
theorem measurable_lateralMomentAttenuation (γ a b q : ℝ) :
    Measurable (lateralMomentAttenuation γ a b q) := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_lateralWindowBound γ a b).measurable))

/-- The comparison factor is strictly positive and at most one on every path. -/
theorem lateralMomentAttenuation_bounds (γ a b q : ℝ) (A : TwoSidedPath) :
    0 < lateralMomentAttenuation γ a b q A ∧
      lateralMomentAttenuation γ a b q A ≤ 1 := by
  constructor
  · exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · exact le_trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _))
        (lateralWindowBound_nonneg γ a b A)))) (by simp)

/-- Under any probability law, the mean attenuation is a strictly positive finite factor. -/
theorem lateralMomentAttenuation_mean_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ a b q : ℝ)
    (A : Ω → TwoSidedPath) (hA : AEMeasurable A P) :
    0 < (∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P) ∧
      (∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P) ≤ 1 := by
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    obtain ⟨ω, hω⟩ := ((lintegral_eq_zero_iff' ((measurable_lateralMomentAttenuation γ a b q).comp_aemeasurable hA)).mp hz).exists
    exact (ne_of_gt (lateralMomentAttenuation_bounds γ a b q _).1) hω
  · refine le_of_le_of_eq (lintegral_mono (fun ω => (lateralMomentAttenuation_bounds γ a b q _).2)) ?_
    simp

/-- At every real moment order, actual independent radial removal gives the factored lower
bound by the corresponding plane-annulus moment. -/
theorem lateral_interval_moment_annular_comparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ a b q : ℝ) (A : Ω → TwoSidedPath)
    (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ)
    (hA : AEMeasurable A P) (hZ : AEMeasurable Z P)
    (hInd : IndepFun A Z P)
    (hEq : ∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω))
    (hfinite : ∀ᵐ ω ∂P, Z ω (Ioc a b) < ⊤) :
    (∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P) *
        (∫⁻ ω, Z ω (Ioc a b) ^ q ∂P) ≤
      ∫⁻ ω, (M ω (lateralLogAnnulus a b)) ^ q ∂P := by
  let f := lateralMomentAttenuation γ a b q
  let g : Measure ℝ → ℝ≥0∞ := fun μ => μ (Ioc a b) ^ q
  have hf := measurable_lateralMomentAttenuation γ a b q
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Ioc)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hA) (hg.comp_aemeasurable hZ) (hInd.comp hf hg)
  change (∫⁻ ω, f (A ω) * g (Z ω) ∂P) =
    (∫⁻ ω, f (A ω) ∂P) * (∫⁻ ω, g (Z ω) ∂P) at hprod
  rw [← hprod]
  apply lintegral_mono_ae
  filter_upwards [hEq, hfinite] with ω he hfω
  have hb := lateralProjectedGMC_annular_mass_bounds γ a b (A ω) (M ω)
  rw [← he] at hb
  exact ennreal_rpow_le_of_exp_sandwich _ _ _ _ hfω.ne hb.1 hb.2

/-- A finite plane-annulus moment transfers to the given lateral interval at the same order,
including inverse orders. No positive or negative moment assumption is hidden in the source
predicate. -/
theorem sourceLateral_interval_moment_finite_of_annular {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ)
    (Z : Ω → Measure ℝ) (hS : IsSourceLateralProjection P X γ M Z)
    (hZ : AEMeasurable Z P) (a b q : ℝ)
    (hMoment : (∫⁻ ω, M ω (lateralLogAnnulus a b) ^ q ∂P) < ⊤) :
    (∫⁻ ω, Z ω (Ioc a b) ^ q ∂P) < ⊤ := by
  /- Source data already supply independence of the actual radial path and the given lateral
measure. Compatible-cutoff uniqueness is needed to construct source data, not to consume them. -/
  have sourceLateral_exists_independent_radial :
      ∃ A : Ω → TwoSidedPath, AEMeasurable A P ∧ IndepFun A Z P ∧
        (∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω)) := by
    obtain ⟨_, _, A, _, hA, _, _, _, _, _, hInd, he⟩ := hS
    exact ⟨A, hA, hInd.congr (Filter.Eventually.of_forall (fun _ => rfl)) (he.mono (fun _ h => h.symm)), he⟩
  let _ := hS.1.1
  obtain ⟨A, hA, hi, he⟩ := sourceLateral_exists_independent_radial
  exact ENNReal.lt_top_of_mul_ne_top_right (lt_of_le_of_lt (lateral_interval_moment_annular_comparison P γ a b q A M Z hA hZ hi he (by
    filter_upwards [he] with ω hω
    rw [hω]
    let _ := hS.2.1.1 ω
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self)
      (lateralProjectedGMC_Icc_ne_top γ _ _ a b))) hMoment).ne (lateralMomentAttenuation_mean_bounds P γ a b q A hA).1.ne'

/-- Quantitative division of the annular comparison by any deterministic lower bound for
its mean radial factor. The estimate holds at every real order and retains the source mass. -/
theorem lateral_interval_moment_le_annular_div {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ a b q : ℝ) (A : Ω → TwoSidedPath)
    (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ)
    (hA : AEMeasurable A P) (hZ : AEMeasurable Z P) (hInd : IndepFun A Z P)
    (hEq : ∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω))
    (hfinite : ∀ᵐ ω ∂P, Z ω (Ioc a b) < ⊤)
    (η : ℝ) (hη : 0 < η)
    (hRadial : ENNReal.ofReal η ≤ ∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P) :
    (∫⁻ ω, Z ω (Ioc a b) ^ q ∂P) ≤
      (∫⁻ ω, M ω (lateralLogAnnulus a b) ^ q ∂P) / ENNReal.ofReal η := by
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hη)))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact le_trans (mul_le_mul' hRadial le_rfl) (lateral_interval_moment_annular_comparison P γ a b q A M Z
    hA hZ hInd hEq hfinite)

/-- Uniform plane-annulus bounds and a uniform lower radial factor give uniform lateral
bounds. Stationarity then supplies every translate required by the conclusion of
`DOZZ.lateralGMC_interval_moment_range`. The two quantitative analytic inputs are explicit, so
this theorem does not presume their closure from intensity or local finiteness. -/
theorem lateralGMC_uniform_interval_moments_of_annular_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ Kq : Set ℝ)
    (Z : ℝ → Ω → Measure ℝ) (hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ))
    (A : ℝ → Ω → TwoSidedPath) (M : ℝ → Ω → Measure ℂ)
    (hA : ∀ γ ∈ Kγ, AEMeasurable (A γ) P)
    (hInd : ∀ γ ∈ Kγ, IndepFun (A γ) (Z γ) P)
    (hEq : ∀ γ ∈ Kγ, ∀ᵐ ω ∂P,
      Z γ ω = lateralProjectedGMC γ (A γ ω) (M γ ω))
    (a b : ℝ) (η : ℝ) (hη : 0 < η) (C : ℝ≥0∞) (hC : C < ⊤)
    (hRadial : ∀ γ ∈ Kγ, ∀ q ∈ Kq,
      ENNReal.ofReal η ≤ ∫⁻ ω, lateralMomentAttenuation γ a b q (A γ ω) ∂P)
    (hAnnular : ∀ γ ∈ Kγ, ∀ q ∈ Kq,
      (∫⁻ ω, M γ ω (lateralLogAnnulus a b) ^ q ∂P) ≤ C) :
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ γ ∈ Kγ, ∀ q ∈ Kq, ∀ t : ℝ,
      (∫⁻ ω, Z γ ω (Ioc (a + t) (b + t)) ^ q ∂P) ≤ C' := by
  refine ⟨C / ENNReal.ofReal η,
    ENNReal.div_lt_top hC.ne (ne_of_gt (ENNReal.ofReal_pos.mpr hη)), ?_⟩
  intro γ hγ q hq t
  rw [lateralGMC_interval_moment_translation_eq P γ (Z γ) (hZ γ hγ) a b q t]
  have hb := lateral_interval_moment_le_annular_div P γ a b q (A γ) (M γ) (Z γ)
    (hA γ hγ) (hZ γ hγ).2.2.2.1 (hInd γ hγ) (hEq γ hγ)
    ((lateralGMC_interval_mass_finite_ae P γ (Z γ) (hZ γ hγ)).mono (fun _ h => h a b)) η hη (hRadial γ hγ q hq)
  exact hb.trans (ENNReal.div_le_div_right (hAnnular γ hγ q hq) _)

/-- The logarithmic annulus is literally a radial norm annulus. In particular its inner
boundary stays away from zero, as required for local GMC moment estimates. -/
theorem mem_lateralLogAnnulus_iff (a b : ℝ) (x : ℂ) :
    x ∈ lateralLogAnnulus a b ↔ Real.exp (-b) ≤ ‖x‖ ∧ ‖x‖ < Real.exp (-a) := by
  constructor
  · rintro ⟨hx, hleft, hright⟩
    have hn := norm_pos_iff.mpr hx
    constructor
    · rw [← Real.exp_log hn]
      bound
    · rw [← Real.exp_log hn]
      exact Real.exp_lt_exp.mpr (by linarith)
  · rintro ⟨hleft, hright⟩
    have hn := (Real.exp_pos _).trans_le hleft
    refine ⟨norm_ne_zero_iff.mp hn.ne', ?_, ?_⟩
    · have hlog := Real.log_lt_log hn hright
      rw [Real.log_exp] at hlog
      linarith
    · have hlog := Real.log_le_log (Real.exp_pos _) hleft
      rw [Real.log_exp] at hlog
      linarith

/-- The source annulus lies in a fixed ball, independently of the radial witness. -/
theorem lateralLogAnnulus_subset_ball (a b : ℝ) :
    lateralLogAnnulus a b ⊆ Metric.ball 0 (Real.exp (-a)) := by
  intro x hx
  simpa using ((mem_lateralLogAnnulus_iff a b x).mp hx).2

/-!
# Charge-uniform radial comparison factors

The two continuous Brownian half-paths and their independence determine the full radial path
law. Consequently the positive compact-window attenuation has one reference expectation across
all source witnesses. A deterministic charge bound and a bounded exponent range give a uniform
positive lower factor without changing any GMC cutoff or assuming a moment of lateral chaos.
-/

/-- The inward half of a full radial path on the continuous Brownian carrier `BrownianPath`. -/
def radialPositiveHalf (A : TwoSidedPath) : BrownianPath :=
  A.comp ⟨fun t : ℝ≥0 => (t : ℝ), continuous_subtype_val⟩

/-- The outward half, parameterized by positive elapsed time. -/
def radialNegativeHalf (A : TwoSidedPath) : BrownianPath :=
  A.comp ⟨fun t : ℝ≥0 => -(t : ℝ), continuous_subtype_val.neg⟩

/-- Restricting a full path to its positive half is continuous. -/
theorem continuous_radialPositiveHalf : Continuous radialPositiveHalf :=
  ContinuousMap.continuous_precomp _

/-- Restricting a full path to its negative half is continuous. -/
theorem continuous_radialNegativeHalf : Continuous radialNegativeHalf :=
  ContinuousMap.continuous_precomp _

/-- Both halves together are a measurable embedding of the full radial path. -/
theorem measurableEmbedding_radialHalves :
    MeasurableEmbedding (fun A => (radialPositiveHalf A, radialNegativeHalf A)) := by
  apply (continuous_radialPositiveHalf.measurable.prodMk continuous_radialNegativeHalf.measurable).measurableEmbedding
  intro A A' h
  apply ContinuousMap.ext
  intro s
  by_cases hs : 0 ≤ s
  · exact congrArg (·.1 ⟨s, hs⟩) h
  · have he := congrArg (·.2 ⟨-s, (by linarith)⟩) h
    change A (-(-s)) = A' (-(-s)) at he
    simpa using he

/-- Process-coordinate independence is independence of the actual continuous half-paths. -/
theorem radialHalves_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → TwoSidedPath)
    (hi : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P) :
    IndepFun (fun ω => radialPositiveHalf (A ω))
      (fun ω => radialNegativeHalf (A ω)) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ≥0)
  let _ := hDc.to_subtype
  let E : BrownianPath → (D → ℝ) := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval
    (ContinuousMap.measurable_eval ·.1)
  have hinj : Function.Injective E := by
    intro p q hpq
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq)
  have hEmb := hmE.measurableEmbedding hinj
  let r : (ℝ≥0 → ℝ) → (D → ℝ) := fun p t => p t.1
  have hr : Measurable r := Measurable.of_eval (measurable_pi_apply ·.1)
  have hd := hi.comp hr hr
  change IndepFun (E ∘ (fun ω => radialPositiveHalf (A ω)))
    (E ∘ (fun ω => radialNegativeHalf (A ω))) P at hd
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp,
    ← MeasurableSpace.comap_comp, hEmb.comap_eq] at hd
  exact (IndepFun_iff_Indep _ _ P).mpr hd

/-- A measurable actual path half inherits the given Brownian finite laws. -/
theorem radialPositiveHalf_map_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (hB : IsBrownianReal (fun t ω => A ω t) P) :
    IsBrownianReal (fun t p => p t) (P.map (fun ω => radialPositiveHalf (A ω))) := by
  refine ⟨⟨?_⟩, ae_of_all _ (fun p => p.continuous)⟩
  intro I
  have he : Measurable (fun p : BrownianPath => I.restrict p) :=
    (Finset.measurable_restrict I).comp
      (Measurable.of_eval ContinuousMap.measurable_eval)
  refine ⟨he.comp_aemeasurable measurable_id.aemeasurable, ?_⟩
  exact (AEMeasurable.map_map_of_aemeasurable he.aemeasurable (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA)).trans (hB.hasLaw I).map_eq

/-- The outward actual half likewise inherits its Brownian finite laws. -/
theorem radialNegativeHalf_map_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (hB : IsBrownianReal (fun t ω => A ω (-t)) P) :
    IsBrownianReal (fun t p => p t) (P.map (fun ω => radialNegativeHalf (A ω))) := by
  refine ⟨⟨?_⟩, ae_of_all _ (fun p => p.continuous)⟩
  intro I
  have he : Measurable (fun p : BrownianPath => I.restrict p) :=
    (Finset.measurable_restrict I).comp
      (Measurable.of_eval ContinuousMap.measurable_eval)
  refine ⟨he.comp_aemeasurable measurable_id.aemeasurable, ?_⟩
  exact (AEMeasurable.map_map_of_aemeasurable he.aemeasurable (continuous_radialNegativeHalf.measurable.comp_aemeasurable hA)).trans (hB.hasLaw I).map_eq

/-- The Brownian finite laws determine the entire continuous Brownian path measure. -/
theorem brownianPath_measure_unique (μ μ' : Measure BrownianPath)
    (hμ : IsBrownianReal (fun t p => p t) μ)
    (hμ' : IsBrownianReal (fun t p => p t) μ') : μ = μ' := by
  apply brownianPath_measure_eq_of_process_map_eq
  let _ := (hμ.hasLaw_eval 0).isProbabilityMeasure
  let _ := (hμ'.hasLaw_eval 0).isProbabilityMeasure
  have hm : Measurable (fun p : BrownianPath => fun t => p t) :=
    Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)
  have hp := isProjectiveLimit_map (P := μ) hm.aemeasurable
  simp_rw [fun I => (hμ.hasLaw I).map_eq.trans (hμ'.hasLaw I).map_eq.symm] at hp
  exact hp.unique (isProjectiveLimit_map hm.aemeasurable)

/-- Independent Brownian halves determine the full two-sided radial law, on any given
probability space. The independence asserted here is precisely the source radial independence. -/
theorem twoSidedRadial_map_unique {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A A' : Ω → TwoSidedPath)
    (hA : AEMeasurable A P) (hA' : AEMeasurable A' P)
    (hBp : IsBrownianReal (fun t ω => A ω t) P)
    (hBn : IsBrownianReal (fun t ω => A ω (-t)) P)
    (hBp' : IsBrownianReal (fun t ω => A' ω t) P)
    (hBn' : IsBrownianReal (fun t ω => A' ω (-t)) P)
    (hi : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P)
    (hi' : IndepFun (fun ω => fun t : ℝ≥0 => A' ω t)
      (fun ω => fun t : ℝ≥0 => A' ω (-t)) P) : P.map A = P.map A' := by
  let _ := (hBp.hasLaw_eval 0).isProbabilityMeasure
  apply measurableEmbedding_radialHalves.map_injective
  rw [AEMeasurable.map_map_of_aemeasurable
    measurableEmbedding_radialHalves.measurable.aemeasurable hA,
    AEMeasurable.map_map_of_aemeasurable
      measurableEmbedding_radialHalves.measurable.aemeasurable hA']
  change P.map (fun ω => (radialPositiveHalf (A ω), radialNegativeHalf (A ω))) =
    P.map (fun ω => (radialPositiveHalf (A' ω), radialNegativeHalf (A' ω)))
  have hpair := (radialHalves_indepFun P A hi).map_prod_eq_prod_map_map (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) (continuous_radialNegativeHalf.measurable.comp_aemeasurable hA)
  have hpair' := (radialHalves_indepFun P A' hi').map_prod_eq_prod_map_map (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA') (continuous_radialNegativeHalf.measurable.comp_aemeasurable hA')
  change P.map (fun ω => (radialPositiveHalf (A ω), radialNegativeHalf (A ω))) =
    (P.map (fun ω => radialPositiveHalf (A ω))).prod
      (P.map (fun ω => radialNegativeHalf (A ω))) at hpair
  change P.map (fun ω => (radialPositiveHalf (A' ω), radialNegativeHalf (A' ω))) =
    (P.map (fun ω => radialPositiveHalf (A' ω))).prod
      (P.map (fun ω => radialNegativeHalf (A' ω))) at hpair'
  rw [hpair, hpair', brownianPath_measure_unique _ _
    (radialPositiveHalf_map_isBrownian P A hA hBp)
    (radialPositiveHalf_map_isBrownian P A' hA' hBp'), brownianPath_measure_unique _ _
    (radialNegativeHalf_map_isBrownian P A hA hBn)
    (radialNegativeHalf_map_isBrownian P A' hA' hBn')]

/-- One charge-two attenuation controls any smaller charge and any bounded real moment order. -/
theorem lateralMomentAttenuation_charge_two_lower (γ a b q R : ℝ) (A : TwoSidedPath)
    (hγ : 0 < γ) (hγ2 : γ ≤ 2) (hR : 0 ≤ R) (hq : |q| ≤ R) :
    lateralMomentAttenuation 2 a b R A ≤ lateralMomentAttenuation γ a b q A := by
  /- The subcritical charge range bounds every source radial exponent by its charge-two
comparison exponent. The charge-two path weight is only a deterministic comparison function. -/
  have lateralWindowBound_le_charge_two : lateralWindowBound γ a b A ≤ lateralWindowBound 2 a b A := by
    have hcoef : |γ * Q γ| ≤ 4 := by
      rw [gamma_mul_Q_eq γ hγ.ne', abs_of_nonneg (by positivity)]
      nlinarith
    unfold lateralWindowBound
    conv_rhs => rhs; lhs; norm_num [Q]
    rw [abs_of_pos hγ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg hR, neg_mul, neg_mul]
  apply neg_le_neg
  exact mul_le_mul hq (lateralWindowBound_le_charge_two)
    (lateralWindowBound_nonneg γ a b A) hR

/-- For a family of source radial witnesses with bounded charges and moment orders, the
comparison factor has a single strictly positive lower mean. This closes the radial uniformity
input in annular moment transfer without any estimate on the chaos itself. -/
theorem lateralMomentAttenuation_uniform_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ Kq : Set ℝ)
    (hKγ : Kγ.Nonempty) (A : ℝ → Ω → TwoSidedPath)
    (hA : ∀ γ ∈ Kγ, AEMeasurable (A γ) P)
    (hBp : ∀ γ ∈ Kγ, IsBrownianReal (fun t ω => A γ ω t) P)
    (hBn : ∀ γ ∈ Kγ, IsBrownianReal (fun t ω => A γ ω (-t)) P)
    (hi : ∀ γ ∈ Kγ, IndepFun (fun ω => fun t : ℝ≥0 => A γ ω t)
      (fun ω => fun t : ℝ≥0 => A γ ω (-(t : ℝ))) P)
    (hγ : ∀ γ ∈ Kγ, 0 < γ ∧ γ ≤ 2)
    (a b R : ℝ) (hR : 0 ≤ R) (hq : ∀ q ∈ Kq, |q| ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ γ ∈ Kγ, ∀ q ∈ Kq,
      ENNReal.ofReal η ≤ ∫⁻ ω, lateralMomentAttenuation γ a b q (A γ ω) ∂P := by
  obtain ⟨γ₀, hγ₀⟩ := hKγ
  let _ := ((hBp γ₀ hγ₀).hasLaw_eval 0).isProbabilityMeasure
  have hm := lateralMomentAttenuation_mean_bounds P 2 a b R (A γ₀) (hA γ₀ hγ₀)
  have hmt := (lt_of_le_of_lt hm.2 (by simp : (1 : ℝ≥0∞) < ⊤)).ne
  refine ⟨(∫⁻ ω, lateralMomentAttenuation 2 a b R (A γ₀ ω) ∂P).toReal, ENNReal.toReal_pos hm.1.ne' hmt, ?_⟩
  intro γ hγm q hqm
  rw [ENNReal.ofReal_toReal hmt]
  have hlaw := twoSidedRadial_map_unique P (A γ₀) (A γ)
    (hA γ₀ hγ₀) (hA γ hγm) (hBp γ₀ hγ₀) (hBn γ₀ hγ₀)
    (hBp γ hγm) (hBn γ hγm) (hi γ₀ hγ₀) (hi γ hγm)
  change _ ≤ _
  conv_lhs => equals ∫⁻ ω, lateralMomentAttenuation 2 a b R ((A γ) ω) ∂P =>
    have hm := measurable_lateralMomentAttenuation 2 a b R
    have he := lintegral_map' hm.aemeasurable (hA γ₀ hγ₀)
    have he' := lintegral_map' hm.aemeasurable (hA γ hγm)
    grind
  exact lintegral_mono (fun ω => lateralMomentAttenuation_charge_two_lower
    γ a b q R _ (hγ γ hγm).1 (hγ γ hγm).2 hR (hq q hqm))

/-- The full source witness includes precisely the Brownian and independence facts used for
uniform annular comparison. They are extracted from the existing given chaos. -/
theorem sourceLateral_radial_comparison_witness
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (γ : ℝ)
    (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ) (hS : IsSourceLateralProjection P X γ M Z) :
    ∃ A : Ω → TwoSidedPath, AEMeasurable A P ∧
      IsBrownianReal (fun t ω => A ω t) P ∧
      IsBrownianReal (fun t ω => A ω (-t)) P ∧
      IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
        (fun ω => fun t : ℝ≥0 => A ω (-t)) P ∧
      IndepFun A Z P ∧
      (∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω)) := by
  obtain ⟨_, _, A, _, hA, _, hBp, hBn, hi, _, hInd, he⟩ := hS
  exact ⟨A, hA, hBp, hBn, hi,
    hInd.congr (Eventually.of_forall (fun _ => rfl))
      (he.mono (fun _ h => h.symm)), he⟩

/-- A compact nonempty real exponent set admits a nonnegative absolute bound. -/
theorem compact_moment_absolute_bound (Kq : Set ℝ) (hKq : IsCompact Kq)
    (hne : Kq.Nonempty) : ∃ R : ℝ, 0 ≤ R ∧ ∀ q ∈ Kq, |q| ≤ R := by
  obtain ⟨q₀, hq₀, hmax⟩ := hKq.exists_isMaxOn hne continuous_abs.continuousOn
  exact ⟨|q₀|, abs_nonneg _, fun q hq => hmax hq⟩

/-- The source witnesses can be chosen from arbitrary given lateral chaos. A uniform annular
GMC estimate, stated for every source witness, is sufficient for the entire translated interval
conclusion. No decomposition theorem is consumed. -/
theorem lateralGMC_uniform_interval_moments_of_all_source_annular
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ Kq : Set ℝ)
    (hKq : IsCompact Kq) (Z : ℝ → Ω → Measure ℝ)
    (hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ))
    (a b : ℝ) (C : ℝ≥0∞) (hC : C < ⊤)
    (hAnnular : ∀ γ ∈ Kγ, ∀ q ∈ Kq, ∀ X M,
      IsSourceLateralProjection P X γ M (Z γ) →
      (∫⁻ ω, (M ω (lateralLogAnnulus a b)) ^ q ∂P) ≤ C) :
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ γ ∈ Kγ, ∀ q ∈ Kq, ∀ t : ℝ,
      (∫⁻ ω, Z γ ω (Ioc (a + t) (b + t)) ^ q ∂P) ≤ C' := by
  classical
  have hex : ∀ γ : ℝ, ∃ X : Ω → Distr, ∃ M : Ω → Measure ℂ,
      γ ∈ Kγ → IsSourceLateralProjection P X γ M (Z γ) := by
    intro γ
    by_cases hγ : γ ∈ Kγ
    · obtain ⟨X, M, hs⟩ := (hZ γ hγ).2.2.2.2.2.2.2.2
      grind
    · exact ⟨fun _ => 0, fun _ => 0, fun hm => False.elim (hγ hm)⟩
  choose X M hS using hex
  /- For arbitrary given lateral chaos, compact exponent uniformity transfers from its source
annulus with no additional radial estimate. This is the complete independent assembly for the
interval moment layer; the sole analytic input is the uniform source-annulus GMC moment bound. -/
  have hAnnular : ∀ γ ∈ Kγ, ∀ q ∈ Kq,
    (∫⁻ ω, M γ ω (lateralLogAnnulus a b) ^ q ∂P) ≤ C := fun γ hγ q hq => hAnnular γ hγ q hq (X γ) (M γ) (hS γ hγ)
  classical
  by_cases hneγ : Kγ.Nonempty
  · by_cases hneq : Kq.Nonempty
    · have hex : ∀ γ : ℝ, ∃ A : Ω → TwoSidedPath, γ ∈ Kγ →
          AEMeasurable A P ∧
          IsBrownianReal (fun t ω => A ω t) P ∧
          IsBrownianReal (fun t ω => A ω (-t)) P ∧
          IndepFun (fun ω => fun t : ℝ≥0 => A ω (t : ℝ))
            (fun ω => fun t : ℝ≥0 => A ω (-(t : ℝ))) P ∧
          IndepFun A (Z γ) P ∧
          (∀ᵐ ω ∂P, Z γ ω = lateralProjectedGMC γ (A ω) (M γ ω)) := by
        intro γ
        by_cases hγ : γ ∈ Kγ
        · obtain ⟨A, hA⟩ := sourceLateral_radial_comparison_witness
            P _ γ _ _ (hS γ hγ)
          grind
        · exact ⟨fun _ => 0, fun hm => False.elim (hγ hm)⟩
      choose A hA using hex
      obtain ⟨R, hR, hq⟩ := compact_moment_absolute_bound Kq hKq hneq
      obtain ⟨η, hη, hRadial⟩ := lateralMomentAttenuation_uniform_lower
        P Kγ Kq hneγ A (fun γ hγ => (hA γ hγ).1)
        (fun γ hγ => (hA γ hγ).2.1) (fun γ hγ => (hA γ hγ).2.2.1)
        (fun γ hγ => (hA γ hγ).2.2.2.1)
        (fun γ hγ => ⟨(hZ γ hγ).1, (hZ γ hγ).2.1.le⟩) a b R hR hq
      exact lateralGMC_uniform_interval_moments_of_annular_comparison
        P Kγ Kq Z hZ A M (fun γ hγ => (hA γ hγ).1)
        (fun γ hγ => (hA γ hγ).2.2.2.2.1)
        (fun γ hγ => (hA γ hγ).2.2.2.2.2) a b η hη C hC hRadial hAnnular
    · refine ⟨0, by simp, ?_⟩
      intro γ hγ q hq
      exact False.elim (hneq ⟨q, hq⟩)
  · refine ⟨0, by simp, ?_⟩
    intro γ hγ
    exact False.elim (hneγ ⟨γ, hγ⟩)

/-!
# Initial-block inverse estimates for the two-sided reflection mass

For arbitrary continuous radial paths and an independent given lateral chaos, the initial
positive-time block gives an inverse-moment estimate. It uses one lateral measure throughout;
no independence between its two half-lines is required. The radial exponential-supremum
estimate and the lateral inverse-moment estimate remain explicit analytic inputs.
-/

/-- Nonpositive powers reverse mass inequalities, including at zero and infinity. -/
theorem ennreal_rpow_antitone_nonpos (x y : ℝ≥0∞) (q : ℝ)
    (hxy : x ≤ y) (hq : q ≤ 0) : y ^ q ≤ x ^ q := by
  simpa [← ENNReal.rpow_neg, neg_neg] using ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy (neg_nonneg.mpr hq))

/-- Local finiteness makes the actual full reflection mass AE measurable for any AE measurable
path pair; a conditioned law is not needed for this carrier fact. -/
theorem twoSidedReflectionMass_aemeasurable_of_lateral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : IsLateralGMCOf P γ Z) :
    AEMeasurable (twoSidedReflectionMass γ B Z) P := by
  have hp := hB.prodMk hZ.2.2.2.1
  exact (aemeasurable_reflectionMassInput_map_of_locallyFinite P γ
    (fun ω => (B ω, Z ω)) hp (by
      filter_upwards [hZ.2.2.2.2.1] with ω hω
      intro n
      exact hω _ n)).comp_aemeasurable hp

/-- Every real moment integrand of the actual reflection mass is AE measurable. -/
theorem twoSidedReflectionMass_rpow_aemeasurable_of_lateral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : IsLateralGMCOf P γ Z) :
    AEMeasurable (fun ω => twoSidedReflectionMass γ B Z ω ^ q) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
    (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z hB hZ)

/-- A finite strictly negative moment implies almost sure positive reflection mass. -/
theorem twoSidedReflectionMass_pos_ae_of_negative_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : IsLateralGMCOf P γ Z) (hq : q < 0)
    (hm : (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ q ∂P) < ⊤) :
    ∀ᵐ ω ∂P, 0 < twoSidedReflectionMass γ B Z ω := by
  filter_upwards [(ae_lt_top' (twoSidedReflectionMass_rpow_aemeasurable_of_lateral
    P γ q B Z hB hZ) hm.ne)] with ω hω
  apply pos_iff_ne_zero.mpr
  intro hz
  rw [hz, ENNReal.zero_rpow_of_neg hq] at hω
  exact lt_irrefl _ hω

/-- A finite strictly positive moment implies almost sure finite reflection mass. -/
theorem twoSidedReflectionMass_finite_ae_of_positive_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : IsLateralGMCOf P γ Z) (hq : 0 < q)
    (hm : (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ q ∂P) < ⊤) :
    ∀ᵐ ω ∂P, twoSidedReflectionMass γ B Z ω < ⊤ := by
  filter_upwards [(ae_lt_top' (twoSidedReflectionMass_rpow_aemeasurable_of_lateral
    P γ q B Z hB hZ) hm.ne)] with ω hω
  apply lt_top_iff_ne_top.mpr
  intro hz
  rw [hz, ENNReal.top_rpow_of_pos hq] at hω
  exact lt_irrefl _ hω

/-- Two enclosing moment bounds control every intervening reflection moment. -/
theorem twoSidedReflectionMass_moment_le_endpoints
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ l u q : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : IsLateralGMCOf P γ Z)
    (hl : l ≤ q) (hu : q ≤ u) :
    (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ q ∂P) ≤
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ l ∂P) +
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ u ∂P) := by
  /- Two endpoint moments bound every exponent between them. -/
  exact le_of_le_of_eq (lintegral_mono (fun ω => ennreal_rpow_le_endpoint_sum _ hl hu)) (lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z hB hZ)) _)

/-- The two conditioned-process clauses already imply AE measurability of the whole path pair. -/
theorem conditionedPair_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → BrownianPath × BrownianPath) (ν : ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) : AEMeasurable B P :=
  hB.1.1.prodMk hB.2.1.1

/-- Endpoint moment bounds assemble the exact uniform moment conclusion for a family of
reflection data. The enclosing orders and their bounds are supplied explicitly. -/
theorem twoSidedReflectionMass_uniform_moments_of_endpoints
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ Kν Kq : Set ℝ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : ℝ → Ω → Measure ℝ)
    (hData : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      IsTwoSidedConditionedBrownianProcess P (B ν) ν ∧
        IsLateralGMCOf P γ (Z γ) ∧ IndepFun (B ν) (Z γ) P)
    (l u : ℝ) (hl : ∀ q ∈ Kq, l ≤ q) (hu : ∀ q ∈ Kq, q ≤ u)
    (Cl Cu : ℝ≥0∞) (hCl : Cl < ⊤) (hCu : Cu < ⊤)
    (hLower : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      (∫⁻ ω, twoSidedReflectionMass γ (B ν) (Z γ) ω ^ l ∂P) ≤ Cl)
    (hUpper : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      (∫⁻ ω, twoSidedReflectionMass γ (B ν) (Z γ) ω ^ u ∂P) ≤ Cu) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Kγ, ∀ ν ∈ Kν, ∀ q ∈ Kq,
      (∫⁻ ω, twoSidedReflectionMass γ (B ν) (Z γ) ω ^ q ∂P) ≤ C := by
  refine ⟨Cl + Cu, ENNReal.add_lt_top.mpr ⟨hCl, hCu⟩, ?_⟩
  intro γ hγ ν hν q hq
  have hd := hData γ hγ ν hν
  exact (twoSidedReflectionMass_moment_le_endpoints P γ l u q (B ν) (Z γ)
    (conditionedPair_aemeasurable P (B ν) ν hd.1) hd.2.1 (hl q hq) (hu q hq)).trans
    (add_le_add (hLower γ hγ ν hν) (hUpper γ hγ ν hν))

/-!
# Brownian window exponential moments

Reflection gives a Gaussian tail for the absolute compact-window norm. A direct sum over
integer norm levels proves every exponential moment and keeps the bound uniform over bounded
exponential orders. These are the Brownian unit-increment estimates in the positive conditioned
half-cylinder block argument; no conditioned-process coupling is constructed here.
-/

/-- The absolute supremum on the unit Brownian time window. -/
def brownianUnitNorm (p : BrownianPath) : ℝ :=
  ‖p.restrict (Icc 0 (1 : ℝ≥0))‖

/-- The window norm is continuous on the full path carrier. -/
theorem continuous_brownianUnitNorm : Continuous brownianUnitNorm :=
  continuous_norm.comp (ContinuousMap.continuous_restrict _)

/-- The absolute supremum is attained on this compact time window. -/
theorem brownianUnitNorm_attained (p : BrownianPath) :
    ∃ t : ℝ≥0, t ≤ 1 ∧ |p t| = brownianUnitNorm p := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ≥0) ≤ 1))
    (continuous_abs.comp p.continuous).continuousOn
  refine ⟨t, ht.2, le_antisymm ?_ ?_⟩
  · exact (p.restrict (Icc 0 1)).norm_coe_le_norm ⟨t, ht⟩
  · exact (ContinuousMap.norm_le _ (abs_nonneg _)).mpr (hmax ·.2)

/-- The corresponding lower Gaussian tail has the same bound. -/
theorem brownian_unit_negative_terminal_tail_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (r : ℝ) (hr : 0 < r) :
    P {p | r < -p 1} ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
  have hb := brownian_terminal_event_bound hB.neg.toIsPreBrownianReal 1 _ _
    {p | r < -p 1} (fun p hp => by
      dsimp [Membership.mem] at hp
      change -r * (-p 1) ≤ -r ^ 2
      nlinarith)
  have he : -r ^ 2 + (-r) ^ 2 * (1 : ℝ) / 2 = -r ^ 2 / 2 := by ring
  simpa only [NNReal.coe_one, he] using hb

/-- Reflection on both signs bounds the absolute unit-window norm tail by four Gaussian tails. -/
theorem brownianUnitNorm_tail_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (r : ℝ) (hr : 0 < r) :
    P {p | r ≤ brownianUnitNorm p} ≤
      4 * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
  /- The terminal Gaussian upper tail has its usual optimized Chernoff bound. -/
  have brownian_unit_terminal_tail_le : P {p | r < p 1} ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
    have hb := brownian_terminal_event_bound hB.toIsPreBrownianReal 1 (-r) (-r ^ 2)
      {p | r < p 1} (fun p hp => by dsimp [Membership.mem] at hp; nlinarith)
    have he : -r ^ 2 + (-r) ^ 2 * 1 / 2 = -r ^ 2 / 2 := by ring
    simpa only [NNReal.coe_one, he] using hb
  trans P {p | ∃ t ≤ 1, r ≤ p t} +
    P {p | ∃ t ≤ 1, r ≤ -p t}
  · exact le_trans (measure_mono (by
      intro p hp
      obtain ⟨t, ht, he⟩ := brownianUnitNorm_attained p
      change r ≤ _ at hp
      rw [← he] at hp
      have h := le_abs.mp hp
      rcases h with h | h
      · grind
      · grind)) (measure_union_le _ _)
  refine le_of_eq_of_le (b := 2 * P {p | r < p 1} + 2 * P {p | r < -p 1}) ?_ ?_
  · have hn := brownian_runningMaximum_reflection hB.neg r hr 1 (by norm_num)
    change P {p | ∃ t ≤ 1, r ≤ -p t} = 2 * P {p | r < -p 1} at hn
    rw [brownian_runningMaximum_reflection hB r hr 1 (by norm_num), hn]
  refine le_of_le_of_eq (add_le_add (mul_le_mul' le_rfl (brownian_unit_terminal_tail_le))
    (mul_le_mul' le_rfl (brownian_unit_negative_terminal_tail_le P hB r hr))) ?_
  ring

/-- The same tail bound also covers the zero integer level with probability normalization. -/
theorem brownianUnitNorm_nat_tail_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (n : ℕ) :
    P {p | n ≤ brownianUnitNorm p} ≤
      4 * ENNReal.ofReal (Real.exp (-n ^ 2 / 2)) := by
  by_cases hn : n = 0
  · subst n
    let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
    simpa using prob_le_one.trans (by norm_num)
  · exact brownianUnitNorm_tail_le P hB n (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- A nonnegative real variable can be bounded by its integer lower-level exponential sum. -/
theorem ennreal_exp_le_integer_levels (x θ : ℝ) (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    ENNReal.ofReal (Real.exp (θ * x)) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (θ * (n + 1))) *
        {y : ℝ | n ≤ y}.indicator (fun _ => 1) x := by
  let n := Nat.floor x
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx
  have hn' : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  refine le_trans ?_ (ENNReal.le_tsum (f := fun k : ℕ =>
    ENNReal.ofReal (Real.exp (θ * (k + 1))) *
      {y : ℝ | k ≤ y}.indicator (fun _ => 1) x) n)
  simp_all
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hn'.le hθ))

/-- The quadratic Gaussian tail wins over every exponential weight. -/
theorem summable_brownianWindow_exponential_series (θ : ℝ) :
    Summable (fun n : ℕ => Real.exp (θ * (n + 1) - n ^ 2 / 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (θ + 1))
  rw [← summable_nat_add_iff N]
  apply (Real.summable_exp_neg_nat.mul_left (Real.exp θ)).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le)
  intro n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : 0 ≤ ((n + N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnN : N ≤ ((n + N : ℕ) : ℝ) := by norm_num
  have hm := mul_le_mul_of_nonneg_right (hN.trans hnN) hx
  have hnn : n ≤ ((n + N : ℕ) : ℝ) := by norm_num
  nlinarith

/-- The deterministic series constant for a unit-window exponential moment. -/
def brownianWindowExponentialConstant (θ : ℝ) : ℝ≥0∞ :=
  4 * ∑' n : ℕ, ENNReal.ofReal
    (Real.exp (θ * ((n : ℝ) + 1) - (n : ℝ) ^ 2 / 2))

/-- Every such deterministic constant is finite. -/
theorem brownianWindowExponentialConstant_lt_top (θ : ℝ) :
    brownianWindowExponentialConstant θ < ⊤ := ENNReal.mul_lt_top (by norm_num)
    (summable_brownianWindow_exponential_series θ).tsum_ofReal_lt_top

/-- The actual unit-window exponential moment has the explicit finite Gaussian-series bound. -/
theorem brownianUnitNorm_exponential_moment_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (θ * brownianUnitNorm p)) ∂P) ≤
      brownianWindowExponentialConstant θ := by
  let f : ℕ → BrownianPath → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal (Real.exp (θ * (n + 1))) *
      {p : BrownianPath | n ≤ brownianUnitNorm p}.indicator (fun _ => 1) p
  trans ∑' n, ∫⁻ p, f n p ∂P
  · exact le_of_le_of_eq (by
      apply lintegral_mono
      intro p
      exact ennreal_exp_le_integer_levels _ θ (norm_nonneg _) hθ) (lintegral_tsum (fun n => ((fun n => measurable_const.mul
      (measurable_const.indicator
        (measurableSet_le measurable_const continuous_brownianUnitNorm.measurable))) n).aemeasurable))
  refine le_of_le_of_eq (b := ∑' n : ℕ, 4 * ENNReal.ofReal
    (Real.exp (θ * ((n : ℝ) + 1) - (n : ℝ) ^ 2 / 2))) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro n
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_indicator
      (measurableSet_le measurable_const continuous_brownianUnitNorm.measurable),
      setLIntegral_const, one_mul]
    exact (mul_le_mul' le_rfl (brownianUnitNorm_nat_tail_le P hB n)).trans_eq (by
      rw [← mul_assoc, mul_comm _ 4, mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg, neg_div])
  rw [ENNReal.tsum_mul_left]; rfl

/-- A deterministic restart preserves the full continuous Brownian path law. -/
theorem brownianPath_deterministic_shift_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (s : ℝ≥0) :
    P.map (brownianShiftPath s) = P := by
  apply brownianPath_measure_eq_of_process_map_eq
  have hm : Measurable (brownianShiftPath s) :=
    continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map
    (Measurable.of_eval (fun t => ContinuousMap.measurable_eval t)) hm]
  exact brownian_shift_process_map_eq hB.toIsPreBrownianReal
    ContinuousMap.measurable_eval s

/-!
# Positive blocks under the upper-conditioned Brownian law

The source comparison uses negative-drift Brownian motion conditioned below one. Its actual
normalized whole-path law is already constructed by Williams. Here its unit-block envelopes
are bounded by the truncated endpoint moment and an independent Brownian unit-increment
exponential. The endpoint bound gives summable decay. The resulting envelopes also bound blocks
of any given lateral measure, without splitting its half-lines into independent measures.
-/

/-- A positive unit-block exponential envelope on the continuous path carrier. -/
def positiveBlockEnvelope (γ : ℝ) (n : ℝ≥0) (p : BrownianPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * p n + |γ| * brownianUnitNorm (brownianShiftPath n p)))

/-- The envelope is measurable as a function of the actual full path. -/
theorem measurable_positiveBlockEnvelope (γ : ℝ) (n : ℝ≥0) :
    Measurable (positiveBlockEnvelope γ n) := by
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul (ContinuousMap.measurable_eval n)).add
      (measurable_const.mul (continuous_brownianUnitNorm.measurable.comp (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id))))))

/-- A block of the positive half-cylinder for an arbitrary continuous radial path and measure. -/
def positiveLateralBlock (γ : ℝ) (n : ℝ≥0)
    (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (n : ℝ) ((n : ℝ) + 1),
    ENNReal.ofReal (Real.exp (γ * p (Real.toNNReal s))) ∂μ

/-- The actual block mass is bounded by the radial envelope times the lateral block mass. -/
theorem positiveLateralBlock_le_envelope (γ : ℝ) (hγ : 0 ≤ γ) (n : ℝ≥0)
    (p : BrownianPath) (μ : Measure ℝ) :
    positiveLateralBlock γ n p μ ≤
      positiveBlockEnvelope γ n p * μ (Ioc n (n + 1)) := by
  rw [← setLIntegral_const]
  apply setLIntegral_mono' measurableSet_Ioc
  intro s hs
  let t : ℝ≥0 := ⟨s - n, sub_nonneg.mpr hs.1.le⟩
  have hn := ((brownianShiftPath n p).restrict (Icc 0 1)).norm_coe_le_norm ⟨t, ⟨bot_le, by exact_mod_cast (by
    change s - n ≤ 1
    linarith [hs.2])⟩⟩
  change |p (n + t) - p n| ≤ brownianUnitNorm _ at hn
  have hex : p (Real.toNNReal s) ≤ p n + brownianUnitNorm (brownianShiftPath n p) := by
    rw [show Real.toNNReal s = n + t by
      apply NNReal.eq_iff.mpr
      rw [Real.coe_toNNReal s (n.coe_nonneg.trans hs.1.le), NNReal.coe_add]
      change s = n + (s - n)
      ring]
    have hle := (le_abs_self (p (n + t) - p n)).trans hn
    linarith
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonneg hγ]
  nlinarith

/-- Independent radial and lateral inputs factor the arbitrary given-chaos block estimate. -/
theorem positiveLateralBlock_moment_le_independent_envelope
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ)
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (n : ℝ≥0)
    (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P) (hi : IndepFun B Z P) :
    (∫⁻ ω, positiveLateralBlock γ n (B ω) (Z ω) ^ q ∂P) ≤
      (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω) ∂P) *
        (∫⁻ ω, (Z ω (Ioc n (n + 1))) ^ q ∂P) := by
  let f : BrownianPath → ℝ≥0∞ := positiveBlockEnvelope (q * γ) n
  let g : Measure ℝ → ℝ≥0∞ := fun μ => μ (Ioc n (n + 1)) ^ q
  have hf : Measurable f := measurable_positiveBlockEnvelope _ _
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Ioc)
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hB) (hg.comp_aemeasurable hZ) (hi.comp hf hg)
  change (∫⁻ ω, f (B ω) * g (Z ω) ∂P) =
    (∫⁻ ω, f (B ω) ∂P) * (∫⁻ ω, g (Z ω) ∂P) at he
  rw [← he]
  apply lintegral_mono
  intro ω
  have hb := ENNReal.rpow_le_rpow (positiveLateralBlock_le_envelope γ hγ n (B ω) (Z ω)) hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq] at hb
  conv at hb => rhs; lhs; equals positiveBlockEnvelope (q * γ) n (B ω) =>
    simp only [positiveBlockEnvelope, ennreal_exp_rpow]
    rw [abs_of_nonneg hγ, abs_of_nonneg (mul_nonneg hq hγ)]
    congr 2
    ring
  exact hb

/-- Integer open-closed unit intervals partition the positive real half-line. -/
theorem positive_unit_intervals_union :
    (⋃ n : ℕ, Ioc (n : ℝ) (n + 1)) = Ioi 0 := by
  ext s
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    grind
  · intro hs
    let n := Nat.ceil s - 1
    have he : (n : ℝ) + 1 = Nat.ceil s := by exact_mod_cast Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hs)
    apply mem_iUnion.mpr
    refine ⟨n, ?_, ?_⟩
    · have hc := Nat.ceil_lt_add_one hs.le
      linarith
    · exact he ▸ Nat.le_ceil s

/-- The positive unit intervals are disjoint even at their shared integer endpoints. -/
theorem positive_unit_intervals_pairwise_disjoint :
    Pairwise (fun m n : ℕ => Disjoint (Ioc (m : ℝ) ((m : ℝ) + 1))
      (Ioc (n : ℝ) ((n : ℝ) + 1))) := by
  intro m n hmn
  apply disjoint_left.mpr
  intro x hm hn
  rcases lt_or_gt_of_ne hmn with h | h
  · have he : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.add_one_le_iff.mpr h
    grind
  · have he : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.add_one_le_iff.mpr h
    grind

/-- Integrating the exponential radial weight over the positive half-line. -/
def positiveLateralMass (γ : ℝ) (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * p (Real.toNNReal s))) ∂μ

/-- The actual positive half-mass is precisely the sum of its unit blocks. -/
theorem positiveLateralMass_eq_tsum_blocks (γ : ℝ) (p : BrownianPath) (μ : Measure ℝ) :
    positiveLateralMass γ p μ = ∑' n : ℕ, positiveLateralBlock γ n p μ := by
  unfold positiveLateralMass positiveLateralBlock
  exact positive_unit_intervals_union.symm ▸ lintegral_iUnion (fun _ => measurableSet_Ioc)
    positive_unit_intervals_pairwise_disjoint _

/-- Infinite Minkowski assembly for nonnegative block masses, using their actual root moments. -/
theorem lintegral_tsum_rpow_le_root_moments_power
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℕ → Ω → ℝ≥0∞)
    (hF : ∀ n, AEMeasurable (F n) P) (q : ℝ) (hq : 1 ≤ q)
    : (∫⁻ ω, (∑' n, F n ω) ^ q ∂P) ≤
      (∑' n, (∫⁻ ω, (F n ω) ^ q ∂P) ^ (1 / q)) ^ q := by
  have hqp := lt_of_lt_of_le zero_lt_one hq
  exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun N =>
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (by
        fun_prop))
    (ae_of_all _ (by
      intro ω N M hNM
      apply ENNReal.rpow_le_rpow _ hqp.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun _ _ _ => bot_le))) (ae_of_all _ (fun ω => ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (ENNReal.tendsto_nat_tsum (fun n => F n ω))))) (by
    have lintegral_finset_rpow_root_le_sum (S : Finset ℕ) :
        (∫⁻ ω, (∑ n ∈ S, F n ω) ^ q ∂P) ^ (1 / q) ≤
          ∑ n ∈ S, (∫⁻ ω, F n ω ^ q ∂P) ^ (1 / q) := by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, lintegral_zero,
          ENNReal.zero_rpow_of_pos (lt_of_lt_of_le zero_lt_one hq),
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hq))]
        exact le_rfl
      | @insert n S hn ih =>
        have hs : AEMeasurable (fun ω => ∑ i ∈ S, F i ω) P :=
          by
            convert Finset.aemeasurable_sum S (fun i _ => hF i) using 1
            funext ω
            exact (Finset.sum_apply ω S F).symm
        have hb := ENNReal.lintegral_Lp_add_le (hF n) hs hq
        simp only [Finset.sum_insert hn]
        exact hb.trans (add_le_add le_rfl ih)
    intro N
    have he := ENNReal.rpow_le_rpow ((lintegral_finset_rpow_root_le_sum (Finset.range N)).trans
      (ENNReal.sum_le_tsum (Finset.range N))) hqp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hqp.ne', ENNReal.rpow_one] at he
    exact he)

/-!
# Uniform positive half-cylinder moments

Compact charge and positive-drift ranges give one below-one normalization bound and one
Brownian increment exponential bound. The resulting geometric block sequence and its positive
roots are summable with common constants. Infinite Minkowski transfers a uniform moment of the
given lateral unit interval to the entire upper-conditioned half-cylinder. The enclosing-order
lemma keeps the full strict subcritical margin needed by the proof of the reflection
statements.
-/

/-- Compact positive drift ranges have a common positive lower endpoint and finite upper
endpoint, without prescribing a particular normalization of the parameter set. -/
theorem conditioned_compact_positive_drift_bounds
    (Kν : Set ℝ) (hKν : IsCompact Kν) (hne : Kν.Nonempty)
    (hν : ∀ ν ∈ Kν, 0 < ν) :
    ∃ ν₀ N : ℝ, 0 < ν₀ ∧ ∀ ν ∈ Kν, ν₀ ≤ ν ∧ ν ≤ N := by
  obtain ⟨ν₀, hlo, hmin⟩ := hKν.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨N, hhi, hmax⟩ := hKν.exists_isMaxOn hne continuous_id.continuousOn
  exact ⟨ν₀, N, hν ν₀ hlo, fun ν h => ⟨hmin h, hmax h⟩⟩

/-- Inserting orders zero and one before taking compact extrema gives a negative lower
endpoint and an upper endpoint above one, while preserving strict subcritical slack. This
lets the two-sided assembly use inverse bounds and infinite Minkowski at the same endpoints. -/
theorem lateralGMC_compact_moment_endpoints_across_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Kγ Kq : Set ℝ) (hKγ : IsCompact Kγ) (hKq : IsCompact Kq)
    (hγne : Kγ.Nonempty) (Z : ℝ → Ω → Measure ℝ)
    (hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ))
    (hq : ∀ γ ∈ Kγ, ∀ q ∈ Kq, q < 4 / γ ^ 2) :
    ∃ l u δ : ℝ, l < 0 ∧ 1 < u ∧ 0 < δ ∧
      (∀ q ∈ Kq, l < q ∧ q < u) ∧ (∀ γ ∈ Kγ, u + δ ≤ 4 / γ ^ 2) := by
  let K := Kq ∪ ({0, 1})
  have hK : IsCompact K := hKq.union (Set.toFinite _).isCompact
  have h0 : 0 ∈ K := Or.inr (by simp)
  have h1 : 1 ∈ K := Or.inr (by simp)
  obtain ⟨l, u, δ, hδ, hend, hmargin⟩ := lateralGMC_compact_moment_endpoints
    Kγ K hKγ hK hγne ⟨0, h0⟩ (fun γ hγ => (hZ γ hγ).1) (by
      intro γ hγ q hqm
      have hγp := (hZ γ hγ).1
      have hγhi := (hZ γ hγ).2.1
      have hs : 0 < γ ^ 2 := sq_pos_of_pos hγp
      rcases hqm with hqm | hqm
      · exact hq γ hγ q hqm
      · have hq01 : q = 0 ∨ q = 1 := by assumption
        rcases hq01 with rfl | rfl
        · positivity
        · apply (lt_div_iff₀ hs).mpr
          nlinarith)
  grind

end DOZZ.Proofs
