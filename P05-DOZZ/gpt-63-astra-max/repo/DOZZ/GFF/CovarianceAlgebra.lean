/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import GaussianFields
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public noncomputable section

section

/-!
# DOZZ.GFF.Potential

The unit-circle potential for the equator-pinned covariance, together with the integrability
needed to define its circle pairings.
-/

open MeasureTheory
open Set
open scoped ENNReal Interval

namespace DOZZ

/-- The probability measure on the unit circle centered at the origin. -/
theorem circleMeasure_zero_isProbability : IsProbabilityMeasure (circleMeasure 0 0) := by
  refine ⟨?_⟩
  rw [circleMeasure, neg_zero, Real.exp_zero, Measure.smul_apply,
    Measure.map_apply (measurable_circleMap 0 1) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp only [sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity)]; norm_num

attribute [instance] circleMeasure_zero_isProbability

/-- Integrating against `circleMeasure 0 0` is the unit circle average. -/
theorem integral_circleMeasure_zero_eq_circleAverage (f : ℂ → ℝ) (hf : Measurable f) :
    ∫ z, f z ∂circleMeasure 0 0 = Real.circleAverage f 0 1 := by
  simp only [circleMeasure, integral_smul_measure, neg_zero, Real.exp_zero]
  rw [integral_map (measurable_circleMap 0 1).aemeasurable hf.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by positivity), Real.circleAverage_def]

/-- A circle-integrable measurable function is integrable against `circleMeasure 0 0`. -/
theorem integrable_circleMeasure_of_circleIntegrable {f : ℂ → ℝ}
    (hf : Measurable f) (hcircle : CircleIntegrable f 0 1) :
    Integrable f (circleMeasure 0 0) := by
  rw [circleMeasure, neg_zero, Real.exp_zero]
  refine Integrable.smul_measure ?_ (by simp)
  rw [integrable_map_measure hf.aestronglyMeasurable
    (measurable_circleMap 0 1).aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hcircle

/-- The logarithmic kernel has an integrable section against the unit-circle measure, for every
fixed pole, including poles on the circle. -/
theorem integrable_log_norm_sub_circleMeasure (x : ℂ) :
    Integrable (Real.log ‖x - ·‖) (circleMeasure 0 0) := by
  exact integrable_circleMeasure_of_circleIntegrable (by fun_prop) (by
    simpa [norm_sub_rev] using
      (circleIntegrable_log_norm_sub_const (a := x) (c := 0) (r := 1)))

/-- The unit-circle logarithmic potential is `log |x|_+`. -/
theorem integral_log_norm_sub_circleMeasure (x : ℂ) :
    Integrable (Real.log ‖x - ·‖) (circleMeasure 0 0) ∧
      ∫ y, Real.log ‖x - y‖ ∂circleMeasure 0 0 = Real.log (normPlus x) := by
  refine ⟨integrable_log_norm_sub_circleMeasure x, ?_⟩
  calc
    ∫ y, Real.log ‖x - y‖ ∂circleMeasure 0 0 =
        Real.circleAverage (Real.log ‖x - ·‖) 0 1 :=
      integral_circleMeasure_zero_eq_circleAverage _ (by fun_prop)
    _ = Real.circleAverage (Real.log ‖· - x‖) 0 1 := by
      apply congrArg (Real.circleAverage · 0 1)
      funext y
      rw [norm_sub_rev]
    _ = Real.posLog ‖x‖ := circleAverage_log_norm_sub_const_eq_posLog
    _ = Real.log (normPlus x) := by
      exact Real.posLog_eq_log_max_one (norm_nonneg x)

/-- The logarithm of `normPlus` is circle-integrable on the unit circle. -/
theorem circleIntegrable_log_normPlus :
    CircleIntegrable (fun z => Real.log (normPlus z)) 0 1 := by
  refine (circleIntegrable_congr (c := (0 : ℂ)) (R := (1 : ℝ))
    (f₁ := fun z : ℂ => Real.log (normPlus z)) (f₂ := fun _ : ℂ => 0) ?_).2 ?_
  · intro z hz
    have hz_norm : ‖z‖ = 1 := by
      simpa using hz
    simp [normPlus, hz_norm]
  · exact circleIntegrable_const 0 0 1

/-- The pinning potential is integrable on the unit circle. -/
theorem integrable_log_normPlus_circleMeasure :
    Integrable (fun z => Real.log (normPlus z)) (circleMeasure 0 0) := by
  exact integrable_circleMeasure_of_circleIntegrable (Real.measurable_log.comp (by
    exact measurable_const.max continuous_norm.measurable))
    circleIntegrable_log_normPlus

/-- The unit-circle average of the pinned covariance kernel vanishes at every pole. -/
theorem integral_gffKernel_circleMeasure (x : ℂ) :
    ∫ z : ℂ, gffKernel x z ∂circleMeasure 0 0 = 0 := by
  have hlog := integrable_log_norm_sub_circleMeasure x
  have hconst : Integrable (fun _ => Real.log (normPlus x)) (circleMeasure 0 0) :=
    integrable_const _
  have hplus := integrable_log_normPlus_circleMeasure
  have hgroup : (gffKernel x) =
      (fun z => -Real.log ‖x - z‖ +
        (Real.log (normPlus x) + Real.log (normPlus z))) := by
    funext z
    simp only [gffKernel]
    ring
  calc
    ∫ z : ℂ, gffKernel x z ∂circleMeasure 0 0 =
        ∫ z : ℂ, -Real.log ‖x - z‖ +
          (Real.log (normPlus x) + Real.log (normPlus z)) ∂circleMeasure 0 0 := by
      apply integral_congr_ae
      filter_upwards with z
      exact congrFun hgroup z
    _ = _ := by
      calc
        _ = (∫ z : ℂ, -Real.log ‖x - z‖ ∂circleMeasure 0 0) +
              ∫ z : ℂ, Real.log (normPlus x) + Real.log (normPlus z)
                ∂circleMeasure 0 0 := integral_add hlog.neg (hconst.add hplus)
        _ = _ := by rw [integral_add hconst hplus]
    _ = 0 := by
      rw [integral_neg, (integral_log_norm_sub_circleMeasure x).2]
      conv_lhs => arg 2; arg 1; equals Real.log (normPlus x) =>
        rw [integral_const]
        simp [Measure.real, circleMeasure_zero_isProbability.measure_univ]
      conv_lhs => rhs; rhs; equals 0 =>
        rw [integral_circleMeasure_zero_eq_circleAverage _ (by
          exact Real.measurable_log.comp
            (measurable_const.max continuous_norm.measurable))]
        refine Eq.trans ?_ (Real.circleAverage_const 0 0 1)
        apply Real.circleAverage_congr_sphere
        intro z hz
        have hz_norm : ‖z‖ = 1 := by
          simpa using hz
        simp [normPlus, hz_norm]
      ring

/-- The pinned covariance pairs to zero with the equator measure. -/
theorem circleCross_zero (f : TestFn) : circleCross 0 0 f = 0 := by
  simp [circleCross, integral_gffKernel_circleMeasure]

/-- The equator measure has zero self-energy for the pinned kernel. -/
theorem circleSelfEnergy_zero : circleSelfEnergy 0 0 = 0 := by
  simp [circleSelfEnergy, integral_gffKernel_circleMeasure]

/-- At the pinning circle, the energy gap reduces to the test-function covariance. -/
theorem circleEnergyGap_zero (f : TestFn) : circleEnergyGap 0 0 f = gffCov f f := by
  simp [circleEnergyGap, circleCross_zero, circleSelfEnergy_zero]

end DOZZ

end

namespace DOZZ

open Filter MeasureTheory ProbabilityTheory
open scoped Distributions ENNReal Topology

/-!
# DOZZ.GFF.ComplexBridge

Identify the complex plane with the GaussianFields model `Vec 2`, preserving Lebesgue measure
and the Euclidean norm. Record the two-dimensional ABK covariance normalization.
-/

/-- The continuous linear coordinate equivalence from the complex plane to `Vec 2`. -/
def complexLinearEquivVecTwo : ℂ ≃L[ℝ] GaussianFields.Vec 2 :=
  Complex.basisOneI.equivFun.toContinuousLinearEquiv

/-- The coordinate equivalence from the complex plane to `GaussianFields.Vec 2`. -/
def complexToVecTwo : ℂ ≃ᵐ GaussianFields.Vec 2 := Complex.measurableEquivPi

/-- The complex-to-`Vec 2` equivalence preserves Lebesgue measure. -/
theorem volume_preserving_complexToVecTwo :
    MeasurePreserving complexToVecTwo volume
      volume := Complex.volume_preserving_equiv_pi

/-- The GaussianFields Euclidean norm transported to `Vec 2` is the complex norm. -/
theorem euclideanNorm_complexToVecTwo (z : ℂ) :
    GaussianFields.euclideanNorm (complexToVecTwo z) = ‖z‖ := by
  rw [complexToVecTwo, GaussianFields.euclideanNorm,
    GaussianFields.euclideanNormSq_eq_sum, Complex.measurableEquivPi_apply,
    Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp
  ring

/-- The continuous linear coordinate bridge and the measurable coordinate bridge have the same
underlying map. -/
theorem complexLinearEquivVecTwo_apply (z : ℂ) :
    complexLinearEquivVecTwo z = complexToVecTwo z := by
  rfl

/-- The measurable coordinate bridge preserves subtraction, since it is the same coordinate map
as the continuous real-linear equivalence. -/
theorem complexToVecTwo_sub (z w : ℂ) :
    complexToVecTwo (z - w) = complexToVecTwo z - complexToVecTwo w := by
  exact map_sub complexLinearEquivVecTwo z w

/-- In dimension two the ABK covariance prefactor is `1/(2π)`. -/
theorem abkLGFCovarianceConstant_two_eq_one_div_two_pi :
    GaussianFields.abkLGFCovarianceConstant 2 = 1 / (2 * Real.pi) := by
  simpa using GaussianFields.abkLGFCovarianceConstant_two

/-!
# DOZZ.GFF.CovarianceAlgebra

The deterministic test-function transport and covariance identities for the pinned logarithmic
kernel.
-/

/-- A DOZZ test function viewed as a compactly supported function on `Vec 2`. -/
def testFnVec (f : TestFn) : GaussianFields.Vec 2 → ℝ :=
  fun x => f (complexLinearEquivVecTwo.symm x)

theorem continuous_testFnVec (f : TestFn) : Continuous (testFnVec f) := f.continuous.comp complexLinearEquivVecTwo.symm.continuous

theorem hasCompactSupport_testFnVec (f : TestFn) : HasCompactSupport (testFnVec f) := f.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph

theorem integrable_testFnVec (f : TestFn) :
    Integrable (testFnVec f) volume :=
  (continuous_testFnVec f).integrable_of_hasCompactSupport (hasCompactSupport_testFnVec f)

/-- The total mass of the Lebesgue density defined by a DOZZ test function. -/
def testMass (f : TestFn) : ℝ := ∫ z : ℂ, f z

/-- The coordinate transport preserves the integral of every DOZZ test function. -/
theorem integral_testFnVec (f : TestFn) :
    ∫ x : GaussianFields.Vec 2, testFnVec f x = testMass f := by
  refine Eq.trans (volume_preserving_complexToVecTwo.integral_comp' (g := testFnVec f)).symm ?_
  simp [testMass, testFnVec, complexLinearEquivVecTwo, complexToVecTwo]

/-- The standard cutoff has strictly positive Lebesgue mass. -/
theorem abkStandardCutoff_mass_pos :
    0 < ∫ x : GaussianFields.Vec 2, GaussianFields.abkStandardCutoff 2 x := by
  let ζ := GaussianFields.abkStandardCutoff 2
  have hζ0 := ζ.eq_one_of_norm_le_half 0 (by
    simp [GaussianFields.euclideanNorm, GaussianFields.euclideanNormSq,
      GaussianFields.euclideanDot])
  exact integral_pos_of_integrable_nonneg_nonzero ζ.continuous
    (ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport)
    ζ.nonneg (by positivity)

/-- A continuous compactly supported probability density obtained by normalizing the standard
ABK cutoff. -/
def abkUnitMassBump : GaussianFields.Vec 2 → ℝ := fun x =>
  (∫ y : GaussianFields.Vec 2, GaussianFields.abkStandardCutoff 2 y)⁻¹ *
    GaussianFields.abkStandardCutoff 2 x

theorem continuous_abkUnitMassBump : Continuous abkUnitMassBump := continuous_const.mul (GaussianFields.abkStandardCutoff 2).continuous

theorem hasCompactSupport_abkUnitMassBump : HasCompactSupport abkUnitMassBump := by
  have hfun : abkUnitMassBump =
      (fun _ : GaussianFields.Vec 2 =>
        (∫ y : GaussianFields.Vec 2, GaussianFields.abkStandardCutoff 2 y)⁻¹) •
          GaussianFields.abkStandardCutoff 2 := by
    funext x
    simp [abkUnitMassBump, smul_eq_mul]
  exact hfun ▸ (GaussianFields.abkStandardCutoff 2).hasCompactSupport.smul_left
   

theorem integral_abkUnitMassBump :
    ∫ x : GaussianFields.Vec 2, abkUnitMassBump x = 1 := by
  erw [integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt abkStandardCutoff_mass_pos)

/-- Translate the fixed probability bump to a chosen point. -/
def abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    GaussianFields.Vec 2 → ℝ := fun x => abkUnitMassBump (x - a)

theorem continuous_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    Continuous (abkUnitMassBumpAt a) := continuous_abkUnitMassBump.comp (continuous_id.sub continuous_const)

theorem hasCompactSupport_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    HasCompactSupport (abkUnitMassBumpAt a) := by
  exact hasCompactSupport_abkUnitMassBump.comp_homeomorph (Homeomorph.subRight a)

theorem integrable_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    Integrable (abkUnitMassBumpAt a) volume :=
  (continuous_abkUnitMassBumpAt a).integrable_of_hasCompactSupport
    (hasCompactSupport_abkUnitMassBumpAt a)

theorem memLp_two_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    MemLp (abkUnitMassBumpAt a) 2 volume :=
  (continuous_abkUnitMassBumpAt a).memLp_of_hasCompactSupport
    (hasCompactSupport_abkUnitMassBumpAt a)

theorem integral_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    ∫ x : GaussianFields.Vec 2, abkUnitMassBumpAt a x = 1 := by
  exact Eq.trans (integral_sub_right_eq_self abkUnitMassBump a) integral_abkUnitMassBump

/-- Center a compactly supported DOZZ density by a probability bump whose support is placed at
`a`; this gives an ABK mean-zero test without changing the density near its original support. -/
def centeredTestFnAt (f : TestFn) (a : GaussianFields.Vec 2) :
    GaussianFields.MeanZeroTestFunction 2 := by
  let η := abkUnitMassBumpAt a
  have hηc : HasCompactSupport (fun x : GaussianFields.Vec 2 => testMass f * η x) := by
    have hfun : (fun x : GaussianFields.Vec 2 => testMass f * η x) =
        (fun _ : GaussianFields.Vec 2 => testMass f) • η := by
      funext x
      simp [smul_eq_mul]
    rw [hfun]
    exact hasCompactSupport_abkUnitMassBumpAt a |>.smul_left
      (f := fun _ : GaussianFields.Vec 2 => testMass f)
  refine
    { toFun := fun x => testFnVec f x - testMass f * η x
      continuous := (continuous_testFnVec f).sub
        ((continuous_abkUnitMassBumpAt a).const_mul (testMass f))
      hasCompactSupport := (hasCompactSupport_testFnVec f).sub hηc
      integrable := (integrable_testFnVec f).sub
        ((integrable_abkUnitMassBumpAt a).const_mul (testMass f))
      memLp_two :=
        ((continuous_testFnVec f).memLp_of_hasCompactSupport
          (hasCompactSupport_testFnVec f)).sub
          ((memLp_two_abkUnitMassBumpAt a).const_mul (testMass f))
      integral_eq_zero := ?_ }
  dsimp [η]
  rw [integral_sub (integrable_testFnVec f)
      ((integrable_abkUnitMassBumpAt a).const_mul (testMass f)),
    integral_testFnVec, integral_const_mul, integral_abkUnitMassBumpAt]
  simp [testMass]

theorem centeredTestFnAt_eq_testFnVec_of_bump_zero
    (f : TestFn) (a x : GaussianFields.Vec 2)
    (hη : abkUnitMassBumpAt a x = 0) :
    centeredTestFnAt f a x = testFnVec f x := by
  simp [centeredTestFnAt, hη]

theorem abkUnitMassBump_support_subset_unitBall :
    Function.support abkUnitMassBump ⊆
      {x : GaussianFields.Vec 2 | GaussianFields.euclideanNorm x ≤ 1} := by
  intro x hx
  exact (GaussianFields.abkStandardCutoff 2).support_subset_unitBall (by
    intro hzero
    apply hx
    simp [abkUnitMassBump, hzero])

theorem abkUnitMassBumpAt_eq_zero_of_norm_le
    {R : ℝ} (x a : GaussianFields.Vec 2)
    (hx : GaussianFields.euclideanNorm x ≤ R)
    (ha : R + 1 < GaussianFields.euclideanNorm a) :
    abkUnitMassBumpAt a x = 0 := by
  by_contra hne
  have hshift : GaussianFields.euclideanNorm (x - a) ≤ 1 :=
    abkUnitMassBump_support_subset_unitBall hne
  have hreverse := GaussianFields.abs_euclideanNorm_sub_euclideanNorm_le a x
  have hdist : GaussianFields.euclideanNorm (a - x) =
      GaussianFields.euclideanNorm (x - a) := GaussianFields.euclideanNorm_sub_comm a x
  have ha_le := (abs_le.mp hreverse).2
  have : GaussianFields.euclideanNorm a ≤ R + 1 := by linarith
  linarith

theorem exists_ball_testFnVec (f : TestFn) :
    ∃ R : ℝ, 0 ≤ R ∧
      Function.support (testFnVec f) ⊆
        {x : GaussianFields.Vec 2 | GaussianFields.euclideanNorm x ≤ R} := by
  rcases (hasCompactSupport_testFnVec f).exists_pos_le_norm with ⟨r, hr, hvanish⟩
  refine ⟨2 * r, by positivity, ?_⟩
  intro x hx
  exact le_trans (GaussianFields.euclideanNorm_le_card_mul_norm x) (mul_le_mul_of_nonneg_left (by
    by_contra hnot
    exact hx (hvanish x (le_of_not_ge hnot))) (by norm_num))

/-- The logarithmic ABK pairing integrand is integrable for compact mean-zero tests. The proof
passes to the logarithmic kernel from the uniformly dominated centered Riesz slopes. -/
theorem integrable_abkLogCovarianceKernel_integrand
    (ψ φ : GaussianFields.MeanZeroTestFunction 2) :
    Integrable
      (fun p =>
        ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2)
      ((volume : Measure (GaussianFields.Vec 2)).prod
        (volume : Measure (GaussianFields.Vec 2))) := by
  let μ : Measure (GaussianFields.Vec 2 × GaussianFields.Vec 2) :=
    volume.prod volume
  let α : ℕ → ℝ := fun n => (n + 2)⁻¹
  let slope : ℕ → GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun n p =>
    ψ p.1 * φ p.2 *
      GaussianFields.abkCenteredRieszSlopeKernel (α n) p.1 p.2
  have hαzero : Tendsto α atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hα : Tendsto α atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hαzero, Filter.Eventually.of_forall ?_⟩
    intro n
    exact Set.mem_Ioi.mpr (inv_pos.mpr (by positivity))
  have hαpos (n : ℕ) : 0 < α n := inv_pos.mpr (by positivity)
  have hαle (n : ℕ) : α n ≤ 1 / 2 := by
    dsimp [α]
    refine le_of_le_of_eq (b := 2⁻¹) ?_ ?_
    · exact (inv_le_inv₀ (by positivity) (by norm_num)).2 (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    norm_num
  have hconv : ∀ᵐ p : GaussianFields.Vec 2 × GaussianFields.Vec 2 ∂μ,
      Tendsto (slope · p) atTop
        (𝓝 (ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2)) := by
    filter_upwards [GaussianFields.ae_tendsto_abkCenteredRieszSlopeKernel_integrand
      (by norm_num) ψ φ] with p hp
    exact hp.comp hα
  have hterms : ∀ n : ℕ, Integrable (slope n) μ := by
    intro n
    simpa [slope, α] using
      GaussianFields.integrable_abkCenteredRieszSlopeKernel_integrand_of_pos_le_half
        (by norm_num : 0 < 2) ψ φ (hαpos n) (hαle n)
  rcases GaussianFields.exists_integrable_bound_abkCenteredRieszSlopeKernel_integrand
      (by norm_num) ψ φ with ⟨bound, hbound_int, hbound⟩
  have hbound_seq := hbound.filter_mono hα
  have hlimsup := limsup_le_of_le (a := ∫⁻ p, ‖bound p‖ₑ ∂μ) (h := by
      filter_upwards [hbound_seq] with n hn
      apply lintegral_mono_ae
      filter_upwards [hn] with p hp
      have hnonneg : 0 ≤ bound p := le_trans (norm_nonneg _) hp
      simpa only [Real.enorm_eq_ofReal hnonneg, ofReal_norm] using
        ENNReal.ofReal_le_ofReal hp)
  have hlimnorm : ∀ᵐ p ∂μ,
      liminf (fun n => ‖slope n p‖ₑ) atTop =
        ‖ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2‖ₑ := by
    filter_upwards [hconv] with p hp
    exact hp.enorm.liminf_eq
  have htarget_finite := lt_of_le_of_lt (by
          calc
            _ = ∫⁻ p, liminf (fun n : ℕ => ‖slope n p‖ₑ) atTop ∂μ := by
              apply lintegral_congr_ae
              filter_upwards [hlimnorm] with p hp
              exact hp.symm
            _ ≤ _ := lintegral_liminf_le' (fun n => (hterms n).aemeasurable.enorm)) (by
          have hlim :
              liminf (fun n : ℕ => ∫⁻ p, ‖slope n p‖ₑ ∂μ) atTop ≤
                limsup (fun n : ℕ => ∫⁻ p, ‖slope n p‖ₑ ∂μ) atTop := liminf_le_limsup
          exact lt_of_le_of_lt (hlim.trans hlimsup)
            ((hasFiniteIntegral_iff_enorm).1 hbound_int.hasFiniteIntegral))
  exact ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hterms n).aestronglyMeasurable) hconv, (hasFiniteIntegral_iff_enorm).2 htarget_finite⟩

/-- The ABK logarithmic kernel is integrable against any two compactly supported DOZZ test
densities. Each density is centered by a unit-mass bump translated outside its support, so the
mean-zero integrability theorem applies without altering the product on the support of the
original pair. -/
theorem integrable_testFnVec_logKernel_pair (f g : TestFn) :
    Integrable
      (fun p =>
        testFnVec f p.1 * testFnVec g p.2 *
          GaussianFields.abkLogCovarianceKernel p.1 p.2)
      (volume.prod
        volume) := by
  rcases exists_ball_testFnVec f with ⟨Rf, hRf, hfball⟩
  rcases exists_ball_testFnVec g with ⟨Rg, hRg, hgball⟩
  let R := max Rf Rg
  have hR : 0 ≤ R := le_max_of_le_left hRf
  have hRfR : Rf ≤ R := le_max_left _ _
  have hRgR : Rg ≤ R := le_max_right _ _
  let a : GaussianFields.Vec 2 := GaussianFields.abkRadialPoint 2 (R + 2)
  have ha_norm : GaussianFields.euclideanNorm a = R + 2 := by
    rw [GaussianFields.euclideanNorm_abkRadialPoint (by norm_num : 0 < 2)]
    exact abs_of_nonneg (by linarith)
  have ha : R + 1 < GaussianFields.euclideanNorm a := by
    linarith
  let ψ := centeredTestFnAt f a
  let φ := centeredTestFnAt g a
  have hψ := integrable_abkLogCovarianceKernel_integrand ψ φ
  let S : Set (GaussianFields.Vec 2 × GaussianFields.Vec 2) :=
    {p | testFnVec f p.1 ≠ 0 ∧ testFnVec g p.2 ≠ 0}
  have hS : MeasurableSet S := by
    exact ((MeasurableSet.singleton 0).compl.preimage
      (continuous_testFnVec f).measurable).prod ((MeasurableSet.singleton 0).compl.preimage
      (continuous_testFnVec g).measurable)
  have hψeq {x : GaussianFields.Vec 2} (hx : testFnVec f x ≠ 0) :
      ψ x = testFnVec f x := by
    have hxR : GaussianFields.euclideanNorm x ≤ R := (hfball hx).trans hRfR
    exact centeredTestFnAt_eq_testFnVec_of_bump_zero f a x
      (abkUnitMassBumpAt_eq_zero_of_norm_le x a hxR ha)
  have hφeq {y : GaussianFields.Vec 2} (hy : testFnVec g y ≠ 0) :
      φ y = testFnVec g y := by
    have hymem := hy
    exact centeredTestFnAt_eq_testFnVec_of_bump_zero g a y
      (abkUnitMassBumpAt_eq_zero_of_norm_le y a ((hgball hymem).trans hRgR) ha)
  conv_lhs => equals S.indicator (fun p =>
    ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) =>
    funext p
    by_cases hfx : testFnVec f p.1 ≠ 0
    · by_cases hgx : testFnVec g p.2 ≠ 0
      · simp [S, hfx, hgx, hψeq, hφeq]
      · have hg0 : testFnVec g p.2 = 0 := by simpa using hgx
        simp [S, hfx, hg0]
    · have hf0 : testFnVec f p.1 = 0 := by simpa using hfx
      simp [S, hf0]
  fun_prop

/-- The smooth coordinate bridge agrees pointwise with the measurable coordinate equivalence. -/
theorem testFnVec_complexToVecTwo (f : TestFn) (z : ℂ) :
    testFnVec f (complexToVecTwo z) = f z := by
  unfold DOZZ.testFnVec
  rw [← complexLinearEquivVecTwo_apply]
  simp

/-- Product coordinate equivalence from `ℂ × ℂ` to `Vec 2 × Vec 2`. -/
def complexPairToVecTwo :
    ℂ × ℂ ≃ᵐ GaussianFields.Vec 2 × GaussianFields.Vec 2 :=
  complexToVecTwo.prodCongr complexToVecTwo

/-- The product coordinate equivalence preserves product Lebesgue measure. -/
theorem volume_preserving_complexPairToVecTwo :
    MeasurePreserving complexPairToVecTwo
      (volume.prod volume)
      (volume.prod
        volume) := by
  exact MeasurePreserving.prod volume_preserving_complexToVecTwo
    volume_preserving_complexToVecTwo

/-- The pinned kernel expressed in `Vec 2` coordinates. -/
def gffKernelVec (x y : GaussianFields.Vec 2) : ℝ :=
  gffKernel (complexToVecTwo.symm x) (complexToVecTwo.symm y)

/-- The transported pinned kernel is the ABK logarithmic kernel plus the two pinning potentials. -/
theorem gffKernelVec_eq (x y : GaussianFields.Vec 2) :
    gffKernelVec x y =
      GaussianFields.abkLogCovarianceKernel x y +
        Real.log (max 1 (GaussianFields.euclideanNorm x)) +
        Real.log (max 1 (GaussianFields.euclideanNorm y)) := by
  have hnormxy :
      GaussianFields.euclideanNorm (x - y) =
        ‖complexToVecTwo.symm x - complexToVecTwo.symm y‖ := by
    rw [← euclideanNorm_complexToVecTwo]
    rw [complexToVecTwo_sub]
    simp
  have hnormx : GaussianFields.euclideanNorm x = ‖complexToVecTwo.symm x‖ := by
    simp [← euclideanNorm_complexToVecTwo _]
  have hnormy : GaussianFields.euclideanNorm y = ‖complexToVecTwo.symm y‖ := by
    simp [← euclideanNorm_complexToVecTwo _]
  simp [gffKernelVec, gffKernel, GaussianFields.abkLogCovarianceKernel, normPlus,
    hnormxy, hnormx, hnormy]

/-- The logarithmic pinning potential in `Vec 2` coordinates. -/
def logNormPlusVec (x : GaussianFields.Vec 2) : ℝ :=
  Real.log (max 1 (GaussianFields.euclideanNorm x))

/-- The `Vec 2` potential is continuous because its logarithm has argument at least one. -/
theorem continuous_logNormPlusVec : Continuous logNormPlusVec := by
  apply (continuous_const.max GaussianFields.continuous_euclideanNorm).log
  intro x
  positivity

/-- Integrability of a test density times the pinning potential. -/
theorem integrable_testFnVec_mul_logNormPlus (f : TestFn) :
    Integrable (fun x => testFnVec f x * logNormPlusVec x)
      volume := by
  apply (continuous_testFnVec f).mul continuous_logNormPlusVec |>.integrable_of_hasCompactSupport
  exact (hasCompactSupport_testFnVec f).mul_right

/-- The finite planar logarithmic pairing of two DOZZ test densities. -/
def testFnLogPairing (f g : TestFn) : ℝ :=
  ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
    testFnVec f p.1 * testFnVec g p.2 *
      GaussianFields.abkLogCovarianceKernel p.1 p.2
    ∂((volume : Measure (GaussianFields.Vec 2)).prod
      (volume : Measure (GaussianFields.Vec 2)))

/-- The first logarithmic pinning moment of a test density. -/
def testFnPotential (f : TestFn) : ℝ :=
  ∫ x : GaussianFields.Vec 2, testFnVec f x * logNormPlusVec x

/-- Integrability of the full pinned covariance kernel against compact test densities. -/
theorem integrable_gffKernelVec_pair (f g : TestFn) :
    Integrable
      (fun p =>
        testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2)
      (volume.prod
        volume) := by
  let μ :=
    (volume : Measure (GaussianFields.Vec 2)).prod
      (volume : Measure (GaussianFields.Vec 2))
  have hpotx := (integrable_testFnVec_mul_logNormPlus f).mul_prod
    (integrable_testFnVec g)
  have hpoty := (integrable_testFnVec f).mul_prod
    (integrable_testFnVec_mul_logNormPlus g)
  have hsum : Integrable
      (fun p =>
        testFnVec f p.1 * testFnVec g p.2 *
            GaussianFields.abkLogCovarianceKernel p.1 p.2 +
          (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2 +
          testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2)) μ := by
    exact ((integrable_testFnVec_logKernel_pair f g).add hpotx).add hpoty
  apply hsum.congr
  filter_upwards with p
  simp [gffKernelVec_eq, logNormPlusVec]
  ring

/-- The `Vec 2` integral of the pinned kernel expands into its logarithmic ABK term and the two
positive potential terms, with all three product integrands integrable. -/
theorem integral_gffKernelVec_pair (f g : TestFn) :
    (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
      testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2
        ∂volume.prod
          volume) =
      testFnLogPairing f g + testFnPotential f * testMass g +
        testMass f * testFnPotential g := by
  let μ :=
    (volume : Measure (GaussianFields.Vec 2)).prod
      (volume : Measure (GaussianFields.Vec 2))
  have hlog := integrable_testFnVec_logKernel_pair f g
  have hpotx := (integrable_testFnVec_mul_logNormPlus f).mul_prod
    (integrable_testFnVec g)
  have hpoty := (integrable_testFnVec f).mul_prod
    (integrable_testFnVec_mul_logNormPlus g)
  have hpotx' := hpotx
  have hpoty' := hpoty
  have hsplit_integrals :
      (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
          testFnVec f p.1 * testFnVec g p.2 *
            GaussianFields.abkLogCovarianceKernel p.1 p.2 ∂μ) +
          (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
            (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2 ∂μ) +
          ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
            testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) ∂μ =
        ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
          testFnVec f p.1 * testFnVec g p.2 *
              GaussianFields.abkLogCovarianceKernel p.1 p.2 +
            (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2 +
            testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) ∂μ := by
    trans ((∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
          testFnVec f p.1 * testFnVec g p.2 *
            GaussianFields.abkLogCovarianceKernel p.1 p.2 ∂μ) +
        ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
          (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2 ∂μ) +
      ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
        testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) ∂μ
    · ring
    refine Eq.trans ?_ (integral_add (hlog.add hpotx') hpoty').symm
    congr 1
    exact (integral_add hlog hpotx').symm
  have hpoty_int :
      (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
        testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) ∂μ) =
          testMass f * testFnPotential g := by
    rw [integral_prod_mul (testFnVec f)
      (fun y : GaussianFields.Vec 2 => testFnVec g y * logNormPlusVec y)]
    rw [integral_testFnVec, testFnPotential]
  calc
    _ = ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
          testFnVec f p.1 * testFnVec g p.2 *
              GaussianFields.abkLogCovarianceKernel p.1 p.2 +
            (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2 +
            testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) ∂μ := (by
              apply integral_congr_ae
              filter_upwards with p
              simp [gffKernelVec_eq, logNormPlusVec]
              ring)
    _ = (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
          testFnVec f p.1 * testFnVec g p.2 *
            GaussianFields.abkLogCovarianceKernel p.1 p.2 ∂μ) +
          (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
            (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2 ∂μ) +
          ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
            testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) ∂μ := hsplit_integrals.symm
  rw [testFnLogPairing, integral_prod_mul (fun x : GaussianFields.Vec 2 =>
    testFnVec f x * logNormPlusVec x) (testFnVec g),
    testFnPotential, integral_testFnVec, hpoty_int]

/-- The DOZZ covariance is the explicit log-energy expansion of the equator projection
`f dx - m(f) ν`. The two positive potential terms come from the cross energies, and the circle
self-energy term vanishes by the unit-circle identities proved in `Potential`. -/
theorem gffCov_eq_equatorLogEnergy (f g : TestFn) :
    gffCov f g = testFnLogPairing f g + testFnPotential f * testMass g +
      testMass f * testFnPotential g := by
  let μc := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let μv :=
    (volume : Measure (GaussianFields.Vec 2)).prod
      (volume : Measure (GaussianFields.Vec 2))
  let Fv : GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun p =>
    testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2
  let Fc : ℂ × ℂ → ℝ := fun p => f p.1 * gffKernel p.1 p.2 * g p.2
  have hcomp : Fc = Fv ∘ complexPairToVecTwo := by
    funext p
    change f p.1 * gffKernel p.1 p.2 * g p.2 =
      Fv (complexToVecTwo _, complexToVecTwo _)
    simp [Fv, gffKernelVec, testFnVec_complexToVecTwo]
  have hFc : Integrable Fc μc := by
    exact (volume_preserving_complexPairToVecTwo.integrable_comp_of_integrable (integrable_gffKernelVec_pair f g)).congr (by
      filter_upwards with p
      exact (congrFun hcomp p).symm)
  refine Eq.trans ((integral_prod _ hFc).symm) ?_
  refine Eq.trans ?_ (integral_gffKernelVec_pair f g)
  refine Eq.trans ?_ (volume_preserving_complexPairToVecTwo.integral_comp'
    (f := complexPairToVecTwo) (g := Fv))
  apply integral_congr_ae
  filter_upwards with p
  exact congrFun hcomp p

/-- The ABK logarithmic covariance pairing is nonnegative on its diagonal, as it is the
covariance of the canonical L² Gaussian field. -/
theorem abkLogCovariancePairing_self_nonneg
    (ψ : GaussianFields.MeanZeroTestFunction 2) :
    0 ≤ GaussianFields.abkLogCovariancePairing ψ ψ := by
  let P := GaussianFields.scaleSpaceWhiteNoiseMeasure 2
  let X := GaussianFields.abkLogCorrelatedFieldL2Canonical
    (by norm_num) (GaussianFields.abkStandardCutoff 2) ψ
  have hcov := covariance_self (Lp.aestronglyMeasurable X).aemeasurable ▸ variance_nonneg X P
  unfold X at hcov
  rw [GaussianFields.covariance_abkLogCorrelatedFieldL2Canonical_eq_logCovariancePairing
    (by norm_num : 0 < 2) (GaussianFields.abkStandardCutoff 2) ψ ψ] at hcov
  exact (mul_nonneg_iff_of_pos_left (by
    rw [abkLGFCovarianceConstant_two_eq_one_div_two_pi]
    positivity)).mp hcov

end DOZZ

namespace DOZZ

open MeasureTheory MeasureTheory.Measure Real Set
open scoped Interval

/-!
# DOZZ.GFF.RadialEnergy

Polar integration tools for the radial approximations of the equator measure.
-/

/-- A triangular radial profile concentrated in a shrinking annulus about the unit circle. -/
def annularProfile (n : ℕ) (r : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 2) * |r - 1|)

theorem continuous_annularProfile (n : ℕ) : Continuous (annularProfile n) := by
  unfold annularProfile
  fun_prop

theorem annularProfile_nonneg (n : ℕ) (r : ℝ) : 0 ≤ annularProfile n r :=
  le_max_left _ _

/-- The unnormalized radial annular density on the plane. -/
def annularProfileOnPlane (n : ℕ) (z : ℂ) : ℝ :=
  annularProfile n ‖z‖

theorem continuous_annularProfileOnPlane (n : ℕ) :
    Continuous (annularProfileOnPlane n) :=
  (continuous_annularProfile n).comp continuous_norm

theorem support_annularProfileOnPlane_subset (n : ℕ) :
    Function.support (annularProfileOnPlane n) ⊆ Metric.closedBall 0 2 := by
  intro z hz
  have hprofile : 0 < 1 - (n + 2) * |‖z‖ - 1| := by
    by_contra h
    have hzero : annularProfile n ‖z‖ = 0 := by
      simp [annularProfile, max_eq_left (le_of_not_gt h)]
    exact (ne_of_gt (by
      exact lt_of_le_of_ne (annularProfile_nonneg n _) (Ne.symm hz))) hzero
  have hfactor : 0 < (n : ℝ) + 2 := by positivity
  have hdist : |‖z‖ - 1| < 1 / (n + 2) := by
    rw [lt_div_iff₀ hfactor]
    nlinarith
  have hn : 2 ≤ (n : ℝ) + 2 := by
    linarith
  have hfrac : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    gcongr
  have hnorm : ‖z‖ ≤ 2 := by
    have habs := abs_le.mp (le_of_lt hdist)
    linarith
  simpa using hnorm

theorem hasCompactSupport_annularProfileOnPlane (n : ℕ) :
    HasCompactSupport (annularProfileOnPlane n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
    (support_annularProfileOnPlane_subset n)

/-- The total mass of the unnormalized annular profile. -/
def annularProfileMass (n : ℕ) : ℝ :=
  ∫ z : ℂ, annularProfileOnPlane n z

theorem integrable_annularProfileOnPlane (n : ℕ) :
    Integrable (annularProfileOnPlane n) volume :=
  (continuous_annularProfileOnPlane n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProfileOnPlane n)

theorem annularProfileMass_pos (n : ℕ) : 0 < annularProfileMass n := by
  have hvalue : annularProfileOnPlane n 1 = 1 := by
    simp [annularProfileOnPlane, annularProfile]
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_annularProfileOnPlane n)
    (integrable_annularProfileOnPlane n)
    (annularProfile_nonneg n ‖·‖)
    (by positivity)

/-- A continuous compactly supported probability density in a shrinking annulus about the
unit circle. -/
def annularProbabilityDensity (n : ℕ) (z : ℂ) : ℝ :=
  (annularProfileMass n)⁻¹ * annularProfileOnPlane n z

theorem continuous_annularProbabilityDensity (n : ℕ) :
    Continuous (annularProbabilityDensity n) := continuous_const.mul (continuous_annularProfileOnPlane n)

theorem hasCompactSupport_annularProbabilityDensity (n : ℕ) :
    HasCompactSupport (annularProbabilityDensity n) := by
  have hfun : annularProbabilityDensity n =
      (fun _ : ℂ => (annularProfileMass n)⁻¹) • annularProfileOnPlane n := by
    funext z
    simp [annularProbabilityDensity, smul_eq_mul]
  exact hfun ▸ (hasCompactSupport_annularProfileOnPlane n).smul_left
   

theorem integrable_annularProbabilityDensity (n : ℕ) :
    Integrable (annularProbabilityDensity n) volume :=
  (continuous_annularProbabilityDensity n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProbabilityDensity n)

theorem integral_annularProbabilityDensity (n : ℕ) :
    ∫ z : ℂ, annularProbabilityDensity n z = 1 := by
  erw [integral_const_mul, annularProfileMass]
  exact inv_mul_cancel₀ (ne_of_gt (annularProfileMass_pos n))

/-- The normalized radial profile as a function of radius. -/
def annularProbabilityRadial (n : ℕ) (r : ℝ) : ℝ :=
  (annularProfileMass n)⁻¹ * annularProfile n r

theorem annularProbabilityDensity_eq_radial (n : ℕ) (z : ℂ) :
    annularProbabilityDensity n z = annularProbabilityRadial n ‖z‖ := rfl

/-- Every point in the support of the annular density has radius close to one. -/
theorem annularProbabilityDensity_radius_bound (n : ℕ) (z : ℂ)
    (hz : annularProbabilityDensity n z ≠ 0) :
    |‖z‖ - 1| < 1 / ((n : ℝ) + 2) := by
  have hpos :=
    lt_of_le_of_ne (annularProfile_nonneg n ‖z‖) (Ne.symm (by
      intro hzero
      apply hz
      simp [annularProbabilityDensity, annularProfileOnPlane, hzero]))
  have hinner : 0 < 1 - (n + 2) * |‖z‖ - 1| := by
    by_contra h
    apply (ne_of_gt hpos)
    simp [annularProfile, max_eq_left (le_of_not_gt h)]
  have hfactor : 0 < (n : ℝ) + 2 := by positivity
  rw [lt_div_iff₀ hfactor]
  nlinarith

/-- The annular probability density transported to GaussianFields' `Vec 2`. -/
def annularProbabilityDensityVec (n : ℕ)
    (x : GaussianFields.Vec 2) : ℝ :=
  annularProbabilityDensity n (complexLinearEquivVecTwo.symm x)

theorem continuous_annularProbabilityDensityVec (n : ℕ) :
    Continuous (annularProbabilityDensityVec n) :=
  (continuous_annularProbabilityDensity n).comp complexLinearEquivVecTwo.symm.continuous

theorem hasCompactSupport_annularProbabilityDensityVec (n : ℕ) :
    HasCompactSupport (annularProbabilityDensityVec n) :=
  (hasCompactSupport_annularProbabilityDensity n).comp_homeomorph
    complexLinearEquivVecTwo.symm.toHomeomorph

theorem integrable_annularProbabilityDensityVec (n : ℕ) :
    Integrable (annularProbabilityDensityVec n)
      volume :=
  (continuous_annularProbabilityDensityVec n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProbabilityDensityVec n)

theorem memLp_two_annularProbabilityDensityVec (n : ℕ) :
    MemLp (annularProbabilityDensityVec n) 2
      volume :=
  (continuous_annularProbabilityDensityVec n).memLp_of_hasCompactSupport
    (hasCompactSupport_annularProbabilityDensityVec n)

theorem integral_annularProbabilityDensityVec (n : ℕ) :
    ∫ x : GaussianFields.Vec 2, annularProbabilityDensityVec n x = 1 := by
  refine Eq.trans (volume_preserving_complexToVecTwo.integral_comp'
    (g := annularProbabilityDensityVec n)).symm ?_
  refine Eq.trans ?_ (integral_annularProbabilityDensity n)
  congr 1
  funext z
  simp [annularProbabilityDensityVec, ← complexLinearEquivVecTwo_apply]

/-- Center a DOZZ test density by the smooth annular probability density, producing an ABK
mean-zero test function. -/
def annularCenteredTestFn (f : TestFn) (n : ℕ) :
    GaussianFields.MeanZeroTestFunction 2 := by
  let ρ := annularProbabilityDensityVec n
  have hρc : HasCompactSupport (fun x : GaussianFields.Vec 2 => testMass f * ρ x) := by
    have hfun : (fun x : GaussianFields.Vec 2 => testMass f * ρ x) =
        (fun _ : GaussianFields.Vec 2 => testMass f) • ρ := by
      funext x
      simp [smul_eq_mul]
    rw [hfun]
    exact hasCompactSupport_annularProbabilityDensityVec n |>.smul_left
      (f := fun _ : GaussianFields.Vec 2 => testMass f)
  refine
    { toFun := fun x => testFnVec f x - testMass f * ρ x
      continuous := (continuous_testFnVec f).sub
        ((continuous_annularProbabilityDensityVec n).const_mul (testMass f))
      hasCompactSupport := (hasCompactSupport_testFnVec f).sub hρc
      integrable := (integrable_testFnVec f).sub
        ((integrable_annularProbabilityDensityVec n).const_mul (testMass f))
      memLp_two :=
        ((continuous_testFnVec f).memLp_of_hasCompactSupport (hasCompactSupport_testFnVec f)).sub
          ((memLp_two_annularProbabilityDensityVec n).const_mul (testMass f))
      integral_eq_zero := ?_ }
  dsimp [ρ]
  rw [integral_sub (integrable_testFnVec f)
      ((integrable_annularProbabilityDensityVec n).const_mul (testMass f)),
    integral_testFnVec, integral_const_mul, integral_annularProbabilityDensityVec]
  simp [testMass]

theorem testFnVec_eq_annularCenteredTestFn_add (f : TestFn) (n : ℕ)
    (x : GaussianFields.Vec 2) :
    testFnVec f x = annularCenteredTestFn f n x +
      testMass f * annularProbabilityDensityVec n x := by
  simp [annularCenteredTestFn]

/-- A compactly supported function on `Vec 2` is supported in some Euclidean ball. -/
theorem exists_ball_of_hasCompactSupport {u : GaussianFields.Vec 2 → ℝ}
    (hu : HasCompactSupport u) :
    ∃ R : ℝ, 0 ≤ R ∧
      Function.support u ⊆ {x : GaussianFields.Vec 2 | GaussianFields.euclideanNorm x ≤ R} := by
  rcases hu.exists_pos_le_norm with ⟨r, hr, hvanish⟩
  refine ⟨2 * r, by positivity, ?_⟩
  intro x hx
  exact le_trans (GaussianFields.euclideanNorm_le_card_mul_norm x) (mul_le_mul_of_nonneg_left (by
    by_contra hnot
    exact hx (hvanish x (le_of_not_ge hnot))) (by norm_num))

/-- Mean-zero centering of a continuous compactly supported function by a translated unit-mass
bump. -/
def centeredCompactFunctionAt (u : GaussianFields.Vec 2 → ℝ)
    (hu : Continuous u) (huc : HasCompactSupport u) (a : GaussianFields.Vec 2) :
    GaussianFields.MeanZeroTestFunction 2 := by
  let m : ℝ := ∫ x : GaussianFields.Vec 2, u x
  let η := abkUnitMassBumpAt a
  have huI : Integrable u (volume : Measure (GaussianFields.Vec 2)) :=
    hu.integrable_of_hasCompactSupport huc
  have hηc : HasCompactSupport (fun x : GaussianFields.Vec 2 => m * η x) := by
    have hfun : (fun x : GaussianFields.Vec 2 => m * η x) =
        (fun _ : GaussianFields.Vec 2 => m) • η := by
      funext x
      simp [smul_eq_mul]
    rw [hfun]
    exact (hasCompactSupport_abkUnitMassBumpAt a).smul_left
      (f := fun _ : GaussianFields.Vec 2 => m)
  refine
    { toFun := fun x => u x - m * η x
      continuous := hu.sub ((continuous_abkUnitMassBumpAt a).const_mul m)
      hasCompactSupport := huc.sub hηc
      integrable := huI.sub ((integrable_abkUnitMassBumpAt a).const_mul m)
      memLp_two :=
        (hu.memLp_of_hasCompactSupport huc).sub
          ((memLp_two_abkUnitMassBumpAt a).const_mul m)
      integral_eq_zero := ?_ }
  dsimp [m, η]
  rw [integral_sub huI ((integrable_abkUnitMassBumpAt a).const_mul _), integral_const_mul,
    integral_abkUnitMassBumpAt]
  simp

/-- On a region disjoint from the translated centering bump, centered data agrees with the
original compactly supported function. -/
theorem centeredCompactFunctionAt_eq_of_bump_zero
    (u : GaussianFields.Vec 2 → ℝ) (hu : Continuous u) (huc : HasCompactSupport u)
    (a x : GaussianFields.Vec 2) (hη : abkUnitMassBumpAt a x = 0) :
    centeredCompactFunctionAt u hu huc a x = u x := by
  simp [centeredCompactFunctionAt, hη]

/-- The logarithmic kernel is integrable against any two continuous compactly supported
densities. Centering each one outside its support reduces this to the ABK mean-zero theorem. -/
theorem integrable_compactLogKernelPair (u v : GaussianFields.Vec 2 → ℝ)
    (hu : Continuous u) (hv : Continuous v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    Integrable
      (fun p =>
        u p.1 * v p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2)
      (volume.prod
        volume) := by
  rcases exists_ball_of_hasCompactSupport huc with ⟨Ru, hRu, huball⟩
  rcases exists_ball_of_hasCompactSupport hvc with ⟨Rv, hRv, hvball⟩
  let R := max Ru Rv
  have hR : 0 ≤ R := le_max_of_le_left hRu
  have hRuR : Ru ≤ R := le_max_left _ _
  have hRvR : Rv ≤ R := le_max_right _ _
  let a : GaussianFields.Vec 2 := GaussianFields.abkRadialPoint 2 (R + 2)
  have ha_norm : GaussianFields.euclideanNorm a = R + 2 := by
    rw [GaussianFields.euclideanNorm_abkRadialPoint (by norm_num : 0 < 2)]
    exact abs_of_nonneg (by linarith)
  have ha : R + 1 < GaussianFields.euclideanNorm a := by
    linarith
  let ψ := centeredCompactFunctionAt u hu huc a
  let φ := centeredCompactFunctionAt v hv hvc a
  have hψ := integrable_abkLogCovarianceKernel_integrand ψ φ
  let S : Set (GaussianFields.Vec 2 × GaussianFields.Vec 2) :=
    {p | u p.1 ≠ 0 ∧ v p.2 ≠ 0}
  have hS : MeasurableSet S := by
    exact ((MeasurableSet.singleton 0).compl.preimage hu.measurable).prod ((MeasurableSet.singleton 0).compl.preimage hv.measurable)
  have hψeq {x : GaussianFields.Vec 2} (hx : u x ≠ 0) : ψ x = u x := by
    have hxR : GaussianFields.euclideanNorm x ≤ R := (huball hx).trans hRuR
    exact centeredCompactFunctionAt_eq_of_bump_zero u hu huc a x
      (abkUnitMassBumpAt_eq_zero_of_norm_le x a hxR ha)
  have hφeq {y : GaussianFields.Vec 2} (hy : v y ≠ 0) : φ y = v y := by
    have hymem := hy
    exact centeredCompactFunctionAt_eq_of_bump_zero v hv hvc a y
      (abkUnitMassBumpAt_eq_zero_of_norm_le y a ((hvball hymem).trans hRvR) ha)
  conv_lhs => equals S.indicator (fun p => ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) =>
    funext p
    by_cases hux : u p.1 ≠ 0
    · by_cases hvx : v p.2 ≠ 0
      · simp [S, hux, hvx, hψeq, hφeq]
      · have hv0 : v p.2 = 0 := by simpa using hvx
        simp [S, hux, hv0]
    · have hu0 : u p.1 = 0 := by simpa using hux
      simp [S, hu0]
  fun_prop

/-- Polar integration of a radial function on the complex plane. -/
theorem integral_radial_function (h : ℝ → ℝ) :
    ∫ z : ℂ, h ‖z‖ = 2 * Real.pi * ∫ r in Ioi 0, r * h r := by
  calc
    ∫ z : ℂ, h ‖z‖ =
        ∫ p in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 * h ‖Complex.polarCoord.symm p‖ := by
            exact (Complex.integral_comp_polarCoord_symm
              (h ‖·‖)).symm
    _ = ∫ p in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, p.1 * h p.1 := by
      apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      intro p hp
      simp [abs_of_pos hp.1]
    _ = (∫ r in Ioi 0, r * h r) *
          ∫ θ in Ioo (-Real.pi) Real.pi, 1 := by
            rw [← setIntegral_prod_mul, volume_eq_prod]
            ring
    _ = 2 * Real.pi * ∫ r in Ioi 0, r * h r := by
      simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter, volume_real_Ioo_of_le (a := -Real.pi)
          (by linarith [Real.pi_pos]), sub_neg_eq_add, ← two_mul, smul_eq_mul,
        mul_one, mul_comm]

/-- Polar normalization of the radial density. -/
theorem integral_annularProbabilityRadial (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r * annularProbabilityRadial n r =
      (2 * Real.pi)⁻¹ := by
  have hpolar := integral_radial_function (annularProbabilityRadial n)
  have hmass :
      ∫ z : ℂ, annularProbabilityRadial n ‖z‖ = 1 := integral_annularProbabilityDensity n
  grind

/-- The radial density induced by the planar annular probability density. -/
def annularRadiusLaw (n : ℕ) (r : ℝ) : ℝ :=
  2 * Real.pi * r * annularProbabilityRadial n r

/-- The radial law of the annular probability density has total mass one. -/
theorem integral_annularRadiusLaw (n : ℕ) :
    ∫ r in Ioi 0, annularRadiusLaw n r = 1 := by
  trans (2 * Real.pi) *
    ∫ r in Ioi 0, r * annularProbabilityRadial n r
  · refine Eq.trans ?_ (integral_const_mul _
      _)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [annularRadiusLaw]
    ring
  rw [integral_annularProbabilityRadial]
  field_simp

/-- Any nonzero value of the triangular annular profile lies in its defining radial window. -/
theorem annularProfile_radius_bound (n : ℕ) (r : ℝ)
    (hr : annularProfile n r ≠ 0) :
    |r - 1| < 1 / (n + 2) := by
  have harg := lt_of_le_of_ne (annularProfile_nonneg n r) (Ne.symm hr)
  simp [annularProfile] at harg
  have hfactor : 0 < (n : ℝ) + 2 := by positivity
  rw [lt_div_iff₀ hfactor]
  nlinarith

/-- The radial law is continuous. -/
theorem continuous_annularRadiusLaw (n : ℕ) : Continuous (annularRadiusLaw n) := by
  unfold annularRadiusLaw annularProbabilityRadial annularProfile
  fun_prop

/-- The radial law vanishes outside a fixed compact interval around radius one. -/
theorem support_annularRadiusLaw_subset (n : ℕ) :
    Function.support (annularRadiusLaw n) ⊆ Set.Icc (1 / 2) (3 / 2) := by
  intro r hr
  have hradial : annularProbabilityRadial n r ≠ 0 := by
    intro hzero
    apply hr
    simp [annularRadiusLaw, hzero]
  have hprofile : annularProfile n r ≠ 0 := by
    intro hzero
    apply hradial
    simp [annularProbabilityRadial, hzero]
  have hn : 2 ≤ (n : ℝ) + 2 := by norm_num
  have hδ :=
    one_div_le_one_div_of_le (by norm_num) hn
  have habs := abs_le.mp (le_of_lt (annularProfile_radius_bound n r hprofile))
  constructor <;> linarith

/-- The radial law is compactly supported and integrable on the line. -/
theorem hasCompactSupport_annularRadiusLaw (n : ℕ) :
    HasCompactSupport (annularRadiusLaw n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_annularRadiusLaw_subset n)

theorem integrable_annularRadiusLaw (n : ℕ) :
    Integrable (annularRadiusLaw n) volume :=
  (continuous_annularRadiusLaw n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularRadiusLaw n)

theorem integrable_annularRadiusLawOn (n : ℕ) :
    Integrable (annularRadiusLaw n)
      (volume.restrict (Ioi 0)) :=
  (integrable_annularRadiusLaw n).restrict

/-- The logarithmic potential of uniform arclength on a circle of positive radius. -/
theorem circleAverage_log_distance_eq_log_max (x : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (Real.log ‖· - x‖) 0 r =
      Real.log (max r ‖x‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hr),
    Real.posLog_eq_log_max_one (by positivity : 0 ≤ r⁻¹ * ‖(0 : ℂ) - x‖)]
  simp
  rw [← Real.log_mul (ne_of_gt hr) (by positivity : max 1 (r⁻¹ * ‖x‖) ≠ 0)]
  congr 1
  rw [mul_max_of_nonneg 1 (r⁻¹ * ‖x‖) hr.le]
  grind

/-- The integral of a circle-parametrized function over the polar angle interval is its circle
average multiplied by the angle length. -/
theorem integral_circleAngle_eq_twoPi_mul_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ)) =
      2 * Real.pi * Real.circleAverage f 0 r := by
  let g : ℝ → ℝ := fun θ => f (circleMap 0 r θ)
  have hshift : (∫ θ in 0..2 * Real.pi, g (θ + -Real.pi)) =
      ∫ θ in -Real.pi..Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
        (f := g) (-Real.pi)]
    congr 1 <;> ring
  conv_rhs => rhs; rw [Real.circleAverage_eq_integral_add (-Real.pi), smul_eq_mul, hshift]
  conv_lhs => equals ∫ θ in -Real.pi..Real.pi, g θ =>
    trans ∫ θ in Ioc (-Real.pi) Real.pi, g θ
    · apply setIntegral_congr_set
      exact Ioo_ae_eq_Ioc
    symm
    exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  field_simp

/-- The polar-angle average of the logarithmic distance is the logarithm of the larger radius. -/
theorem integral_polarAngle_log_distance (x : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      Real.log ‖x - Complex.polarCoord.symm (r, θ)‖) =
        2 * Real.pi * Real.log (max r ‖x‖) := by
  have hpolar (θ : ℝ) : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    simp [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  rw [← circleAverage_log_distance_eq_log_max x hr]
  refine Eq.trans ?_ (integral_circleAngle_eq_twoPi_mul_circleAverage
    _ r)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  change Real.log _ =
    Real.log ‖circleMap 0 r θ - x‖
  rw [hpolar, norm_sub_rev]

/-- The integrand after polar change of variables in the second coordinate. -/
def polarSecondIntegrand (F : ℂ × ℂ → ℝ)
    (p : ℂ × (ℝ × ℝ)) : ℝ :=
  p.2.1 * F (p.1, Complex.polarCoord.symm p.2)

/-- A product-integrable function remains integrable after polar change of variables in its
second complex coordinate, including the radial Jacobian. -/
theorem integrable_polarSecondIntegrand (F : ℂ × ℂ → ℝ)
    (hFmeas : Measurable F)
    (hF : Integrable F (volume.prod volume)) :
    Integrable (polarSecondIntegrand F)
      (volume.prod
        (volume.restrict Complex.polarCoord.target)) := by
  have hmeas : Measurable (polarSecondIntegrand F) := by
    unfold DOZZ.polarSecondIntegrand
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hsection (x : ℂ) :
      ∫⁻ p, ‖polarSecondIntegrand F (x, p)‖ₑ
          ∂volume.restrict Complex.polarCoord.target =
    ∫⁻ y : ℂ, ‖F (x, y)‖ₑ := by
    trans ∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 * ‖F (x, Complex.polarCoord.symm p)‖ₑ
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet]
        with p hp
      simp only [polarSecondIntegrand, enorm_mul,
        Real.enorm_eq_ofReal hp.1.le]
    exact Complex.lintegral_comp_polarCoord_symm
      (fun y => ‖F (x, y)‖ₑ)
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).2 ?_⟩
  rw [lintegral_prod _ (hmeas.enorm.aemeasurable)]
  refine lt_of_eq_of_lt ?_ hF.hasFiniteIntegral
  rw [lintegral_prod _ (hFmeas.enorm.aemeasurable)]
  congr 1
  funext x
  exact hsection x

/-- Product integration commutes with the polar change of variables in the second coordinate. -/
theorem integral_polarSecondIntegrand (F : ℂ × ℂ → ℝ)
    (hFmeas : Measurable F)
    (hF : Integrable F (volume.prod volume)) :
    (∫ q : ℂ × (ℝ × ℝ), polarSecondIntegrand F q
      ∂volume.prod
        (volume.restrict Complex.polarCoord.target)) =
      ∫ q : ℂ × ℂ, F q
        ∂volume.prod volume := by
  rw [integral_prod _ (integrable_polarSecondIntegrand F hFmeas hF)]
  refine Eq.trans ?_ (integral_prod _ hF).symm
  congr 1
  funext x
  convert Complex.integral_comp_polarCoord_symm
    _ using 1
  rfl

/-- Integrating a compact density against the logarithmic kernel of an annular radial density
reduces to the one-dimensional logarithmic potential of its radii. -/
theorem integral_logKernel_annular (u : ℂ → ℝ) (hu : Continuous u)
    (huc : HasCompactSupport u) (n : ℕ) :
    Integrable (fun x => u x *
        (∫ r in Ioi 0,
          annularRadiusLaw n r * Real.log (max r ‖x‖)))
        volume ∧
      (∫ q : ℂ × ℂ,
      u q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖)
      ∂volume.prod volume) =
      -∫ x : ℂ, u x *
        (∫ r in Ioi 0, annularRadiusLaw n r * Real.log (max r ‖x‖))
        ∂volume := by
  let uVec : GaussianFields.Vec 2 → ℝ := fun x =>
    u (complexLinearEquivVecTwo.symm x)
  let F : ℂ × ℂ → ℝ := fun q =>
    u q.1 * annularProbabilityDensity n q.2 *
      (-Real.log ‖q.1 - q.2‖)
  let FVec : GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun q =>
    uVec q.1 * annularProbabilityDensityVec n q.2 *
      GaussianFields.abkLogCovarianceKernel q.1 q.2
  have hFVec := integrable_compactLogKernelPair uVec _
    (by fun_prop) (continuous_annularProbabilityDensityVec n) (huc.comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph)
    (hasCompactSupport_annularProbabilityDensityVec n)
  have hnorm (z w : ℂ) :
      GaussianFields.euclideanNorm (complexToVecTwo z - complexToVecTwo w) =
        ‖z - w‖ := by
    rw [← complexToVecTwo_sub]
    exact euclideanNorm_complexToVecTwo _
  have hcomp : F = FVec ∘ complexPairToVecTwo := by
    funext q
    rcases q with ⟨z, w⟩
    have hkernel :
      GaussianFields.abkLogCovarianceKernel (complexToVecTwo z) (complexToVecTwo w) =
          -Real.log ‖z - w‖ := by
      exact congrArg (fun t => -Real.log t) (hnorm z w)
    have hz : complexLinearEquivVecTwo.symm (complexToVecTwo z) = z := by
      simp [← complexLinearEquivVecTwo_apply]
    have hw : complexLinearEquivVecTwo.symm (complexToVecTwo w) = w := by
      simp [← complexLinearEquivVecTwo_apply]
    change u z * annularProbabilityDensity n w * (-Real.log ‖z - w‖) =
      uVec (complexToVecTwo z) * annularProbabilityDensityVec n (complexToVecTwo w) *
        GaussianFields.abkLogCovarianceKernel (complexToVecTwo z) (complexToVecTwo w)
    conv_rhs => arg 1; arg 1; simp [uVec, hz]
    conv_rhs => lhs; rhs; simp [annularProbabilityDensityVec, hw]
    rw [hkernel]
  have hF : Integrable F
      (volume.prod volume) := by
    have hcompInt : Integrable (FVec ∘ complexPairToVecTwo)
        (volume.prod volume) := by
      simpa using
        volume_preserving_complexPairToVecTwo.integrable_comp_of_integrable hFVec
    exact hcompInt.congr (by
      filter_upwards with q
      exact (congrFun hcomp q).symm)
  have hFmeas : Measurable F := by
    have hρmeas :=
      (continuous_annularProbabilityDensity n).measurable
    fun_prop
  have hpolar := integrable_polarSecondIntegrand F hFmeas hF
  have hsections := hpolar.prod_right_ae
  have hinner {x : ℂ}
      (hx : Integrable (fun p => polarSecondIntegrand F (x, p))
        (volume.restrict Complex.polarCoord.target)) :
      (∫ p : ℝ × ℝ, polarSecondIntegrand F (x, p)
        ∂volume.restrict Complex.polarCoord.target) =
        -u x * ∫ r in Ioi 0,
          annularRadiusLaw n r * Real.log (max r ‖x‖) := by
    have htarget :
        volume.restrict Complex.polarCoord.target =
          (volume.restrict (Ioi 0)).prod
            (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Complex.polarCoord_target, Measure.prod_restrict, volume_eq_prod]
    rw [htarget] at hx ⊢
    rw [integral_prod _ hx]
    calc
      _ = ∫ r in Ioi (0 : ℝ),
            -u x * (2 * Real.pi * r * annularProbabilityRadial n r) *
              Real.log (max r ‖x‖) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            trans ∫ θ in Ioo (-Real.pi) Real.pi,
              -(u x * (r * annularProbabilityRadial n r)) *
                Real.log ‖x - Complex.polarCoord.symm (r, θ)‖
            · apply setIntegral_congr_fun measurableSet_Ioo
              intro θ hθ
              simp only [polarSecondIntegrand, F, annularProbabilityDensity_eq_radial,
                Complex.norm_polarCoord_symm, abs_of_pos hr]
              ring
            rw [integral_const_mul, integral_polarAngle_log_distance x hr]
            ring
      _ = ∫ r in Ioi 0,
            (-u x) * (annularRadiusLaw n r * Real.log (max r ‖x‖)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro r hr
            simp only [annularRadiusLaw]
            ring
      _ = -u x * ∫ r in Ioi 0,
            annularRadiusLaw n r * Real.log (max r ‖x‖) := by
            rw [integral_const_mul]
  have houterEq :
      (fun x => ∫ p : ℝ × ℝ, polarSecondIntegrand F (x, p)
        ∂volume.restrict Complex.polarCoord.target) =ᵐ[
          volume]
        (fun x => -(u x *
          ∫ r in Ioi 0,
            annularRadiusLaw n r * Real.log (max r ‖x‖))) := by
    filter_upwards [hsections] with x hx
    rw [hinner hx]
    ring
  have houterNeg := hpolar.integral_prod_left.congr houterEq
  refine ⟨(by
    have h := houterNeg.neg
    simpa using h), ?_⟩
  refine Eq.trans (integral_polarSecondIntegrand F hFmeas hF).symm ?_
  rw [integral_prod _ hpolar, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hsections] with x hx
  grind

end DOZZ

namespace DOZZ

open MeasureTheory Metric Set

/-!
# DOZZ.GFF.LocalKernelL2

The logarithmic diagonal singularity is square integrable locally in the plane. This is the
analytic input for the local L² Schur bound used by the G5 construction.
-/

/-- The square of the planar logarithmic singularity is integrable on every ball.

Near zero, `|log r| r^(1/4)` is bounded, so the square is dominated by a constant times
`r^(-1/2)`, which is locally integrable in dimension two. Away from zero the same domination
follows from the elementary logarithm-versus-power bound. -/
theorem integrable_log_norm_sq_on_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖ ^ 2) (ball 0 R) := by
  have hdim : 1 ≤ Module.finrank ℝ ℂ := by norm_num
  have hdecay : ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball 0 R),
      ‖Real.log ‖z‖ ^ 2‖ ≤ 16 * max R 1 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mem_ball_zero_iff] at hz
    have hz0 := hz.le.trans (le_max_left R 1)
    by_cases hzsmall : ‖z‖ ≤ 1
    · by_cases hzzero : ‖z‖ = 0
      · simp [hzzero]
      · have hzNe : z ≠ 0 := by
          intro hz'
          apply hzzero
          simp [hz']
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzNe
        have hrootpos : 0 < ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
        have hb := Real.abs_log_mul_self_rpow_lt _ (1 / 4 : ℝ) hpos hzsmall
          (by norm_num)
        have hpow : (‖z‖ ^ (1 / 4 : ℝ)) ^ 2 = ‖z‖ ^ (1 / 2 : ℝ) := by
          rw [pow_two, ← Real.rpow_add hpos]
          congr 1
          norm_num
        have hsmall : (Real.log ‖z‖) ^ 2 ≤ 16 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg z)]
          apply (le_div_iff₀ hrootpos).2
          have hs := (sq_le_sq₀
            (by positivity : 0 ≤ |Real.log ‖z‖| * ‖z‖ ^ (1 / 4 : ℝ))
            (by norm_num : (0 : ℝ) ≤ 4)).2 (by
              have hb' := hb.le
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hb'
              norm_num at hb' ⊢
              exact hb')
          rw [mul_pow, sq_abs, hpow] at hs
          norm_num at hs
          exact hs
        simpa using hsmall.trans (mul_le_mul_of_nonneg_right
          (by nlinarith [le_max_right R 1])
          (Real.rpow_pos_of_pos hpos _).le)
    · have hpos : 0 < ‖z‖ :=
        (by norm_num : (0 : ℝ) < 1).trans (lt_of_not_ge hzsmall)
      have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (le_of_not_ge hzsmall)
      have hl : Real.log ‖z‖ ≤ 4 * ‖z‖ ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div (norm_nonneg z)
          (by norm_num : (0 : ℝ) < 1 / 4)
        rw [div_eq_mul_inv] at h
        conv at h => rhs; rhs; norm_num
        nlinarith
      have hsq : Real.log ‖z‖ ^ 2 ≤ 16 * ‖z‖ ^ (1 / 2 : ℝ) := by
        have hs := (sq_le_sq₀ hlog
          (by positivity)).2 hl
        rw [mul_pow] at hs
        conv at hs => rhs; rhs; equals ‖z‖ ^ (1 / 2 : ℝ) =>
          rw [pow_two, ← Real.rpow_add hpos]
          congr 1
          norm_num
        nlinarith [hs]
      have hrootpos : 0 < ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hrootmul : ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) = ‖z‖ := by
        rw [← Real.rpow_add hpos]
        norm_num
      have hpow : ‖z‖ ^ (1 / 2 : ℝ) ≤ max R 1 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
        refine le_of_eq_of_le (b := ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) / ‖z‖ ^ (1 / 2 : ℝ)) ?_ ?_
        · field_simp
        rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg z)]
        bound
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      bound
  exact integrableOn_ball_of_norm_le_rpow hdim (by norm_num) hdecay ((Real.measurable_log.comp measurable_norm).pow_const 2 |>.aestronglyMeasurable)

private def subProdMap (p : ℂ × ℂ) : ℂ × ℂ := (p.1 - p.2, p.2)

private def invSubProdMap (p : ℂ × ℂ) : ℂ × ℂ := (p.1 + p.2, p.2)

/-- The square of the difference-log singularity is integrable on the product of two bounded
balls. The measure-preserving shear `(x,y) ↦ (x-y,y)` reduces this to the one-variable result. -/
theorem integrable_log_norm_sub_sq_on_pair_ball (R : ℝ) :
    IntegrableOn (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖ ^ 2)
      (ball 0 R ×ˢ ball 0 R)
      (volume.prod volume) := by
  let B : Set ℂ := ball 0 R
  let A : Set ℂ := ball 0 (2 * R)
  let μ : Measure (ℂ × ℂ) := volume.prod volume
  have hA : IntegrableOn (fun z => Real.log ‖z‖ ^ 2) A volume := integrable_log_norm_sq_on_ball _
  have hBlt : volume B < ⊤ := by
    exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B) :=
    (MeasureTheory.isFiniteMeasure_restrict).2 hBlt.ne
  have hAprod : IntegrableOn (fun p => Real.log ‖p.1‖ ^ 2)
      (A ×ˢ B) μ := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hA.comp_fst _
  have hsurj : Function.Surjective subProdMap := by
    intro p
    refine ⟨invSubProdMap p, ?_⟩
    ext <;> simp [subProdMap, invSubProdMap]
  have hleft : Function.LeftInverse invSubProdMap subProdMap := by
    intro p
    ext <;> simp [subProdMap, invSubProdMap]
  have hT :=
    MeasurableEmbedding.of_measurable_inverse ((measurable_fst.sub measurable_snd).prodMk measurable_snd) (Set.range_eq_univ.mpr hsurj ▸ MeasurableSet.univ) ((measurable_fst.add measurable_snd).prodMk measurable_snd) hleft
  have himage : subProdMap '' (B ×ˢ B) ⊆ A ×ˢ B := by
    rintro q ⟨p, hp, rfl⟩
    rcases hp with ⟨hx, hy⟩
    constructor
    · rw [mem_ball_zero_iff] at hx hy ⊢
      refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      refine lt_of_lt_of_eq (add_lt_add hx hy) ?_
      ring
    · exact hy
  have hpreimageInt :=
    ((MeasureTheory.measurePreserving_sub_prod _ _).integrableOn_image hT).mp (hAprod.mono_set himage)
  assumption

/-- The potential part of the covariance kernel is bounded on every ball, hence square integrable
on its product with itself. -/
theorem integrable_log_normPlus_sq_on_pair_ball (R : ℝ) :
    IntegrableOn (fun p : ℂ × ℂ => Real.log (normPlus p.1) ^ 2)
      (ball 0 R ×ˢ ball 0 R)
      (volume.prod volume) := by
  let B : Set ℂ := ball 0 R
  have hcont : Continuous (fun z => Real.log (normPlus z)) := by
    apply Continuous.log
    · exact continuous_const.max continuous_norm
    · intro z
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hball : IntegrableOn (fun z => Real.log (normPlus z) ^ 2) B volume := by
    exact (hcont.pow 2 |>.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hBlt : volume B < ⊤ := by
    exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B) :=
    (MeasureTheory.isFiniteMeasure_restrict).2 hBlt.ne
  have hprod : IntegrableOn (fun p => Real.log (normPlus p.1) ^ 2)
      (B ×ˢ B) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hball.comp_fst _
  assumption

/-- The full pinned covariance kernel is square integrable on every bounded product box. -/
theorem integrable_gffKernel_sq_on_pair_ball (R : ℝ) :
    IntegrableOn (fun p => gffKernel p.1 p.2 ^ 2)
      (ball 0 R ×ˢ ball 0 R)
      (volume.prod volume) := by
  let B : Set ℂ := ball 0 R
  let μ : Measure (ℂ × ℂ) := volume.prod volume
  have hDiff := integrable_log_norm_sub_sq_on_pair_ball R
  have hsum : IntegrableOn
      (fun p => 3 * (Real.log ‖p.1 - p.2‖ ^ 2 +
        Real.log (normPlus p.1) ^ 2 + Real.log (normPlus p.2) ^ 2))
      (B ×ˢ B) μ := by
    unfold MeasureTheory.IntegrableOn
    simpa [B, μ, add_assoc] using (hDiff.add ((integrable_log_normPlus_sq_on_pair_ball R).add (integrable_log_normPlus_sq_on_pair_ball R).swap)).const_mul 3
  have hkernel : IntegrableOn
      (fun p => gffKernel p.1 p.2 ^ 2) (B ×ˢ B) μ := by
    apply hsum.mono' (by
      apply (show Measurable (fun p : ℂ × ℂ => gffKernel p.1 p.2 ^ 2) from ?_)
        |>.aestronglyMeasurable
      fun_prop [gffKernel, normPlus])
    filter_upwards with p
    let a : ℝ := -Real.log ‖p.1 - p.2‖
    let b : ℝ := Real.log (normPlus p.1)
    let c : ℝ := Real.log (normPlus p.2)
    have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    conv_lhs => rhs; lhs; equals a + b + c => rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (a + b + c))]
    refine le_of_le_of_eq hsq ?_
    simp [a, b, c]
  assumption

end DOZZ
