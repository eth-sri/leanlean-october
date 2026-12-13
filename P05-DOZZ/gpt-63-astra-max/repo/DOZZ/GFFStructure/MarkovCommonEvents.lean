/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.LocalModeSubsequence
public import DOZZ.GFFStructure.DirichletCompletion
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public noncomputable section

section

/-!
# Fourier distribution versions of bounded disk maps

Normalized Fourier modes of any bounded disk L² map have summable squared
random L² norms. On a measurable full-measure event, their samples define
continuous Fourier functionals. Finite cutoff Fourier approximations identify
these measurable test evaluations with the original map on supported tests.
The original sample space and its sigma algebra are retained.
-/

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set _root_.Metric
open scoped Topology _root_.ENNReal _root_.NNReal _root_.InnerProductSpace lp
namespace DOZZ.Proofs

/-- A disk restriction bounded pointwise by one has norm controlled by the disk area. -/
theorem diskTestRestrictionL2_norm_le_area (c : ℂ) (ρ : ℝ) (f : TestFn)
    (hf : ∀ z, |f z| ≤ 1) :
    ‖diskTestRestrictionL2 c ρ f‖ ≤ Real.sqrt (volume (ball c ρ)).toReal := by
  let μ := volume.restrict (ball c ρ)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h := integral_mono_ae (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).integrable_sq (integrable_const (1 : ℝ))
    (ae_of_all μ (fun z => (sq_le_one_iff_abs_le_one _).mpr (hf z)))
  conv at h => rhs; equals (volume (ball c ρ)).toReal => simp [μ, Measure.real_def]
  rw [← diskTestRestrictionL2_norm_sq] at h
  exact (Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg).mpr h

/-- Square-summable L² norms give square-summable samples almost surely. -/
theorem ae_summable_sq_of_summable_L2_norms {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (W : ι → Lp ℝ 2 P) (hW : Summable (‖W ·‖^2)) :
    ∀ᵐ ω ∂P, Summable fun i => W i ω^2 := by
  let eNN := (‖W ·‖₊^2)
  have hnorm i : eLpNorm (W i) 2 P = ENNReal.ofReal ‖W i‖ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (W i))]
  have hmoment i : eLpNorm (fun ω => W i ω^2) 1 P = eNN i := by
    simp [DOZZ.eLpNorm_sq_eq_eLpNorm_two_sq _ (Lp.aestronglyMeasurable _), hnorm, eNN,
      enorm_eq_nnnorm]
  exact ae_summable_sq_of_tsum_eLpNorm_sq_ne_top _
    (by simpa [hmoment] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr (NNReal.summable_coe.2 (NNReal.summable_coe.1 (by assumption))))

/-- The actual normalized cosine coordinates of a completed disk map. -/
def diskFourierCosL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ R L : ℝ) (hR : 0 < R)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P) (k : Fin 2 → ℤ) : Lp ℝ 2 P :=
  (DOZZ.torusSobolevWeight k)⁻¹ • T (diskTestRestrictionL2 c ρ (DOZZ.localTorusCosTest R L hR k))

/-- The actual normalized sine coordinates of a completed disk map. -/
def diskFourierSinL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ R L : ℝ) (hR : 0 < R)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P) (k : Fin 2 → ℤ) : Lp ℝ 2 P :=
  (DOZZ.torusSobolevWeight k)⁻¹ • T (diskTestRestrictionL2 c ρ (DOZZ.localTorusSinTest R L hR k))

section FourierVersion
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) (c : ℂ) (ρ R L : ℝ) (hR : 0 < R)
variable (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P)

/-- Measurable cosine coordinate representatives on the original sample space. -/
def diskFourierCosEval (k : Fin 2 → ℤ) : Ω → ℝ :=
  (Lp.aestronglyMeasurable (diskFourierCosL2 P c ρ R L hR T k)).mk _

/-- Measurable sine coordinate representatives on the original sample space. -/
def diskFourierSinEval (k : Fin 2 → ℤ) : Ω → ℝ :=
  (Lp.aestronglyMeasurable (diskFourierSinL2 P c ρ R L hR T k)).mk _

/-- The chosen cosine representatives are measurable. -/
theorem measurable_diskFourierCosEval (k : Fin 2 → ℤ) :
    Measurable (diskFourierCosEval P c ρ R L hR T k) :=
  AEStronglyMeasurable.measurable_mk _

/-- The chosen sine representatives are measurable. -/
theorem measurable_diskFourierSinEval (k : Fin 2 → ℤ) :
    Measurable (diskFourierSinEval P c ρ R L hR T k) :=
  AEStronglyMeasurable.measurable_mk _

/-- Measurable cosine representatives retain the actual L² coordinates. -/
theorem diskFourierCosEval_ae_eq (k : Fin 2 → ℤ) :
    diskFourierCosEval P c ρ R L hR T k =ᵐ[P] ⇑(diskFourierCosL2 P c ρ R L hR T k) :=
  (AEStronglyMeasurable.ae_eq_mk _).symm

/-- Measurable sine representatives retain the actual L² coordinates. -/
theorem diskFourierSinEval_ae_eq (k : Fin 2 → ℤ) :
    diskFourierSinEval P c ρ R L hR T k =ᵐ[P] ⇑(diskFourierSinL2 P c ρ R L hR T k) :=
  (AEStronglyMeasurable.ae_eq_mk _).symm

/-- The cosine sample coordinates are square summable almost surely. -/
theorem ae_summable_diskFourierCosEval_sq :
    ∀ᵐ ω ∂P, Summable fun k => (diskFourierCosEval P c ρ R L hR T k ω)^2 := by
  /- Normalized cosine coordinates have summable squared L² norms. -/
  have summable_diskFourierCosL2_norm_sq : Summable fun k => ‖diskFourierCosL2 P c ρ R L hR T k‖^2 := by
    let C := ‖T‖*Real.sqrt (volume (ball c ρ)).toReal
    apply Summable.of_nonneg_of_le (fun k => sq_nonneg _)
      (f := fun k => (DOZZ.torusSobolevWeight k)⁻¹^2*C^2)
    · intro k
      rw [← mul_pow]
      apply (sq_le_sq₀ (norm_nonneg _) _).mpr
      /- Cosine coordinate norm bounds are uniform in the frequency. -/
      have hw : 0 ≤ DOZZ.torusSobolevWeight k := by unfold DOZZ.torusSobolevWeight; positivity
      rw [diskFourierCosL2,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hw)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hw)
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (diskTestRestrictionL2_norm_le_area c ρ _ (DOZZ.localTorusCosTest_abs_le_one R L hR k)) (norm_nonneg _))
      dsimp only [C,DOZZ.torusSobolevWeight]
      positivity
    · exact DOZZ.summable_torusSobolevWeight_inv_sq.mul_right _
  filter_upwards [ae_summable_sq_of_summable_L2_norms P (diskFourierCosL2 P c ρ R L hR T)
    (summable_diskFourierCosL2_norm_sq),
    ae_all_iff.mpr (diskFourierCosEval_ae_eq P c ρ R L hR T)] with ω hs he
  simpa [he] using hs

/-- The sine sample coordinates are square summable almost surely. -/
theorem ae_summable_diskFourierSinEval_sq :
    ∀ᵐ ω ∂P, Summable fun k => (diskFourierSinEval P c ρ R L hR T k ω)^2 := by
  /- Normalized sine coordinates have summable squared L² norms. -/
  have summable_diskFourierSinL2_norm_sq : Summable fun k => ‖diskFourierSinL2 P c ρ R L hR T k‖^2 := by
    let C := ‖T‖*Real.sqrt (volume (ball c ρ)).toReal
    apply Summable.of_nonneg_of_le (fun k => sq_nonneg _)
      (f := fun k => (DOZZ.torusSobolevWeight k)⁻¹^2*C^2)
    · intro k
      rw [← mul_pow]
      apply (sq_le_sq₀ (norm_nonneg _) _).mpr
      /- Sine coordinate norm bounds are uniform in the frequency. -/
      have hw : 0 ≤ DOZZ.torusSobolevWeight k := by unfold DOZZ.torusSobolevWeight; positivity
      rw [diskFourierSinL2,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hw)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hw)
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (diskTestRestrictionL2_norm_le_area c ρ _ (DOZZ.localTorusSinTest_abs_le_one R L hR k)) (norm_nonneg _))
      dsimp only [C,DOZZ.torusSobolevWeight]
      positivity
    · exact DOZZ.summable_torusSobolevWeight_inv_sq.mul_right _
  filter_upwards [ae_summable_sq_of_summable_L2_norms P (diskFourierSinL2 P c ρ R L hR T)
    (summable_diskFourierSinL2_norm_sq),
    ae_all_iff.mpr (diskFourierSinEval_ae_eq P c ρ R L hR T)] with ω hs he
  simpa [he] using hs

/-- The measurable extended-real cosine square sum. -/
def diskFourierCosEnergy (ω : Ω) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℤ, ENNReal.ofReal ((diskFourierCosEval P c ρ R L hR T k ω)^2)

/-- The measurable extended-real sine square sum. -/
def diskFourierSinEnergy (ω : Ω) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℤ, ENNReal.ofReal ((diskFourierSinEval P c ρ R L hR T k ω)^2)

/-- A measurable full-measure square-summability event for this disk map. -/
def diskFourierGood (ω : Ω) : Prop :=
  diskFourierCosEnergy P c ρ R L hR T ω ≠ ∞ ∧ diskFourierSinEnergy P c ρ R L hR T ω ≠ ∞

/-- The cosine energy sum is measurable. -/
theorem measurable_diskFourierCosEnergy : Measurable (diskFourierCosEnergy P c ρ R L hR T) :=
  Measurable.tsum (fun k => ENNReal.measurable_ofReal.comp ((measurable_diskFourierCosEval P c ρ R L hR T k).pow_const 2))

/-- The sine energy sum is measurable. -/
theorem measurable_diskFourierSinEnergy : Measurable (diskFourierSinEnergy P c ρ R L hR T) :=
  Measurable.tsum (fun k => ENNReal.measurable_ofReal.comp ((measurable_diskFourierSinEval P c ρ R L hR T k).pow_const 2))

/-- The good event is measurable in the original sigma algebra. -/
theorem measurableSet_diskFourierGood : MeasurableSet {ω | diskFourierGood P c ρ R L hR T ω} :=
  (MeasurableSet.preimage ((measurableSet_singleton ∞).compl)
    (measurable_diskFourierCosEnergy P c ρ R L hR T)).inter
    (MeasurableSet.preimage ((measurableSet_singleton ∞).compl)
      (measurable_diskFourierSinEnergy P c ρ R L hR T))

/-- The good event has full probability without changing the sample space. -/
theorem ae_diskFourierGood : ∀ᵐ ω ∂P, diskFourierGood P c ρ R L hR T ω := by
  filter_upwards [ae_summable_diskFourierCosEval_sq P c ρ R L hR T,
    ae_summable_diskFourierSinEval_sq P c ρ R L hR T] with ω hc hs
  exact ⟨hc.tsum_ofReal_ne_top,hs.tsum_ofReal_ne_top⟩

/-- On the good event, the cosine coordinates belong to ℓ². -/
theorem diskFourierCosEval_summable_of_good (ω : Ω) (hω : diskFourierGood P c ρ R L hR T ω) :
    Summable fun k => (diskFourierCosEval P c ρ R L hR T k ω)^2 := by
  simpa [diskFourierCosEnergy,ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hω.1

/-- On the good event, the sine coordinates belong to ℓ². -/
theorem diskFourierSinEval_summable_of_good (ω : Ω) (hω : diskFourierGood P c ρ R L hR T ω) :
    Summable fun k => (diskFourierSinEval P c ρ R L hR T k ω)^2 := by
  simpa [diskFourierSinEnergy,ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hω.2

/-- The actual sample's square-summable complex Fourier coordinate vector. -/
def diskFourierComplexLp (ω : Ω) (hω : diskFourierGood P c ρ R L hR T ω) :
    lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) := by
  let b : (Fin 2 → ℤ) → ℂ := fun k =>
    (diskFourierCosEval P c ρ R L hR T k ω : ℂ)-Complex.I*(diskFourierSinEval P c ρ R L hR T k ω : ℂ)
  have hpoint k : ‖b k‖^2 = (diskFourierCosEval P c ρ R L hR T k ω)^2+
      (diskFourierSinEval P c ρ R L hR T k ω)^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [b,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  exact DOZZ.gffComplexLpOfSummableNormSquares b
    (((diskFourierCosEval_summable_of_good P c ρ R L hR T ω hω).add
      (diskFourierSinEval_summable_of_good P c ρ R L hR T ω hω)).congr (fun k => (hpoint k).symm))

/-- Pair the sample coordinates with a complex ℓ² sequence and take the real component. -/
def diskFourierPairingCLM (ω : Ω) (hω : diskFourierGood P c ρ R L hR T ω) :
    lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (innerSL ℂ (diskFourierComplexLp P c ρ R L hR T ω hω)))

/-- The smooth-test Fourier functional on the original sample space. -/
def diskFourierDistributionCLM (ω : Ω) (hω : diskFourierGood P c ρ R L hR T ω) :
    TestFn →L[ℝ] ℝ :=
  (diskFourierPairingCLM P c ρ R L hR T ω hω).comp (DOZZ.torusH2WeightedFourierCoeffCLM L)

/-- Finite scalar Fourier pairings are defined for every sample. -/
def diskFourierPartialEval (f : TestFn) (s : Finset (Fin 2 → ℤ)) (ω : Ω) : ℝ :=
  s.sum fun k => (DOZZ.torusH2WeightedFourierCoeffCLM L f k).re*diskFourierCosEval P c ρ R L hR T k ω-
    (DOZZ.torusH2WeightedFourierCoeffCLM L f k).im*diskFourierSinEval P c ρ R L hR T k ω

/-- The scalar Fourier limit used to prove evaluation measurability. -/
def diskFourierEval (f : TestFn) (ω : Ω) : ℝ :=
  limUnder atTop (fun s => diskFourierPartialEval P c ρ R L hR T f s ω)

/-- Every finite Fourier pairing is measurable. -/
theorem measurable_diskFourierPartialEval (f : TestFn) (s : Finset (Fin 2 → ℤ)) :
    Measurable (diskFourierPartialEval P c ρ R L hR T f s) := by
  classical
  exact Finset.measurable_sum s (fun k _ =>
    (measurable_const.mul (measurable_diskFourierCosEval P c ρ R L hR T k)).sub
      (measurable_const.mul (measurable_diskFourierSinEval P c ρ R L hR T k)))

/-- Fourier limits have measurable scalar evaluations. -/
theorem measurable_diskFourierEval (f : TestFn) : Measurable (diskFourierEval P c ρ R L hR T f) := (StronglyMeasurable.limUnder (l := atTop)
    (fun s => (measurable_diskFourierPartialEval P c ρ R L hR T f s).stronglyMeasurable)).measurable

/-- The finite Fourier pairing sums to the continuous sample functional. -/
theorem hasSum_diskFourierPartialEval (f : TestFn) (ω : Ω) (hω : diskFourierGood P c ρ R L hR T ω) :
    HasSum (fun k => (DOZZ.torusH2WeightedFourierCoeffCLM L f k).re*diskFourierCosEval P c ρ R L hR T k ω-
      (DOZZ.torusH2WeightedFourierCoeffCLM L f k).im*diskFourierSinEval P c ρ R L hR T k ω)
      (diskFourierDistributionCLM P c ρ R L hR T ω hω f) := by
  let b := diskFourierComplexLp P c ρ R L hR T ω hω
  let a := DOZZ.torusH2WeightedFourierCoeffCLM L f
  have hh := (lp.hasSum_inner b a).mapL Complex.reCLM
  have he k : (⟪b k,a k⟫_ℂ).re = (DOZZ.torusH2WeightedFourierCoeffCLM L f k).re*diskFourierCosEval P c ρ R L hR T k ω-
      (DOZZ.torusH2WeightedFourierCoeffCLM L f k).im*diskFourierSinEval P c ρ R L hR T k ω := by
    rw [RCLike.inner_apply]
    change (a k*star ((diskFourierCosEval P c ρ R L hR T k ω : ℂ)-
      Complex.I*(diskFourierSinEval P c ρ R L hR T k ω : ℂ))).re = _
    simp [Complex.mul_re,Complex.mul_im]
    ring
  change HasSum (fun k => (⟪b k,a k⟫_ℂ).re) (⟪b,a⟫_ℂ).re at hh
  change HasSum _ (⟪b,a⟫_ℂ).re
  simpa only [he] using hh

/-- On the good event, measurable evaluation equals the continuous Fourier functional. -/
theorem diskFourierEval_eq_distributionCLM_apply (f : TestFn) (ω : Ω)
    (hω : diskFourierGood P c ρ R L hR T ω) : diskFourierEval P c ρ R L hR T f ω =
      diskFourierDistributionCLM P c ρ R L hR T ω hω f := (hasSum_diskFourierPartialEval P c ρ R L hR T f ω hω).limUnder_eq

/-- The sample Fourier distribution, set to zero off its measurable full-measure event. -/
def diskFourierDistribution (ω : Ω) : TestFn →L[ℝ] ℝ := by
  classical
  exact if hω : diskFourierGood P c ρ R L hR T ω then diskFourierDistributionCLM P c ρ R L hR T ω hω else 0

/-- The selected distribution has measurable evaluations for every global test. -/
theorem measurable_diskFourierDistribution_apply (f : TestFn) :
    Measurable (fun ω => diskFourierDistribution P c ρ R L hR T ω f) := by
  have he : (fun ω => diskFourierDistribution P c ρ R L hR T ω f) =
      {ω | diskFourierGood P c ρ R L hR T ω}.indicator (diskFourierEval P c ρ R L hR T f) := by
    funext ω
    by_cases hω : diskFourierGood P c ρ R L hR T ω
    · rw [diskFourierDistribution,dite_eq_left hω,Set.indicator_of_mem (by exact hω : ω ∈ {ω | diskFourierGood P c ρ R L hR T ω})]
      exact (diskFourierEval_eq_distributionCLM_apply P c ρ R L hR T f ω hω).symm
    · rw [diskFourierDistribution,dite_eq_right hω,Set.indicator_of_notMem (by exact hω : ω ∉ {ω | diskFourierGood P c ρ R L hR T ω})]
      rfl
  exact he ▸ (measurable_diskFourierEval P c ρ R L hR T f).indicator (measurableSet_diskFourierGood P c ρ R L hR T)

/-- A finite weighted Fourier evaluation as an actual random L² variable. -/
def diskFourierPartialL2 (f : TestFn) (s : Finset (Fin 2 → ℤ)) : Lp ℝ 2 P :=
  s.sum fun k => (DOZZ.torusH2WeightedFourierCoeffCLM L f k).re • diskFourierCosL2 P c ρ R L hR T k-
    (DOZZ.torusH2WeightedFourierCoeffCLM L f k).im • diskFourierSinL2 P c ρ R L hR T k

/-- Finite measurable Fourier evaluations retain their actual L² finite sums. -/
theorem diskFourierPartialEval_ae_eq_partialL2 (f : TestFn) (s : Finset (Fin 2 → ℤ)) :
    diskFourierPartialEval P c ρ R L hR T f s =ᵐ[P] ⇑(diskFourierPartialL2 P c ρ R L hR T f s) := by
  classical
  let a := DOZZ.torusH2WeightedFourierCoeffCLM L f
  let term k := (a k).re • diskFourierCosL2 P c ρ R L hR T k-
    (a k).im • diskFourierSinL2 P c ρ R L hR T k
  have he k : (fun ω => (a k).re*diskFourierCosEval P c ρ R L hR T k ω-
      (a k).im*diskFourierSinEval P c ρ R L hR T k ω) =ᵐ[P] ⇑(term k) := by
    filter_upwards [diskFourierCosEval_ae_eq P c ρ R L hR T k,
      diskFourierSinEval_ae_eq P c ρ R L hR T k,
      Lp.coeFn_smul (a k).re (diskFourierCosL2 P c ρ R L hR T k),
      Lp.coeFn_smul (a k).im (diskFourierSinL2 P c ρ R L hR T k),
      Lp.coeFn_sub ((a k).re • diskFourierCosL2 P c ρ R L hR T k)
        _] with ω hc hs hre him hsub
    rw [hsub,Pi.sub_apply,hre,him,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hc,hs]
  filter_upwards [ae_all_iff.mpr he,Lp.coeFn_fun_finsetSum s term] with ω he hsum
  exact hsum ▸ Finset.sum_congr rfl (fun k _ => he k)

/-- Normalized weighted finite coordinates equal the actual cutoff Fourier test evaluations. -/
theorem diskFourierPartialL2_eq_completedPartialTest (hL : 0 < L) (hbox : L/2 = R+2)
    (f : TestFn) (hf : Function.support f ⊆ ball 0 (R-1)) (s : Finset (Fin 2 → ℤ)) :
    diskFourierPartialL2 P c ρ R L hR T f s =
      T (diskTestRestrictionL2 c ρ (DOZZ.equatorLocalFourierPartialTest R L hR f s)) := by
  change (∑ k ∈ s, ((DOZZ.torusH2WeightedFourierCoeffCLM L f k).re • diskFourierCosL2 P c ρ R L hR T k-
      (DOZZ.torusH2WeightedFourierCoeffCLM L f k).im • diskFourierSinL2 P c ρ R L hR T k)) =
      T ((diskTestRestrictionLinearMap c ρ) (DOZZ.equatorLocalFourierPartialTest R L hR f s))
  rw [DOZZ.equatorLocalFourierPartialTest,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [DOZZ.torusH2WeightedFourierCoeffCLM_apply L (R-1) hL (by linarith) f hf k]
  simp only [diskFourierCosL2,diskFourierSinL2,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,smul_smul,map_sub,map_smul]
  have hw : DOZZ.torusSobolevWeight k ≠ 0 := by unfold DOZZ.torusSobolevWeight; positivity
  conv_lhs => lhs; lhs; equals (UnitAddTorus.mFourierCoeff (DOZZ.torusPeriodizationLp L f) k).re =>
    field_simp
  conv_lhs => rhs; lhs; equals (UnitAddTorus.mFourierCoeff (DOZZ.torusPeriodizationLp L f) k).im =>
    field_simp
  rfl

end FourierVersion

/-- Cutoff Fourier tests approximate every supported test in disk area L². -/
theorem tendsto_diskRestriction_fourierPartialTest (c : ℂ) (ρ R L : ℝ)
    (hR : 0 < R) (hL : 0 < L) (hbox : L/2 = R+2)
    (f : TestFn) (hf : Function.support f ⊆ ball 0 (R-1)) :
    Tendsto (fun s => diskTestRestrictionL2 c ρ (DOZZ.equatorLocalFourierPartialTest R L hR f s))
      atTop (𝓝 (diskTestRestrictionL2 c ρ f)) := by
  let err s := DOZZ.torusRealFourierPartialSum L f s-
    DOZZ.torusFourierRealPartCLM (DOZZ.torusPeriodizationLp L f)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self] using (DOZZ.torusRealFourierPartialSum_tendsto L f).sub_const
      (DOZZ.torusFourierRealPartCLM (DOZZ.torusPeriodizationLp L f))
  have hn : Tendsto (L^2*‖err ·‖^2) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero] using
      tendsto_const_nhds.mul (he.norm.pow 2)
  have hb s : ‖diskTestRestrictionL2 c ρ (DOZZ.equatorLocalFourierPartialTest R L hR f s)-
      diskTestRestrictionL2 c ρ f‖^2 ≤ L^2*‖err s‖^2 := by
    rw [← diskTestRestrictionL2_sub,diskTestRestrictionL2_norm_sq]
    let g := DOZZ.equatorLocalFourierPartialTest R L hR f s-f
    exact (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun z => sq_nonneg _)) (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).integrable_sq).trans
      (DOZZ.integral_sq_equatorLocalFourierPartialTest_sub_le R L hR hL hbox f s hf)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (squeeze_zero (fun s => sq_nonneg _) hb hn)

/-- The selected Fourier distribution represents the actual completed map on supported tests. -/
theorem diskFourierDistribution_apply_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ R L : ℝ) (hR : 0 < R) (hL : 0 < L) (hbox : L/2 = R+2)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P)
    (f : TestFn) (hf : Function.support f ⊆ ball 0 (R-1)) :
    (fun ω => diskFourierDistribution P c ρ R L hR T ω f) =ᵐ[P]
      ⇑(T (diskTestRestrictionL2 c ρ f)) := by
  have hLp : Tendsto (diskFourierPartialL2 P c ρ R L hR T f) atTop
      (𝓝 (T (diskTestRestrictionL2 c ρ f))) := by
    change Tendsto (fun s => diskFourierPartialL2 P c ρ R L hR T f s) atTop _
    simp_rw [diskFourierPartialL2_eq_completedPartialTest P c ρ R L hR T hL hbox f hf]
    /- Any bounded completed disk map preserves cutoff Fourier approximation. -/
    exact T.continuous.tendsto _ |>.comp (tendsto_diskRestriction_fourierPartialTest c ρ R L hR hL hbox f hf)
  obtain ⟨s,hs,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae'
  filter_upwards [hAE,ae_diskFourierGood P c ρ R L hR T,
    ae_all_iff.mpr (fun n => diskFourierPartialEval_ae_eq_partialL2 P c ρ R L hR T f (s n))] with ω hLpω hω he
  rw [diskFourierDistribution, dite_eq_left hω]
  exact tendsto_nhds_unique ((hasSum_diskFourierPartialEval P c ρ R L hR T f ω hω).comp hs) (hLpω.congr (fun n => (he n).symm))

end DOZZ.Proofs

end

section

/-!
# Supported versions of the actual Dirichlet completion

A fixed smooth cutoff turns the Fourier chart into a global random distribution
on the original probability space. Every evaluation is measurable and equals
its actual completed L² variable. The separable coefficient-space factorization
provides one event on which all exterior tests vanish. Gaussianity, Green
covariance, centering and independence transfer to this supported version.
-/

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set _root_.Metric TopologicalSpace
open scoped Topology _root_.ENNReal _root_.NNReal _root_.InnerProductSpace lp
namespace DOZZ.Proofs

/-- Radius of a Fourier chart surrounding a fixed disk. -/
def diskDistributionChartRadius (c : ℂ) (ρ : ℝ) : ℝ := ‖c‖+|ρ|+5

/-- The Fourier chart has strictly positive radius. -/
theorem diskDistributionChartRadius_pos (c : ℂ) (ρ : ℝ) : 0 < diskDistributionChartRadius c ρ := by
  unfold diskDistributionChartRadius
  positivity

/-- The physical torus box side for one disk chart. -/
def diskDistributionChartSide (c : ℂ) (ρ : ℝ) : ℝ := 2*(diskDistributionChartRadius c ρ+2)

/-- A fixed smooth cutoff which equals one on the closed target disk. -/
def diskDistributionCutoff (c : ℂ) (ρ : ℝ) : ContDiffBump (0 : ℂ) :=
  DOZZ.localTorusCutoff (‖c‖+|ρ|+1) (by positivity)

/-- Multiplication by the fixed disk cutoff is continuous in the test-function topology. -/
def diskDistributionCutoffCLM (c : ℂ) (ρ : ℝ) : TestFn →L[ℝ] TestFn :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) (diskDistributionCutoff c ρ).contDiff

/-- The cutoff test has its literal product value. -/
theorem diskDistributionCutoffCLM_apply (c : ℂ) (ρ : ℝ) (f : TestFn) (z : ℂ) :
    diskDistributionCutoffCLM c ρ f z = f z*diskDistributionCutoff c ρ z := rfl

/-- The fixed cutoff does not change any target disk L² restriction. -/
theorem diskTestRestrictionL2_cutoff (c : ℂ) (ρ : ℝ) (f : TestFn) :
    diskTestRestrictionL2 c ρ (diskDistributionCutoffCLM c ρ f) = diskTestRestrictionL2 c ρ f := by
  apply Lp.ext
  filter_upwards [diskTestRestrictionL2_ae_eq c ρ _,
    diskTestRestrictionL2_ae_eq c ρ f,ae_restrict_mem measurableSet_ball] with z hcut hf hz
  rw [hcut,hf,diskDistributionCutoffCLM_apply,show diskDistributionCutoff c ρ z = 1 by
      apply DOZZ.localTorusCutoff_eq_one
      rw [mem_closedBall_iff_norm,sub_zero]
      have hbound : ‖z‖ ≤ ‖z-c‖+‖c‖ := by simpa using norm_add_le (z-c) c
      have hz' := mem_ball_iff_norm.mp hz
      linarith [le_abs_self ρ],mul_one]

section Distribution
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) (c : ℂ) (ρ : ℝ)
variable (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P)

/-- The actual global Fourier version of the bounded disk map as a continuous test functional. -/
def completedDiskDistributionCLM (ω : Ω) : TestFn →L[ℝ] ℝ :=
  (diskFourierDistribution P c ρ (diskDistributionChartRadius c ρ)
    (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) T ω).comp
      (diskDistributionCutoffCLM c ρ)

/-- The supported random distribution constructed on the original sample space. -/
def completedDiskDistribution : Ω → Distr := completedDiskDistributionCLM P c ρ T

/-- Every global test evaluation of the distribution version is measurable. -/
theorem measurable_completedDiskDistribution_apply (f : TestFn) :
    Measurable (fun ω => completedDiskDistribution P c ρ T ω f) :=
  measurable_diskFourierDistribution_apply P c ρ (diskDistributionChartRadius c ρ)
    (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) T
      (diskDistributionCutoffCLM c ρ f)

/-- The global distribution version represents the actual completed variable on each test. -/
theorem completedDiskDistribution_apply_ae_eq (f : TestFn) :
    (fun ω => completedDiskDistribution P c ρ T ω f) =ᵐ[P] ⇑(T (diskTestRestrictionL2 c ρ f)) := by
  /- Each cutoff test lies strictly within the Fourier chart's approximation region. -/
  have diskDistributionCutoffCLM_support_subset :
      Function.support (diskDistributionCutoffCLM c ρ f) ⊆
        ball 0 (diskDistributionChartRadius c ρ-1) := by
    have hs : tsupport (diskDistributionCutoffCLM c ρ f) ⊆ tsupport (diskDistributionCutoff c ρ) := by
      exact tsupport_mul_subset_right
    rw [show tsupport (diskDistributionCutoff c ρ) = closedBall (0 : ℂ) (‖c‖+|ρ|+1+2) from
      DOZZ.localTorusCutoff_tsupport _ _] at hs
    exact subset_tsupport _ |>.trans (hs.trans (closedBall_subset_ball (by
      unfold diskDistributionChartRadius; linarith)))
  have h := diskFourierDistribution_apply_ae_eq P c ρ (diskDistributionChartRadius c ρ)
    (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) (by
      unfold diskDistributionChartSide; linarith [diskDistributionChartRadius_pos c ρ]) (by unfold diskDistributionChartSide; ring) T
    (diskDistributionCutoffCLM c ρ f) (diskDistributionCutoffCLM_support_subset)
  rw [diskTestRestrictionL2_cutoff] at h
  exact h

/-- Every global evaluation of the actual distribution version belongs to random L². -/
theorem completedDiskDistribution_apply_memLp (f : TestFn) :
    MemLp (fun ω => completedDiskDistribution P c ρ T ω f) 2 P :=
  (Lp.memLp (T (diskTestRestrictionL2 c ρ f))).ae_eq (completedDiskDistribution_apply_ae_eq P c ρ T f).symm

/-- A centered completed map gives centered distribution evaluations. -/
theorem completedDiskDistribution_apply_integral_zero
    (hT : ∀ f : TestFn, (∫ ω, T (diskTestRestrictionL2 c ρ f) ω ∂P) = 0) (f : TestFn) :
    (∫ ω, completedDiskDistribution P c ρ T ω f ∂P) = 0 := by
  exact integral_congr_ae (completedDiskDistribution_apply_ae_eq P c ρ T f) ▸ hT f

/-- The globally indexed distribution version retains joint Gaussianity. -/
theorem completedDiskDistribution_isGaussianProcess
    (hT : IsGaussianProcess (fun f => ⇑(T (diskTestRestrictionL2 c ρ f))) P) :
    IsGaussianProcess (fun f : TestFn => fun ω => completedDiskDistribution P c ρ T ω f) P :=
  hT.congr (fun f => (completedDiskDistribution_apply_ae_eq P c ρ T f).symm)

/-- Every covariance of the global distribution version is the actual completed covariance. -/
theorem completedDiskDistribution_covariance_eq (f g : TestFn) :
    covariance (fun ω => completedDiskDistribution P c ρ T ω f)
      (fun ω => completedDiskDistribution P c ρ T ω g) P =
      covariance (T (diskTestRestrictionL2 c ρ f)) (T (diskTestRestrictionL2 c ρ g)) P :=
  covariance_congr_ae (completedDiskDistribution_apply_ae_eq P c ρ T f)
    (completedDiskDistribution_apply_ae_eq P c ρ T g)
end Distribution

/-- Countably indexed complex ℓ² is separable. -/
theorem separableSpace_complex_l2 {ι : Type*} [Countable ι] :
    SeparableSpace (lp (fun _ : ι => ℂ) 2) := by
  classical
  let b : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hc := ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  rw [← Submodule.topologicalClosure_coe,b.dense_span] at hc
  exact (isSeparable_univ_iff).mp hc

/-- Testwise vanishing upgrades to one event on a separable parameter space of continuous functions. -/
theorem ae_forall_continuous_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SeparableSpace E] (P : Measure Ω) (F : Ω → E → ℝ)
    (hF : ∀ ω, Continuous (F ω)) (hzero : ∀ x, (F · x) =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ x, F ω x = 0 := by
  obtain ⟨s,hs,hd⟩ := exists_countable_dense E
  let _ := hs.to_subtype
  have hz : ∀ᵐ ω ∂P, ∀ x : s, F ω x.1 = 0 := ae_all_iff.mpr (fun x => hzero x.1)
  filter_upwards [hz] with ω hω
  have he : EqOn (F ω) 0 s := fun x hx => hω ⟨x,hx⟩
  intro x
  exact he.closure (hF ω) continuous_const (hd x)

/-- The coefficient map through which the global disk distribution factors. -/
def completedDiskFourierCoeffCLM (c : ℂ) (ρ : ℝ) :
    TestFn →L[ℝ] lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) :=
  (DOZZ.torusH2WeightedFourierCoeffCLM (diskDistributionChartSide c ρ)).comp (diskDistributionCutoffCLM c ρ)

/-- The selected random continuous functional on the Fourier coefficient space. -/
def completedDiskFourierPairingCLM {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ : ℝ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P) (ω : Ω) :
    lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) →L[ℝ] ℝ := by
  classical
  exact if hω : diskFourierGood P c ρ (diskDistributionChartRadius c ρ)
    (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) T ω then
      diskFourierPairingCLM P c ρ (diskDistributionChartRadius c ρ)
        (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) T ω hω else 0

/-- The global disk distribution factors through a fixed separable Fourier coefficient space. -/
theorem completedDiskDistribution_eq_fourierPairing {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ : ℝ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P) (ω : Ω) (f : TestFn) :
    completedDiskDistribution P c ρ T ω f = completedDiskFourierPairingCLM P c ρ T ω
      (completedDiskFourierCoeffCLM c ρ f) := by
  change diskFourierDistribution P c ρ (diskDistributionChartRadius c ρ)
    (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) T ω (diskDistributionCutoffCLM c ρ f) = _
  by_cases hω : diskFourierGood P c ρ (diskDistributionChartRadius c ρ)
    (diskDistributionChartSide c ρ) (diskDistributionChartRadius_pos c ρ) T ω
  · rw [diskFourierDistribution,dite_eq_left hω,completedDiskFourierPairingCLM,dite_eq_left hω]
    rfl
  · rw [diskFourierDistribution,dite_eq_right hω,completedDiskFourierPairingCLM,dite_eq_right hω]
    rfl

/-- The distribution version vanishes on all exterior tests on one full-measure event. -/
theorem ae_completedDiskDistribution_exterior_tests_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ : ℝ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P) :
    ∀ᵐ ω ∂P, ∀ f : TestFn, tsupport f ⊆ (closedBall c ρ)ᶜ → completedDiskDistribution P c ρ T ω f = 0 := by
  let _ : SeparableSpace (lp (fun _ : Fin 2 → ℤ => ℂ) 2) := separableSpace_complex_l2
  let S := (completedDiskFourierCoeffCLM c ρ) '' {f : TestFn | tsupport f ⊆ (closedBall c ρ)ᶜ}
  let F : Ω → S → ℝ := fun ω u => completedDiskFourierPairingCLM P c ρ T ω u.1
  have hzero : ∀ u : S, (F · u) =ᵐ[P] 0 := by
    intro u
    obtain ⟨f,hf,he⟩ := u.2
    filter_upwards [completedDiskDistribution_apply_ae_eq P c ρ T f,Lp.coeFn_zero ℝ 2 P] with ω hω hz
    change completedDiskFourierPairingCLM P c ρ T ω _ = 0
    rw [← he,← completedDiskDistribution_eq_fourierPairing,hω,show diskTestRestrictionL2 c ρ f = 0 by
        apply Lp.ext
        filter_upwards [diskTestRestrictionL2_ae_eq c ρ f,Lp.coeFn_zero ℝ 2 _,
          ae_restrict_mem measurableSet_ball] with z he hz hball
        rw [he,hz]
        by_contra h
        exact hf (subset_closure h) (ball_subset_closedBall hball),map_zero,hz]
    rfl
  filter_upwards [(ae_forall_continuous_eq_zero P F
    (fun ω => (completedDiskFourierPairingCLM P c ρ T ω).continuous.comp continuous_subtype_val) hzero)] with ω hω
  intro f hf
  rw [completedDiskDistribution_eq_fourierPairing]
  exact hω ⟨completedDiskFourierCoeffCLM c ρ f,⟨f,hf,rfl⟩⟩

/-- The actual supported Dirichlet distribution obtained from the completed residual map. -/
def dirichletDistribution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ)) : Ω → Distr :=
  completedDiskDistribution P c ρ (dirichletCompletedL2Map P X Xc hX hc c R ρ hR V hV hU)

/-- Every global Dirichlet distribution evaluation retains the actual completed residual. -/
theorem dirichletDistribution_apply_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (f : TestFn) : (fun ω => dirichletDistribution P X Xc hX hc c R ρ hR V hV hU ω f) =ᵐ[P] ⇑(dirichletCompletedL2Map P X Xc hX hc c R ρ hR V hV hU (diskTestRestrictionL2 c ρ f)) :=
  completedDiskDistribution_apply_ae_eq P c ρ (dirichletCompletedL2Map P X Xc hX hc c R ρ hR V hV hU) f

/-- Every global Dirichlet distribution evaluation is centered. -/
theorem dirichletDistribution_apply_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f : TestFn) : (∫ ω, dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f ∂P) = 0 :=
  completedDiskDistribution_apply_integral_zero P c ρ (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU)
    (fun f => dirichletCompletedL2Map_integral_zero P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim _) f

/-- The actual supported Dirichlet distribution has exactly the Green covariance
`DOZZ.diskGreenCovariance`. -/
theorem dirichletDistribution_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) : covariance (fun ω => dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f) (fun ω => dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω g) P =
      diskGreenCovariance c ρ hρ f g := by
  rw [dirichletDistribution,completedDiskDistribution_covariance_eq P c ρ (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU)]
  exact dirichletCompletedL2Map_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim f g

/-- The supported Dirichlet distribution has jointly Gaussian global test evaluations. -/
theorem dirichletDistribution_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    : IsGaussianProcess (fun f : TestFn => fun ω => dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f) P := by
  /- Every jointly indexed collection of completed disk restrictions remains Gaussian. -/
  have dirichletCompletedL2Map_isGaussianProcess :
      IsGaussianProcess (fun u : Lp ℝ 2 (volume.restrict (ball c ρ)) =>
        ⇑(dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU u)) P := by
    let _ := hX.1
    exact isGaussianProcess_of_mem_gaussianHilbertSpan
      (poissonTestFamilyL2_isGaussianProcess P X Xc hX hc c R ρ ε (by linarith) hρ hε V hV hlim) _
      (dirichletCompletedL2Map_mem_gaussianHilbertSpan P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim)
  exact completedDiskDistribution_isGaussianProcess P c ρ (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU)
    ((dirichletCompletedL2Map_isGaussianProcess).comp_right (diskTestRestrictionL2 c ρ))

/-- Every actual supported Dirichlet test evaluation belongs to random L². -/
theorem dirichletDistribution_apply_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ : ℝ) (hR : 0 < R) (V : Ω → ℂ → ℝ)
    (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (f : TestFn) : MemLp (fun ω => dirichletDistribution P X Xc hX hc c R ρ hR V hV hU ω f) 2 P :=
  completedDiskDistribution_apply_memLp P c ρ (dirichletCompletedL2Map P X Xc hX hc c R ρ hR V hV hU) f

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.InnerProductSpace _root_.NNReal Topology lp

/-!
# Common events for harmonic and finite Markov identities

Compact smooth test spaces are second-countable in their derivative topology,
and the disk interior test space is separable. Testwise harmonic agreement thus
holds on one event for every interior test. The literal finite complementary
distribution gives simultaneous decomposition and restoration, measurable
centered L² evaluations, and harmonic identification on separated disks.
-/

/-- Bounded continuous functions which vanish off a fixed compact set. -/
def compactSupportedBCF (F : Type*) [NormedAddCommGroup F] (K : Compacts ℂ) : Set (ℂ →ᵇ F) :=
  {f | EqOn f 0 (K : Set ℂ)ᶜ}

/-- Restriction to the compact support preserves the uniform metric exactly. -/
theorem isometry_compactSupportedBCF_restriction (F : Type*) [NormedAddCommGroup F] (K : Compacts ℂ) :
    Isometry (fun f : compactSupportedBCF F K => f.1.domRestrict (K : Set ℂ)) := by
  apply Isometry.of_dist_eq
  intro f g
  change dist (f.1.domRestrict K) (g.1.domRestrict K) = dist f.1 g.1
  rw [dist_eq_norm,dist_eq_norm]
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro z
    exact (f.1-g.1).norm_coe_le_norm _
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro z
    by_cases hz : z ∈ K
    · exact (f.1.domRestrict K-g.1.domRestrict K).norm_coe_le_norm ⟨z,hz⟩
    · change ‖f.1 z-g.1 z‖ ≤ _
      rw [f.2 hz,g.2 hz,Pi.zero_apply,sub_self,norm_zero]
      positivity

/-- Uniformly supported bounded continuous functions form a second-countable space. -/
theorem secondCountable_compactSupportedBCF (F : Type*) [NormedAddCommGroup F]
    [SecondCountableTopology F] (K : Compacts ℂ) : SecondCountableTopology (compactSupportedBCF F K) := by
  let _ : CompactSpace K := inferInstance
  let _ : SecondCountableTopology ((K : Set ℂ) →ᵇ F) :=
    (ContinuousMap.isometryEquivBoundedOfCompact K F).symm.isometry.isEmbedding.secondCountableTopology
  exact (isometry_compactSupportedBCF_restriction F K).isEmbedding.secondCountableTopology

/-- Each smooth compact-support jet lies in the corresponding supported bounded function space. -/
def compactTestStructureMap (K : Compacts ℂ) (i : ℕ) :
    𝓓_{K}(ℂ,ℝ) → compactSupportedBCF (ℂ [×i]→L[ℝ] ℝ) K := fun f =>
  ⟨ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i f,by
    intro z hz
    change ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i f z = 0
    rw [ContDiffMapSupportedIn.structureMapLM_top_apply]
    exact f.iteratedFDeriv_zero_on_compl hz⟩

/-- Using supported jet codomains leaves the induced compact-test topology unchanged. -/
theorem compactTestStructureMap_induced (K : Compacts ℂ) (i : ℕ) :
    TopologicalSpace.induced (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i) inferInstance =
    TopologicalSpace.induced (compactTestStructureMap K i) inferInstance := by
  change TopologicalSpace.induced _ _ = TopologicalSpace.induced (compactTestStructureMap K i)
    (TopologicalSpace.induced Subtype.val inferInstance)
  rw [induced_compose]
  rfl

/-- Smooth tests supported in any fixed compact set form a second-countable space. -/
theorem secondCountable_compactTestSpace (K : Compacts ℂ) : SecondCountableTopology 𝓓_{K}(ℂ,ℝ) := by
  apply secondCountableTopology_iInf
  intro i
  rw [compactTestStructureMap_induced]
  let _ : FiniteDimensional ℝ (ℂ [×i]→L[ℝ] ℝ) := FiniteDimensional.of_injective
    ContinuousMultilinearMap.toMultilinearMapLinear ContinuousMultilinearMap.toMultilinearMap_injective
  let _ : SecondCountableTopology (compactSupportedBCF (ℂ [×i]→L[ℝ] ℝ) K) :=
    secondCountable_compactSupportedBCF _ K
  exact secondCountableTopology_induced _ _ _

/-- The open target disk as an open subset of the plane. -/
def diskTestOpen (c : ℂ) (ρ : ℝ) : Opens ℂ := ⟨ball c ρ,isOpen_ball⟩

/-- Smooth tests with compact support strictly inside a disk. -/
abbrev InteriorDiskTest (c : ℂ) (ρ : ℝ) := TestFunction (diskTestOpen c ρ) ℝ ⊤

/-- Every compact interior test is contained in some compact disk of a countable exhaustion. -/
theorem exists_compact_disk_exhaustion_for_test (c : ℂ) (ρ : ℝ)
    (d : ℕ → ℝ) (hcover : ∀ r, r < ρ → ∃ j, r < d j) (f : InteriorDiskTest c ρ) :
    ∃ j, tsupport f ⊆ closedBall c (d j) := by
  by_cases hs : (tsupport f).Nonempty
  · obtain ⟨z,hz,hmax⟩ := f.hasCompactSupport.exists_isMaxOn hs
      ((continuous_id.sub continuous_const).norm.continuousOn)
    obtain ⟨j,hj⟩ := hcover ‖z-c‖ (mem_ball_iff_norm.mp (f.tsupport_subset hz))
    refine ⟨j,fun w hw => mem_closedBall_iff_norm.mpr ((hmax hw).trans hj.le)⟩
  · exact ⟨0,fun z hz => (hs ⟨z,hz⟩).elim⟩

/-- The smooth interior test space is separable in its actual inductive-limit topology. -/
theorem separableSpace_interiorDiskTest (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    SeparableSpace (InteriorDiskTest c ρ) := by
  obtain ⟨d,b,hdb,hcover⟩ := exists_poisson_inner_disk_exhaustion ρ hρ
  let K (j : ℕ) : Compacts ℂ := ⟨closedBall c (d j),isCompact_closedBall c _⟩
  have hK j : (K j : Set ℂ) ⊆ diskTestOpen c ρ :=
    closedBall_subset_ball ((hdb j).2.1.trans (hdb j).2.2)
  let e j : 𝓓_{K j}(ℂ,ℝ) →L[ℝ] InteriorDiskTest c ρ := TestFunction.ofSupportedInCLM ℝ (hK j)
  have hsep j : IsSeparable (Set.range (e j)) := by
    let _ : SecondCountableTopology 𝓓_{K j}(ℂ,ℝ) := secondCountable_compactTestSpace _
    simpa only [Set.image_univ] using (IsSeparable.of_separableSpace Set.univ).image (e j).continuous
  have h := IsSeparable.iUnion hsep
  conv at h => rhs; equals Set.univ =>
    apply eq_univ_of_forall
    intro f
    obtain ⟨j,hf⟩ := exists_compact_disk_exhaustion_for_test c ρ d hcover f
    exact mem_iUnion.mpr ⟨j,⟨ContDiffMapSupportedIn.of_support_subset f.contDiff (subset_tsupport f |>.trans hf),by rfl⟩⟩
  exact isSeparable_univ_iff.mp h

/-- Inclusion of the interior test space into global tests is continuous and linear. -/
def interiorDiskTestToGlobalCLM (c : ℂ) (ρ : ℝ) : InteriorDiskTest c ρ →L[ℝ] TestFn :=
  TestFunction.monoCLM ℝ

/-- The continuous inclusion preserves every test value. -/
theorem interiorDiskTestToGlobalCLM_apply (c : ℂ) (ρ : ℝ) (f : InteriorDiskTest c ρ) (z : ℂ) :
    interiorDiskTestToGlobalCLM c ρ f z = f z := by
  change TestFunction.monoCLM ℝ f z = _
  simp

/-- Every global interior test is the inclusion of an actual disk test. -/
theorem exists_interiorDiskTest_of_global (c : ℂ) (ρ : ℝ) (f : TestFn)
    (hf : tsupport f ⊆ ball c ρ) : ∃ g : InteriorDiskTest c ρ, interiorDiskTestToGlobalCLM c ρ g = f := by
  refine ⟨⟨f,f.contDiff,f.hasCompactSupport,hf⟩,?_⟩
  ext z
  rw [interiorDiskTestToGlobalCLM_apply]
  rfl

/-- Integration of a smooth compactly supported test against area measure. -/
def testAreaIntegralCLM : TestFn →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume (fun _ : ℂ => (1 : ℝ))

/-- The continuous mass functional is the literal area integral. -/
theorem testAreaIntegralCLM_apply (f : TestFn) : testAreaIntegralCLM f = ∫ z : ℂ, f z := by
  rw [testAreaIntegralCLM,TestFunction.integralAgainstBilinCLM_eq_integral
    (continuous_const.continuousOn.locallyIntegrableOn MeasurableSet.univ)]
  simp

/-- View a distribution as its continuous linear test functional. -/
def distributionToTestCLM (D : Distr) : TestFn →L[ℝ] ℝ :=
  (UniformConvergenceCLM.ofFun (F := ℝ) (σ := RingHom.id ℝ) {S : Set TestFn | IsCompact S}).symm D

/-- Reinterpretation preserves every distribution evaluation. -/
theorem distributionToTestCLM_apply (D : Distr) (f : TestFn) : distributionToTestCLM D f = D f := rfl

/-- The exterior-pinned field as an actual samplewise continuous test functional. -/
def exteriorPinnedDistributionCLM {Ω : Type*}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (_hR : 0 < R) (ω : Ω) : TestFn →L[ℝ] ℝ :=
  distributionToTestCLM (X ω)-Xc ω 0 (-Real.log R) • testAreaIntegralCLM

/-- Exterior pinning gives a distribution on the original sample space. -/
def exteriorPinnedDistribution {Ω : Type*}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (hR : 0 < R) : Ω → Distr :=
  exteriorPinnedDistributionCLM X Xc R hR

/-- Pinned distribution evaluation agrees with the literal pinned evaluation
`DOZZ.exteriorPinnedEvaluation`. -/
theorem exteriorPinnedDistribution_apply {Ω : Type*}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (hR : 0 < R) (ω : Ω) (f : TestFn) :
    exteriorPinnedDistribution X Xc R hR ω f = exteriorPinnedEvaluation X Xc R hR ω f := by
  change X ω f-Xc ω 0 (-Real.log R)*testAreaIntegralCLM f = _
  rw [testAreaIntegralCLM_apply]
  rfl

/-- The harmonic sample integral as a continuous functional on the disk's interior test space. -/
def interiorHarmonicIntegralCLM (c : ℂ) (ρ : ℝ) (v : ℂ → ℝ) : InteriorDiskTest c ρ →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) volume v

/-- A samplewise continuous residual functional on the actual interior test space. -/
def interiorMarkovResidualCLM {Ω : Type*} (c : ℂ) (ρ : ℝ)
    (Y D : Ω → Distr) (V : Ω → ℂ → ℝ) (ω : Ω) : InteriorDiskTest c ρ →L[ℝ] ℝ :=
  ((distributionToTestCLM (Y ω)-distributionToTestCLM (D ω)).comp (interiorDiskTestToGlobalCLM c ρ))-
    interiorHarmonicIntegralCLM c ρ (V ω)

/-- On continuous samples the residual functional has the literal integral formula. -/
theorem interiorMarkovResidualCLM_apply {Ω : Type*} (c : ℂ) (ρ : ℝ)
    (Y D : Ω → Distr) (V : Ω → ℂ → ℝ) (ω : Ω)
    (hV : ContinuousOn (V ω) (ball c ρ)) (f : InteriorDiskTest c ρ) :
    interiorMarkovResidualCLM c ρ Y D V ω f =
      Y ω (interiorDiskTestToGlobalCLM c ρ f)-D ω (interiorDiskTestToGlobalCLM c ρ f)-
        (∫ z : ℂ, interiorDiskTestToGlobalCLM c ρ f z*V ω z) := by
  change Y ω (interiorDiskTestToGlobalCLM c ρ f)-D ω (interiorDiskTestToGlobalCLM c ρ f)-
    interiorHarmonicIntegralCLM c ρ (V ω) f = _
  rw [show interiorHarmonicIntegralCLM c ρ (V ω) f = ∫ z : ℂ, f z*(V ω) z by
      rw [interiorHarmonicIntegralCLM,TestFunction.integralAgainstBilinCLM_eq_integral
        (hV.locallyIntegrableOn measurableSet_ball)]
      rfl]
  simp_rw [interiorDiskTestToGlobalCLM_apply]

/-- Testwise interior harmonic agreement holds for all interior tests on one event. -/
theorem ae_all_interior_harmonic_test_agreement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (Y D : Ω → Distr) (V : Ω → ℂ → ℝ)
    (hV : ∀ᵐ ω ∂P, ContinuousOn (V ω) (ball c ρ))
    (hagree : ∀ f : TestFn, tsupport f ⊆ ball c ρ →
      (fun ω => Y ω f-D ω f) =ᵐ[P] fun ω => ∫ z : ℂ, f z*V ω z) :
    ∀ᵐ ω ∂P, ∀ f : TestFn, tsupport f ⊆ ball c ρ → Y ω f-D ω f = ∫ z : ℂ, f z*V ω z := by
  let _ : SeparableSpace (InteriorDiskTest c ρ) := separableSpace_interiorDiskTest c ρ hρ
  have hz := ae_forall_continuous_eq_zero P (fun ω f => interiorMarkovResidualCLM c ρ Y D V ω f)
    (fun ω => (interiorMarkovResidualCLM c ρ Y D V ω).continuous) (by
      intro f
      filter_upwards [hV,hagree _
        (by
            exact funext (interiorDiskTestToGlobalCLM_apply c ρ f) ▸ f.tsupport_subset)] with ω hVω hfω
      rw [interiorMarkovResidualCLM_apply c ρ Y D V ω hVω f,hfω,sub_self]
      rfl)
  filter_upwards [hV,hz] with ω hVω hω
  intro f hf
  obtain ⟨g,hg⟩ := exists_interiorDiskTest_of_global c ρ f hf
  have hh := hω g
  rw [interiorMarkovResidualCLM_apply c ρ Y D V ω hVω g,hg] at hh
  exact sub_eq_zero.mp hh

/-- The actual pinned complement agrees with its harmonic family for every interior test on one event. -/
theorem ae_dirichletDistribution_interior_harmonic_agreement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVc : ∀ᵐ ω ∂P, ContinuousOn (V ω) (ball c ρ)) :
    ∀ᵐ ω ∂P, ∀ f : TestFn, tsupport f ⊆ ball c ρ →
      exteriorPinnedEvaluation X Xc R (by linarith) ω f-dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f = ∫ z : ℂ, f z*V ω z := by
  have h := ae_all_interior_harmonic_test_agreement P c ρ hρ
    (exteriorPinnedDistribution X Xc R (by linarith)) (dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU) V hVc
    (fun f hf => by
      /- The supported distribution retains the literal residual formula on every interior test. -/
      have dirichletDistribution_interior_apply_ae_eq :
          (fun ω => dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f) =ᵐ[P]
            fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω f-(∫ z, f z*V ω z) := by
        have dirichletResidualL2_ae_eq (hR : 0 < R) (V : Ω → ℂ → ℝ)
            (hm : Measurable (fun p : Ω × ℂ => V p.1 p.2)) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
            (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ)) (f : TestFn)
            (hf : tsupport f ⊆ ball c ρ) :
            dirichletResidualL2 P X Xc hX hc c R ρ hR V hV f =ᵐ[P]
              fun ω => exteriorPinnedEvaluation X Xc R hR ω f-(∫ z, f z*V ω z) := by
          let _ := hX.1
          filter_upwards [Lp.coeFn_sub (exteriorPinnedTestL2 P X Xc hX hc R hR f)
            _,exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f,
            poissonTestIntegralL2_ae_eq P c ρ V hm hV hU f hf] with ω hs hy hh
          rw [dirichletResidualL2,hs,Pi.sub_apply,hy,hh]
        have h := dirichletDistribution_apply_ae_eq P X Xc hX hc c R ρ (by linarith) V hV hU f
        rw [dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim f hf] at h
        exact h.trans (dirichletResidualL2_ae_eq (by linarith) V hm hV hU f hf)
      filter_upwards [dirichletDistribution_interior_apply_ae_eq] with ω hω
      rw [exteriorPinnedDistribution_apply,hω]
      ring)
  simpa [exteriorPinnedDistribution_apply] using h

/-- The finite global complementary field as a continuous samplewise test functional. -/
def finiteMarkovComplementCLM {Ω : Type*} {n : ℕ}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (D : Fin n → Ω → Distr) (ω : Ω) : TestFn →L[ℝ] ℝ :=
  exteriorPinnedDistributionCLM X Xc R hR ω-∑ i, distributionToTestCLM (D i ω)

/-- The finite complementary field as a distribution on the original sample space. -/
def finiteMarkovComplement {Ω : Type*} {n : ℕ}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (D : Fin n → Ω → Distr) : Ω → Distr := finiteMarkovComplementCLM X Xc R hR D

/-- Complementary evaluation retains its literal finite sum. -/
theorem finiteMarkovComplement_apply {Ω : Type*} {n : ℕ}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (D : Fin n → Ω → Distr) (ω : Ω) (f : TestFn) :
    finiteMarkovComplement X Xc R hR D ω f = exteriorPinnedEvaluation X Xc R hR ω f-∑ i, D i ω f := by
  change exteriorPinnedDistributionCLM X Xc R hR ω f-(∑ i, distributionToTestCLM (D i ω)) f = _
  rw [sum_apply]
  exact congrArg (·-∑ i, D i ω f) (exteriorPinnedDistribution_apply X Xc R hR ω f)

/-- Exterior-pinned finite decomposition holds simultaneously for every sample and every test. -/
theorem finiteMarkovComplement_decomposition {Ω : Type*} {n : ℕ}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (D : Fin n → Ω → Distr) (ω : Ω) (f : TestFn) :
    exteriorPinnedEvaluation X Xc R hR ω f = (∑ i, D i ω f)+finiteMarkovComplement X Xc R hR D ω f := by
  rw [finiteMarkovComplement_apply]
  ring

/-- Equator restoration of the finite decomposition holds for every test on one event. -/
theorem ae_finiteMarkovComplement_restoration {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (D : Fin n → Ω → Distr) :
    ∀ᵐ ω ∂P, ∀ f : TestFn, X ω f = (∑ i, D i ω f)+finiteMarkovComplement X Xc R hR D ω f-
      equatorRestorationScalar Xc R hR ω*(∫ z : ℂ, f z) := by
  filter_upwards [equatorRestorationScalar_ae_eq_neg_circle X Xc hc R hR] with ω hω
  intro f
  rw [finiteMarkovComplement_apply,hω]
  unfold exteriorPinnedEvaluation
  ring

/-- Centered Dirichlet distributions give a centered global complement. -/
theorem finiteMarkovComplement_apply_integral_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R)
    (D : Fin n → Ω → Distr) (hD : ∀ i (f : TestFn), MemLp (D i · f) 2 P)
    (hmean : ∀ i (f : TestFn), (∫ ω, D i ω f ∂P) = 0) (f : TestFn) :
    (∫ ω, finiteMarkovComplement X Xc R hR D ω f ∂P) = 0 := by
  let _ := hX.1
  simp_rw [finiteMarkovComplement_apply]
  rw [integral_sub ((exteriorPinnedEvaluation_memLp X Xc hX hc R hR f).integrable (by norm_num))
    ((memLp_finsetSum Finset.univ (fun i _ => hD i f)).integrable (by norm_num)),
    exteriorPinnedEvaluation_integral_zero P X Xc hX hc R hR,
    integral_finsetSum Finset.univ (fun i _ => (hD i f).integrable (by norm_num))]
  simp [hmean, Finset.sum_const_zero]

/-- A positive separation margin places each interior disk outside every other closed disk. -/
theorem interior_disk_subset_exterior_closed_disk (c d : ℂ) (ρ δ : ℝ) (hδ : 0 < δ)
    (hsep : 2*ρ+δ ≤ dist c d) : ball c ρ ⊆ (closedBall d ρ)ᶜ := by
  intro z hz hzd
  have hc := mem_ball.mp hz
  have hd := mem_closedBall.mp hzd
  have ht : dist c d ≤ dist z c+dist z d := by
    simpa [dist_comm] using dist_triangle c z d
  linarith

/-- The finite-center separation hypothesis of `DOZZ.exists_exteriorPinned_markov_uniform` implies
the support condition for harmonic assembly. -/
theorem separated_interior_test_support_exterior {n : ℕ} (c : Fin n → ℂ) (ρ δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → 2*ρ+δ ≤ dist (c i) (c j))
    (i j : Fin n) (hji : j ≠ i) (f : TestFn) (hf : tsupport f ⊆ ball (c i) ρ) :
    tsupport f ⊆ (closedBall (c j) ρ)ᶜ :=
  hf.trans (interior_disk_subset_exterior_closed_disk _ _ ρ δ hδ (hsep i j hji.symm))

end DOZZ.Proofs
