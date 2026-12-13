/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.CircleAverage
public import DOZZ.GMC.CircleAverageLimits
public import DOZZ.GMC.EquatorGFFFiniteFDD
public import DOZZ.GFFStructure.PoissonL2
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.GMC.Moments.CircleScaleWick
public import DOZZ.GMC.Moments.ChaosLawFDD
public import DOZZ.GMC.Moments.ChaosLawFDDLimit
public import DOZZ.GMC.Moments.ReferenceFinite
import DOZZ.GMC.Construction.RegularizedGMCExpectedMeasure
import DOZZ.GMC.Construction.GMCMeasurableVersion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite joint laws of the field and arbitrary circle-average regularizations. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

private lemma equatorGFF_centeredJointlyGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {k m : ℕ} (f : Fin k → TestFn) (z : Fin m → ℂ) (r : Fin m → ℝ) :
    IsCenteredJointlyGaussian P (fun ω (i : Fin k ⊕ Fin m) =>
      Sum.elim (fun i => X ω (f i)) (fun j => Xc ω (z j) (r j)) i) := by
  let q : Fin k ⊕ Fin m → (ℂ × ℝ) ⊕ TestFn := Sum.elim (fun i => Sum.inr (f i)) (fun j => Sum.inl (z j, r j))
  have hproc : IsGaussianProcess (fun i : Fin k ⊕ Fin m => fun ω =>
      Sum.elim (fun i => X ω (f i)) (fun j => Xc ω (z j) (r j)) i) P := by
    convert (circleAverage_tests_isGaussianProcess X Xc hX hXc).comp_right q using 1
    funext i ω; cases i <;> rfl
  refine centeredJointlyGaussian_of_isGaussianProcess P _ hproc fun i => ?_
  cases i with
  | inl i => exact equatorGFF_test_integral X hX (f i)
  | inr j => exact (circleAverage_isGaussianProcess P X Xc hX hXc).2 (z j) (r j)

private lemma equatorGFF_test_gaussianCov {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (g h : TestFn) :
    gaussianCovariance P (fun ω => X ω g) (fun ω => X ω h) = gffCov g h := by
  rw [← equatorGFF_test_covariance X hX g h, ProbabilityTheory.covariance,
    equatorGFF_test_integral X hX g, equatorGFF_test_integral X hX h]
  simp [gaussianCovariance]

private lemma gaussianCov_comm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ℝ) : gaussianCovariance P A B = gaussianCovariance P B A :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

private lemma equatorGFF_test_circle_fdd_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Xc' : Ω' → ℂ → ℝ → ℝ) (hXc' : IsCircleAverage P' X' Xc')
    {k m : ℕ} (f : Fin k → TestFn) (z : Fin m → ℂ) (r : Fin m → ℝ) :
    Measure.map (fun ω => (fun i => X ω (f i), fun j => Xc ω (z j) (r j))) P =
      Measure.map (fun ω => (fun i => X' ω (f i), fun j => Xc' ω (z j) (r j))) P' := by
  classical
  let U : Ω → Fin k ⊕ Fin m → ℝ := fun ω => Sum.elim (fun i => X ω (f i)) (fun j => Xc ω (z j) (r j))
  let U' : Ω' → Fin k ⊕ Fin m → ℝ := fun ω => Sum.elim (fun i => X' ω (f i)) (fun j => Xc' ω (z j) (r j))
  have hUX := equatorGFF_centeredJointlyGaussian P X hX Xc hXc f z r
  have hUY := equatorGFF_centeredJointlyGaussian P' X' hX' Xc' hXc' f z r
  have hcov : ∀ i j, gaussianCovariance P (fun ω => U ω i) (fun ω => U ω j) =
      gaussianCovariance P' (fun ω => U' ω i) (fun ω => U' ω j) := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact (equatorGFF_test_gaussianCov P X hX (f i) (f j)).trans
          (equatorGFF_test_gaussianCov P' X' hX' (f i) (f j)).symm
      | inr j =>
        exact (isCircleAverage_cross_covariance P X hX Xc hXc (z j) (r j) (f i)).trans
          (isCircleAverage_cross_covariance P' X' hX' Xc' hXc' (z j) (r j) (f i)).symm
    | inr i =>
      cases j with
      | inl j =>
        rw [gaussianCov_comm P, gaussianCov_comm P']
        exact (isCircleAverage_cross_covariance P X hX Xc hXc (z i) (r i) (f j)).trans
          (isCircleAverage_cross_covariance P' X' hX' Xc' hXc' (z i) (r i) (f j)).symm
      | inr j =>
        exact (isCircleAverage_covariance P X hX Xc hXc (z i) (z j) (r i) (r j)).trans
          (isCircleAverage_covariance P' X' hX' Xc' hXc' (z i) (z j) (r i) (r j)).symm
  let π : (Fin k ⊕ Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun w => (fun i => w (.inl i), fun j => w (.inr j))
  have hπ : Measurable π := (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  rw [show (fun ω => (fun i => X ω (f i), fun j => Xc ω (z j) (r j))) = π ∘ U from rfl,
    show (fun ω => (fun i => X' ω (f i), fun j => Xc' ω (z j) (r j))) = π ∘ U' from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (AEMeasurable.of_eval hUX.2.1),
    ← AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable (AEMeasurable.of_eval hUY.2.1),
    map_eq_of_centeredJointlyGaussian_of_covariance_eq P P' U U' hUX hUY hcov]

private lemma regularizedGMC_test_integral_eq_wick
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (f : BoundedContinuousFunction ℂ ℝ) (ω : Ω) :
    (∫ x, f x ∂regularizedGMC P Xc γ r ω) =
      ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
        gaussianVariance P (fun ω' => Xc ω' x r)) ∂gmcReferenceMeasure := by
  have hV : Measurable (fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    convert @circleAverage_variance_measurable Ω _ P hX.1 Xc hXc.1 r using 1
    funext x; simp [gaussianVariance, gaussianCovariance, pow_two]
  have hf : Measurable (fun x : ℂ => Xc ω x r) := (hXc.1 r).comp (measurable_const.prodMk measurable_id)
  have hnp : Measurable (fun x : ℂ => normPlus x) := measurable_const.max measurable_norm
  have hD : Measurable (fun x : ℂ => ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 *
      ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))) := by fun_prop
  have hG : Measurable (fun x : ℂ => ENNReal.ofReal (normPlus x ^ (-4 : ℝ))) := by fun_prop
  rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    gmcReferenceMeasure, integral_withDensity_eq_integral_toReal_smul hG (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hnp0 : 0 ≤ normPlus x ^ (-4 : ℝ) := (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).le
  simp only [smul_eq_mul, gaussianVariance, gaussianCovariance, pow_two]
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hnp0), ENNReal.toReal_ofReal hnp0]; ring

private lemma ae_integrable_bcf_wick {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : FiniteMeasure ℂ)
    (F : Ω → ℂ → ℝ) (hF : Measurable (fun p : Ω × ℂ => F p.1 p.2))
    (variance : ℂ → ℝ≥0) (hvar : Measurable variance)
    (hlaw : ∀ x, HasLaw (fun ω => F ω x) (gaussianReal 0 (variance x)) P)
    (γ : ℝ) (f : BoundedContinuousFunction ℂ ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun x => (ν.mass : ℝ) * f x *
      Real.exp (γ * F ω x - γ ^ 2 / 2 * (variance x : ℝ))) (ν.normalize : Measure ℂ) :=
  (ae_integrable_weighted_wick_sections (ν.normalize : Measure ℂ) F variance
    (fun _ => (ν.mass : ℝ) * ‖f‖) γ hF hvar measurable_const hlaw (fun _ => by positivity)
    (integrable_const _)).mono fun ω hω =>
    hω.mono' (by
      have hFx : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
      have hf : Measurable f := f.continuous.measurable
      exact (by fun_prop : Measurable fun x => (ν.mass : ℝ) * f x *
        Real.exp (γ * F ω x - γ ^ 2 / 2 * (variance x : ℝ))).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (NNReal.coe_nonneg _))
          (Real.exp_pos _).le)

private lemma equatorGFF_regularized_test_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Xc' : Ω' → ℂ → ℝ → ℝ) (hXc' : IsCircleAverage P' X' Xc')
    {k m : ℕ} (tests : Fin k → TestFn) (f : Fin m → BoundedContinuousFunction ℂ ℝ) (γ r : ℝ) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => ∫ x, f j x ∂regularizedGMC P Xc γ r ω)) P =
    Measure.map (fun ω => (fun i => X' ω (tests i), fun j => ∫ x, f j x ∂regularizedGMC P' Xc' γ r ω)) P' := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure P' := hX'.1
  let ν : FiniteMeasure ℂ := ⟨gmcReferenceMeasure, ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩⟩
  let variance : ℂ → ℝ≥0 := fun x => (gaussianVariance P (fun ω => Xc ω x r)).toNNReal
  have hvar : Measurable variance := measurable_real_toNNReal.comp (@circleAverage_variance_measurable Ω _ P hX.1 Xc hXc.1 r)
  have hvar_eq : ∀ x, gaussianVariance P (fun ω => Xc ω x r) = gaussianVariance P' (fun ω => Xc' ω x r) := fun x => by
    simpa [gaussianVariance] using (isCircleAverage_covariance P X hX Xc hXc x x r r).trans
      (isCircleAverage_covariance P' X' hX' Xc' hXc' x x r r).symm
  have hvar_r : ∀ x, (variance x : ℝ) = gaussianVariance P (fun ω => Xc ω x r) := fun x =>
    Real.coe_toNNReal _ (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc x r).2
  let z : Fin m → ℂ → ℝ → ℝ := fun j x t => (ν.mass : ℝ) * f j x * Real.exp (γ * t - γ ^ 2 / 2 * (variance x : ℝ))
  have hlaw := (chaosLawFDD_of_integrable (ν.normalize : Measure ℂ) (fun ω x => Xc ω x r) (fun ω x => Xc' ω x r)
    (fun ω i => X ω (tests i)) (fun ω i => X' ω (tests i)) z
    (measurable_pi_iff.2 fun i => (hX.2 (tests i)).1) (measurable_pi_iff.2 fun i => (hX'.2 (tests i)).1)
    (hXc.1 r) (hXc'.1 r) (fun j => by have := (f j).continuous.measurable; dsimp [z]; fun_prop)
    (fun j => ae_integrable_bcf_wick P ν _ (hXc.1 r) variance hvar
      (fun x => (circleAverage_gaussian_law_and_variance_nonneg P X hX Xc hXc x r).1) γ (f j))
    (fun j => ae_integrable_bcf_wick P' ν _ (hXc'.1 r) variance hvar
      (fun x => by simpa [variance, hvar_eq x] using
        (circleAverage_gaussian_law_and_variance_nonneg P' X' hX' Xc' hXc' x r).1) γ (f j))
    (fun s xs => equatorGFF_test_circle_fdd_law P X hX P' X' hX' Xc hXc Xc' hXc' tests xs (fun _ => r)) 0).1
  have hscale : ∀ (g : ℂ → ℝ) (j : Fin m),
      (∫ x, f j x * g x ∂gmcReferenceMeasure) = ∫ x, (ν.mass : ℝ) * f j x * g x ∂(ν.normalize : Measure ℂ) := fun g j => by
    have hm : gmcReferenceMeasure = (ν.mass : ℝ≥0) • (ν.normalize : Measure ℂ) :=
      congrArg (fun μ : FiniteMeasure ℂ => (μ : Measure ℂ)) ν.self_eq_mass_smul_normalize
    rw [hm, integral_smul_nnreal_measure]; change (ν.mass : ℝ) * _ = _
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
  convert hlaw using 2 <;> funext ω <;> refine Prod.ext rfl (funext fun j => ?_)
  · dsimp only
    rw [regularizedGMC_test_integral_eq_wick P X hX Xc hXc γ r (f j) ω, hscale]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [z, hvar_r x])
  · dsimp only
    rw [regularizedGMC_test_integral_eq_wick P' X' hX' Xc' hXc' γ r (f j) ω, hscale]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [z, hvar_r x, hvar_eq x])

private lemma regularizedGMC_test_integral_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) P := by
  have hμ := regularizedGMC_measurable P X hX Xc hXc γ r
  have hp : Measurable (fun ω => (∫⁻ x, (f.nnrealPart x : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω).toReal -
      (∫⁻ x, ((-f).nnrealPart x : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω).toReal) :=
    (((Measure.measurable_lintegral (BoundedContinuousFunction.measurable_coe_ennreal_comp f.nnrealPart)).comp hμ).ennreal_toReal).sub
      (((Measure.measurable_lintegral (BoundedContinuousFunction.measurable_coe_ennreal_comp (-f).nnrealPart)).comp hμ).ennreal_toReal)
  refine hp.aemeasurable.congr ((regularizedGMC_finite_ae P X hX Xc hXc γ r).mono fun ω hfin => ?_)
  dsimp only
  rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub (μ := regularizedGMC P Xc γ r ω) f,
    ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f.nnrealPart,
    ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral (-f).nnrealPart]

theorem gmc_test_integral_aemeasurable_of_IsGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  rcases hM.2 with ⟨Xc, hXc, hconv⟩
  exact (hconv f).aemeasurable fun r => regularizedGMC_test_integral_ae P X hX Xc hXc γ r f

private lemma tendstoInMeasure_const_self {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : Ω → ℝ) : TendstoInMeasure P (fun (_ : ℕ) => g) atTop g :=
  tendstoInMeasure_iff_norm.2 fun ε hε => by simp [not_le_of_gt hε]

private lemma pair_map_eq_of_tendstoInMeasure
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {k m : ℕ}
    (V : Ω → Fin k → ℝ) (V' : Ω' → Fin k → ℝ)
    (F : ℕ → Ω → Fin m → ℝ) (F' : ℕ → Ω' → Fin m → ℝ)
    (L : Ω → Fin m → ℝ) (L' : Ω' → Fin m → ℝ)
    (hV : Measurable V) (hV' : Measurable V')
    (hF : ∀ n j, AEMeasurable (fun ω => F n ω j) P) (hF' : ∀ n j, AEMeasurable (fun ω => F' n ω j) P')
    (hL : ∀ j, AEMeasurable (fun ω => L ω j) P) (hL' : ∀ j, AEMeasurable (fun ω => L' ω j) P')
    (hlaw : ∀ n, Measure.map (fun ω => (V ω, F n ω)) P = Measure.map (fun ω => (V' ω, F' n ω)) P')
    (hc : ∀ j, TendstoInMeasure P (fun n ω => F n ω j) atTop (fun ω => L ω j))
    (hc' : ∀ j, TendstoInMeasure P' (fun n ω => F' n ω j) atTop (fun ω => L' ω j)) :
    Measure.map (fun ω => (V ω, L ω)) P = Measure.map (fun ω => (V' ω, L' ω)) P' := by
  let pack : (Fin k → ℝ) × (Fin m → ℝ) → Fin k ⊕ Fin m → ℝ := fun q => Sum.elim q.1 q.2
  let unpack : (Fin k ⊕ Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ) := fun q => (fun i => q (.inl i), fun j => q (.inr j))
  have hpack : Measurable pack := measurable_pi_iff.2 fun i => by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hunpack : Measurable unpack := (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hpairF : ∀ n, AEMeasurable (fun ω => (V ω, F n ω)) P := fun n => hV.aemeasurable.prodMk (AEMeasurable.of_eval (hF n))
  have hpairF' : ∀ n, AEMeasurable (fun ω => (V' ω, F' n ω)) P' := fun n => hV'.aemeasurable.prodMk (AEMeasurable.of_eval (hF' n))
  have hpairL : AEMeasurable (fun ω => (V ω, L ω)) P := hV.aemeasurable.prodMk (AEMeasurable.of_eval hL)
  have hpairL' : AEMeasurable (fun ω => (V' ω, L' ω)) P' := hV'.aemeasurable.prodMk (AEMeasurable.of_eval hL')
  have hUlaw : Measure.map (pack ∘ fun ω => (V ω, L ω)) P = Measure.map (pack ∘ fun ω => (V' ω, L' ω)) P' :=
    map_eq_of_seq_map_eq_of_tendstoInMeasure
      (fun n => pack ∘ fun ω => (V ω, F n ω)) (fun n => pack ∘ fun ω => (V' ω, F' n ω)) _ _
      (fun n => hpack.aemeasurable.comp_aemeasurable (hpairF n))
      (fun n => hpack.aemeasurable.comp_aemeasurable (hpairF' n))
      (hpack.aemeasurable.comp_aemeasurable hpairL) (hpack.aemeasurable.comp_aemeasurable hpairL')
      (fun n => by
        rw [← AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hpairF n),
          ← AEMeasurable.map_map_of_aemeasurable hpack.aemeasurable (hpairF' n), hlaw n])
      (tendstoInMeasure_pi_finite P _ _ fun i => by
        cases i with | inl i => exact tendstoInMeasure_const_self P _ | inr j => exact hc j)
      (tendstoInMeasure_pi_finite P' _ _ fun i => by
        cases i with | inl i => exact tendstoInMeasure_const_self P' _ | inr j => exact hc' j)
  have h1 := congrArg (Measure.map unpack) hUlaw
  rw [AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable (hpack.aemeasurable.comp_aemeasurable hpairL),
    AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable (hpack.aemeasurable.comp_aemeasurable hpairL')] at h1
  simpa only [Function.comp_def, unpack, pack, Sum.elim_inl, Sum.elim_inr] using h1

/-- Bounded continuous distance cutoffs increasing to the indicator of an open set. -/
noncomputable def gmcOpenApprox (U : Set ℂ) (hU : IsOpen U) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ := by
  have _ := hU
  classical
  by_cases h : U = Set.univ
  · exact 1
  · exact BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min 1 ((n : ℝ) * Metric.infDist x Uᶜ))
      (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _)))
      1 fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg))]
        exact min_le_left _ _

theorem gmcOpenApprox_integral_tendsto
    (μ : Measure ℂ) [IsFiniteMeasure μ] (U : Set ℂ) (hU : IsOpen U) :
    Tendsto (fun n => ∫ x, gmcOpenApprox U hU n x ∂μ) atTop (𝓝 ((μ U).toReal)) := by
  have hb : ∀ n x, 0 ≤ gmcOpenApprox U hU n x ∧ gmcOpenApprox U hU n x ≤ 1 := fun n x => by
    classical
    by_cases h : U = Set.univ
    · simp [gmcOpenApprox, h]
    · simp only [gmcOpenApprox, h, dite_eq_right, not_false_eq_true]
      exact ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg), min_le_left _ _⟩
  have hpt : ∀ x, Tendsto (fun n => gmcOpenApprox U hU n x) atTop (𝓝 (U.indicator 1 x)) := fun x => by
    classical
    by_cases h : U = Set.univ
    · simp [gmcOpenApprox, h]
    · have hcomp : (Uᶜ : Set ℂ).Nonempty := Set.nonempty_compl.2 h
      by_cases hx : x ∈ U
      · have hd : 0 < Metric.infDist x Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hcomp).1 (by simpa using hx)
        obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
        rw [Set.indicator_of_mem hx, Pi.one_apply]
        refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop N).mono fun n hn => ?_)
        have h1 : 1 ≤ (n : ℝ) * Metric.infDist x Uᶜ := by
          have := mul_lt_mul_of_pos_right (hN.trans_le (Nat.cast_le.2 hn)) hd
          rw [inv_mul_cancel₀ hd.ne'] at this; exact this.le
        simp [gmcOpenApprox, h, min_eq_left h1]
      · rw [Set.indicator_of_notMem hx]
        exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => by
          simp [gmcOpenApprox, h, Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)])
  have hDCT := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : ℂ => (1 : ℝ))
    (fun n => (gmcOpenApprox U hU n).continuous.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hb n x).1]; exact (hb n x).2)
    (ae_of_all _ hpt)
  simpa [integral_indicator_one (μ := μ) hU.measurableSet, Measure.real_def] using hDCT

private lemma gmc_open_mass_toReal_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (U : Set ℂ) (hU : IsOpen U) :
    AEMeasurable (fun ω => (M ω U).toReal) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M hM (gmcOpenApprox U hU n))
    (ae_of_all _ fun ω => @gmcOpenApprox_integral_tendsto (M ω) (hM.1 ω) U hU)

/-! For each finite family of open sets, the joint law of their limiting masses and field
evaluations follows by the distance-cutoff approximation and `IsGMCOf` convergence. -/
theorem equatorGFF_GMC_open_mass_test_vector_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    {k m : ℕ} (tests : Fin k → TestFn) (U : Fin m → Set ℂ)
    (hU : ∀ j, IsOpen (U j)) :
    Measure.map (fun ω => (fun i => X ω (tests i), fun j => M ω (U j))) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => M' ω (U j))) P' := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure P' := hX'.1
  have hV : Measurable (fun ω => fun i => X ω (tests i)) := measurable_pi_iff.2 fun i => (hX.2 (tests i)).1
  have hV' : Measurable (fun ω => fun i => X' ω (tests i)) := measurable_pi_iff.2 fun i => (hX'.2 (tests i)).1
  have htest_law : ∀ f : Fin m → BoundedContinuousFunction ℂ ℝ,
      Measure.map (fun ω => (fun i => X ω (tests i), fun j => ∫ x, f j x ∂M ω)) P =
        Measure.map (fun ω => (fun i => X' ω (tests i), fun j => ∫ x, f j x ∂M' ω)) P' := fun f => by
    rcases hM.2 with ⟨Xc, hXc, hconvX⟩
    rcases hM'.2 with ⟨Xc', hXc', hconvY⟩
    exact pair_map_eq_of_tendstoInMeasure _ _ _ _ _ _ hV hV'
      (fun n j => regularizedGMC_test_integral_ae P X hX Xc hXc γ (n : ℝ) (f j))
      (fun n j => regularizedGMC_test_integral_ae P' X' hX' Xc' hXc' γ (n : ℝ) (f j))
      (fun j => gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M hM (f j))
      (fun j => gmc_test_integral_aemeasurable_of_IsGMCOf P' X' hX' γ M' hM' (f j))
      (fun n => equatorGFF_regularized_test_vector_law P X hX P' X' hX' Xc hXc Xc' hXc' tests f γ (n : ℝ))
      (fun j => (hconvX (f j)).comp tendsto_natCast_atTop_atTop)
      (fun j => (hconvY (f j)).comp tendsto_natCast_atTop_atTop)
  have hrealLaw : Measure.map (fun ω => (fun i => X ω (tests i), fun j => (M ω (U j)).toReal)) P =
      Measure.map (fun ω => (fun i => X' ω (tests i), fun j => (M' ω (U j)).toReal)) P' :=
    pair_map_eq_of_tendstoInMeasure _ _ _ _ _ _ hV hV'
      (fun n j => gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M hM (gmcOpenApprox (U j) (hU j) n))
      (fun n j => gmc_test_integral_aemeasurable_of_IsGMCOf P' X' hX' γ M' hM' (gmcOpenApprox (U j) (hU j) n))
      (fun j => gmc_open_mass_toReal_ae P X hX γ M hM (U j) (hU j))
      (fun j => gmc_open_mass_toReal_ae P' X' hX' γ M' hM' (U j) (hU j))
      (fun n => htest_law fun j => gmcOpenApprox (U j) (hU j) n)
      (fun j => tendstoInMeasure_of_tendsto_ae
        (fun n => (gmc_test_integral_aemeasurable_of_IsGMCOf P X hX γ M hM (gmcOpenApprox (U j) (hU j) n)).aestronglyMeasurable)
        (ae_of_all _ fun ω => @gmcOpenApprox_integral_tendsto (M ω) (hM.1 ω) (U j) (hU j)))
      (fun j => tendstoInMeasure_of_tendsto_ae
        (fun n => (gmc_test_integral_aemeasurable_of_IsGMCOf P' X' hX' γ M' hM' (gmcOpenApprox (U j) (hU j) n)).aestronglyMeasurable)
        (ae_of_all _ fun ω => @gmcOpenApprox_integral_tendsto (M' ω) (hM'.1 ω) (U j) (hU j)))
  let toMass : (Fin k → ℝ) × (Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ≥0∞) := fun q => (q.1, fun j => ENNReal.ofReal (q.2 j))
  have hto : Measurable toMass := by fun_prop
  have h1 := congrArg (Measure.map toMass) hrealLaw
  rw [AEMeasurable.map_map_of_aemeasurable hto.aemeasurable
      (hV.aemeasurable.prodMk (AEMeasurable.of_eval fun j => gmc_open_mass_toReal_ae P X hX γ M hM (U j) (hU j))),
    AEMeasurable.map_map_of_aemeasurable hto.aemeasurable
      (hV'.aemeasurable.prodMk (AEMeasurable.of_eval fun j => gmc_open_mass_toReal_ae P' X' hX' γ M' hM' (U j) (hU j)))] at h1
  convert h1 using 2 <;> funext ω <;> refine Prod.ext rfl (funext fun j => ?_)
  · exact (ENNReal.ofReal_toReal (@measure_ne_top _ _ (M ω) (hM.1 ω) (U j))).symm
  · exact (ENNReal.ofReal_toReal (@measure_ne_top _ _ (M' ω) (hM'.1 ω) (U j))).symm

end DOZZ.Proofs
