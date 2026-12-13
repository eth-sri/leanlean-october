/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosNegativePower
public import DOZZ.GMC.FiniteChaosMean
public import DOZZ.GMC.Moments.ChaosLawFDD
public import DOZZ.Statements.GMC.FieldChaosMass
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Negative-power Kahane comparison for continuum Gaussian fields. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem centeredGaussianField_variance_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ) :
    Measurable (fun x => DOZZ.gaussianVariance P (fun ω => Φ ω x)) := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have hf : Measurable (fun q : S × Ω => Φ q.2 q.1) := hΦ.1.comp measurable_swap
  exact (hf.mul hf).stronglyMeasurable.integral_prod_right.measurable

theorem centeredGaussianField_covariance_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ) :
    Measurable (fun xy : S × S =>
      DOZZ.gaussianCovariance P (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2)) := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have hf : Measurable (fun q : (S × S) × Ω => Φ q.2 q.1.1 * Φ q.2 q.1.2) :=
    (hΦ.1.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hΦ.1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hf.stronglyMeasurable.integral_prod_right.measurable

theorem centeredGaussianField_pointwise_law
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ) (x : S) :
    HasLaw (fun ω => Φ ω x)
      (gaussianReal 0 (DOZZ.gaussianVariance P (fun ω => Φ ω x)).toNNReal) P := by
  have hZ := hΦ.2 1 (fun _ => x)
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P (fun ω (_ : Fin 1) => Φ ω x) hZ 0
  exact ⟨hZ.2.1 0, by simpa [hvar] using hmap⟩

theorem centeredGaussianField_bounded_weight_integrable
    {S : Type*} [MeasurableSpace S] [Nonempty S] (ν : FiniteMeasure S)
    (h : S → ℝ≥0) (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) :
    Integrable (fun x => (h x : ℝ)) (ν.normalize : Measure S) := by
  obtain ⟨c, hc⟩ := hhb
  refine (integrable_const (c : ℝ)).mono' (measurable_coe_nnreal_real.comp hh).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hc x

theorem centeredGaussianField_ae_integrable_weighted_wick
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun x => (h x : ℝ) *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Φ ω x))) (ν.normalize : Measure S) := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have hvar_nn : ∀ x, 0 ≤ DOZZ.gaussianVariance P (fun ω => Φ ω x) := fun x => by
    obtain ⟨v, _, _, hvar⟩ := coordinate_mean_variance P (fun ω (_ : Fin 1) => Φ ω x) (hΦ.2 1 (fun _ => x)) 0
    rw [hvar]; positivity
  filter_upwards [ae_integrable_weighted_wick_sections (ν.normalize : Measure S) Φ
    (fun x => (DOZZ.gaussianVariance P (fun ω => Φ ω x)).toNNReal) (fun x => (h x : ℝ)) γ hΦ.1
    (measurable_real_toNNReal.comp (centeredGaussianField_variance_measurable P Φ hΦ))
    (measurable_coe_nnreal_real.comp hh) (centeredGaussianField_pointwise_law P Φ hΦ)
    (fun x => NNReal.coe_nonneg (h x)) (centeredGaussianField_bounded_weight_integrable ν h hh hhb)] with ω hω
  exact hω.congr (ae_of_all _ fun x => by simp [Real.coe_toNNReal _ (hvar_nn x)])

theorem centeredGaussianField_fieldChaosMass_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : Measure S) [SFinite ν] (h : S → ℝ≥0) (hh : Measurable h) (γ : ℝ) :
    Measurable (fun ω => DOZZ.fieldChaosMass P Φ ν h γ ω) := by
  have hv : Measurable (fun x => ∫ ω, Φ ω x ^ 2 ∂P) := by
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using
      centeredGaussianField_variance_measurable P Φ hΦ
  have h1 : Measurable (fun q : Ω × S => Φ q.1 q.2) := hΦ.1
  have h2 : Measurable (fun q : Ω × S => ∫ ω, Φ ω q.2 ^ 2 ∂P) := hv.comp measurable_snd
  have hf : Measurable (fun q : Ω × S => (h q.2 : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (γ * Φ q.1 q.2 - γ ^ 2 / 2 * ∫ ω, Φ ω q.2 ^ 2 ∂P))) :=
    (measurable_coe_nnreal_ennreal.comp (hh.comp measurable_snd)).mul
      (ENNReal.continuous_ofReal.measurable.comp (Real.measurable_exp.comp (by fun_prop)))
  exact hf.lintegral_prod_right' (ν := ν)

theorem ae_empirical_average_tendsto
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν]
    (f : Ω → S → ℝ) (hjoint : Measurable (fun p : Ω × S => f p.1 p.2))
    (hint : ∀ᵐ ω ∂P, Integrable (f ω) ν) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂Measure.infinitePi (fun _ : ℕ => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
        atTop (𝓝 (∫ x, f ω x ∂ν)) := by
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => ν)
  have hEval : ∀ i : ℕ, IdentDistrib (fun q : ℕ → S => q i) id Q ν := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by simpa [Q] using Measure.infinitePi_map_eval (fun _ : ℕ => ν) i⟩
  have hindepCoord : iIndepFun (fun i (q : ℕ → S) => q i) Q := by
    simpa [Q] using iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => id) (by fun_prop)
  filter_upwards [hint] with ω hω
  have hfm : Measurable (f ω) := hjoint.comp (measurable_const.prodMk measurable_id)
  have h0 : IdentDistrib (fun q => f ω (q 0)) (f ω) Q ν := (hEval 0).comp hfm
  filter_upwards [strong_law_ae (μ := Q) (fun i (q : ℕ → S) => f ω (q i)) (h0.integrable_iff.2 hω)
    (fun _ _ hij => (hindepCoord.comp (fun _ => f ω) (fun _ => hfm)).indepFun hij)
    (fun i => ((hEval i).trans (hEval 0).symm).comp hfm)] with q hq
  simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range, h0.integral_eq] using hq

theorem fieldChaosMass_eq_ofReal_normalized_integral
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (ν : FiniteMeasure S) (h : S → ℝ≥0) (γ : ℝ) (ω : Ω)
    (hint : Integrable (fun x => (h x : ℝ) *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Φ ω x))) (ν.normalize : Measure S)) :
    DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω =
      ENNReal.ofReal ((ν.mass : ℝ) * ∫ x, (h x : ℝ) *
        Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P (fun ω => Φ ω x)) ∂(ν.normalize : Measure S)) := by
  have hνeq : (ν : Measure S) = (ν.mass : ℝ≥0) • (ν.normalize : Measure S) :=
    congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize
  have hintegrand : (fun x => (h x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))) =
      fun x => ENNReal.ofReal ((h x : ℝ) * Real.exp (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P (fun ω => Φ ω x))) := by
    funext x
    rw [show (∫ ω', Φ ω' x ^ 2 ∂P) = DOZZ.gaussianVariance P (fun ω => Φ ω x) by
      simp [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two],
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [DOZZ.fieldChaosMass, hintegrand, hνeq, lintegral_smul_measure,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)),
    ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]

theorem centeredGaussianField_covariance_order_samples
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0)
    (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤ DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∀ n, ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S)),
      ∀ i j : Fin n,
        DOZZ.gaussianCovariance PX (fun ω => Φ ω (u i.val)) (fun ω => Φ ω (u j.val)) ≤
          DOZZ.gaussianCovariance PY (fun ω => Ψ ω (u i.val)) (fun ω => Ψ ω (u j.val)) := by
  have hρν : (ν.normalize : Measure S) ≪ (ν : Measure S) := by
    rw [congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize]
    exact Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 (ν.mass_nonzero_iff.2 hν))
  have hcovN := (hρν.prod hρν).ae_le hcov
  have hdiagN := hρν.ae_le hdiag
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S))
  intro n; rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i.val = j.val
  · have h' : i = j := Fin.ext hij; subst h'
    have hmap : Q.map (fun u : ℕ → S => u i.val) = (ν.normalize : Measure S) :=
      Measure.infinitePi_map_eval (fun _ : ℕ => (ν.normalize : Measure S)) i.val
    exact (ae_map_iff (measurable_pi_apply i.val).aemeasurable
      (measurableSet_le (centeredGaussianField_variance_measurable PX Φ hΦ) (centeredGaussianField_variance_measurable PY Ψ hΨ))).1
      (by rw [hmap]; exact hdiagN)
  · have hmap : Q.map (fun u : ℕ → S => (u i.val, u j.val)) = (ν.normalize : Measure S).prod (ν.normalize : Measure S) :=
      Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => (ν.normalize : Measure S)) hij
    exact (ae_map_iff ((measurable_pi_apply i.val).prodMk (measurable_pi_apply j.val)).aemeasurable
      (measurableSet_le (centeredGaussianField_covariance_measurable PX Φ hΦ) (centeredGaussianField_covariance_measurable PY Ψ hΨ))).1
      (by rw [hmap]; exact hcovN)

private lemma field_laplace_approx_props
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ s : ℝ) (hs : 0 ≤ s) :
    let Q := Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S))
    let F : ℕ → Ω × (ℕ → S) → ℝ≥0∞ := fun n p =>
      ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass P (fun ω (i : Fin n) => Φ ω (p.2 i.val))
        (fun i => (ν.mass : ℝ) * (n : ℝ)⁻¹ * (h (p.2 i.val) : ℝ)) γ p.1))
    (∀ n, Measurable (F n)) ∧
    Tendsto (fun n => ∫⁻ p, F n p ∂P.prod Q) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω).toReal)) ∂P)) := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  let ρ : Measure S := ν.normalize
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => ρ)
  let w : Ω → S → ℝ := fun ω x => (h x : ℝ) * Real.exp (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P (fun ω => Φ ω x))
  have hw_m : Measurable (fun p : Ω × S => w p.1 p.2) :=
    ((measurable_coe_nnreal_real.comp hh).comp measurable_snd).mul
      (Real.measurable_exp.comp ((measurable_const.mul hΦ.1).sub
        (measurable_const.mul ((centeredGaussianField_variance_measurable P Φ hΦ).comp measurable_snd))))
  have hint : ∀ᵐ ω ∂P, Integrable (w ω) ρ := centeredGaussianField_ae_integrable_weighted_wick P Φ hΦ ν h hh hhb γ
  let L : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-s * ((ν.mass : ℝ) * ∫ x, w ω x ∂ρ)))
  have hLm : Measurable L := ENNReal.continuous_ofReal.measurable.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul hw_m.stronglyMeasurable.integral_prod_right'.measurable)))
  let F : ℕ → Ω × (ℕ → S) → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass P (fun ω (i : Fin n) => Φ ω (p.2 i.val))
      (fun i => (ν.mass : ℝ) * (n : ℝ)⁻¹ * (h (p.2 i.val) : ℝ)) γ p.1))
  have hFeq : ∀ n p, F n p = ENNReal.ofReal (Real.exp (-s * ((ν.mass : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, w p.1 (p.2 i.val))))) := fun n p => by
    dsimp only [F, DOZZ.finiteChaosMass, w]; congr 3
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hFm : ∀ n, Measurable (F n) := fun n => by
    rw [show F n = fun p => ENNReal.ofReal (Real.exp (-s * ((ν.mass : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, w p.1 (p.2 i.val))))) from funext (hFeq n)]
    refine ENNReal.continuous_ofReal.measurable.comp (Real.measurable_exp.comp (measurable_const.mul
      (measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        hw_m.comp (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd)))))))
  have hbd : ∀ n, ∀ᵐ p ∂P.prod Q, F n p ≤ 1 := fun n => ae_of_all _ fun p => by
    rw [hFeq n p]
    have hnn : 0 ≤ (ν.mass : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, w p.1 (p.2 i.val)) :=
      mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)))
    simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs) hnn))
  have hlim : ∀ᵐ p ∂P.prod Q, Tendsto (fun n => F n p) atTop (𝓝 (L p.1)) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (l := atTop) hFm (hLm.comp measurable_fst))).2 <| by
      filter_upwards [ae_empirical_average_tendsto P ρ w hw_m hint] with ω hω
      filter_upwards [hω] with u hu
      have ht := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := -s)).mul ((tendsto_const_nhds (x := (ν.mass : ℝ))).mul hu)))
      dsimp only [Function.comp_apply]
      exact ht.congr fun n => (hFeq n (ω, u)).symm
  have hdct := tendsto_lintegral_of_dominated_convergence (bound := fun _ : Ω × (ℕ → S) => (1 : ℝ≥0∞)) hFm hbd (by simp) hlim
  have hprod : ∫⁻ p, L p.1 ∂P.prod Q = ∫⁻ ω, L ω ∂P := by
    rw [lintegral_prod (fun p : Ω × (ℕ → S) => L p.1) (hLm.comp measurable_fst).aemeasurable]; simp
  rw [hprod] at hdct
  have heq : ∫⁻ ω, L ω ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω).toReal)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hint] with ω hInt
    rw [fieldChaosMass_eq_ofReal_normalized_integral P Φ ν h γ ω hInt,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg_of_ae (ae_of_all _ fun x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))))]
  exact ⟨hFm, heq ▸ hdct⟩

theorem kahane_field_laplace_of_nonzero_finite_measure_eq
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ s : ℝ) (hs : 0 ≤ s)
    (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤ DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω).toReal)) ∂PX ≤
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω).toReal)) ∂PY := by
  have : IsProbabilityMeasure PX := (hΦ.2 0 Fin.elim0).1
  have : IsProbabilityMeasure PY := (hΨ.2 0 Fin.elim0).1
  obtain ⟨hFXm, hXlim⟩ := field_laplace_approx_props PX Φ hΦ ν h hh hhb γ s hs
  obtain ⟨hFYm, hYlim⟩ := field_laplace_approx_props PY Ψ hΨ ν h hh hhb γ s hs
  refine le_of_tendsto_of_tendsto hXlim hYlim (Eventually.of_forall fun n => ?_)
  dsimp only
  calc _ = ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass PX (fun ω (i : Fin n) => Φ ω (u i.val))
          (fun i => (ν.mass : ℝ) * (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω)) ∂PX ∂Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S)) := by
        rw [lintegral_prod _ (hFXm n).aemeasurable, lintegral_lintegral_swap (hFXm n).aemeasurable]
    _ ≤ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass PY (fun ω (i : Fin n) => Ψ ω (u i.val))
          (fun i => (ν.mass : ℝ) * (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω)) ∂PY ∂Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [centeredGaussianField_covariance_order_samples PX PY Φ Ψ hΦ hΨ ν hν hcov hdiag n] with u hu
        exact kahane_finite_laplace_lintegral_fintype PX PY (fun ω (i : Fin n) => Φ ω (u i.val))
          (fun ω (i : Fin n) => Ψ ω (u i.val)) (hΦ.2 n fun i => u i.val) (hΨ.2 n fun i => u i.val)
          (fun i => (ν.mass : ℝ) * (n : ℝ)⁻¹ * (h (u i.val) : ℝ))
          (fun i => mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 (Nat.cast_nonneg _))) (NNReal.coe_nonneg _))
          γ s hs hu
    _ = _ := by rw [← lintegral_lintegral_swap (hFYm n).aemeasurable, ← lintegral_prod _ (hFYm n).aemeasurable]

theorem centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (ν : FiniteMeasure S) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ)
    (hzero : ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S) = 0) :
    ∀ ω, DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω = 0 := by
  have hbaseZero := (integral_eq_zero_iff_of_nonneg (fun x => NNReal.coe_nonneg (h x))
    (centeredGaussianField_bounded_weight_integrable ν h hh hhb)).1 hzero
  intro ω
  have h0 : (fun x => (h x : ℝ) * Real.exp (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P (fun ω => Φ ω x)))
      =ᵐ[(ν.normalize : Measure S)] 0 := hbaseZero.mono fun x hx => by simp [hx]
  rw [fieldChaosMass_eq_ofReal_normalized_integral P Φ ν h γ ω ((integrable_congr h0).2 (integrable_const 0)),
    integral_congr_ae h0]; simp

theorem centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ)
    (hpos : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S)) :
    ∀ᵐ ω ∂P, 0 < DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω := by
  have hsupp := (integral_pos_iff_support_of_nonneg (fun x => NNReal.coe_nonneg (h x))
    (centeredGaussianField_bounded_weight_integrable ν h hh hhb)).1 hpos
  have hmasspos : 0 < (ν.mass : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 (ν.mass_nonzero_iff.2 hν)
  filter_upwards [centeredGaussianField_ae_integrable_weighted_wick P Φ hΦ ν h hh hhb γ] with ω hω
  rw [fieldChaosMass_eq_ofReal_normalized_integral P Φ ν h γ ω hω]
  refine ENNReal.ofReal_pos.2 (mul_pos hmasspos ?_)
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)) hω]
  convert hsupp using 2; ext x; simp [Function.mem_support, Real.exp_ne_zero]

theorem fieldChaosMass_eq_ofReal_modified_toReal_ae
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ)
    (hpos : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S)) :
    let M := fun ω => DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω
    let m := fun ω => if (M ω).toReal = 0 then 1 else (M ω).toReal
    ∀ᵐ ω ∂P, M ω = ENNReal.ofReal (m ω) := by
  dsimp
  filter_upwards [centeredGaussianField_ae_integrable_weighted_wick P Φ hΦ ν h hh hhb γ,
    centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral P Φ hΦ ν hν h hh hhb γ hpos] with ω hω hposω
  have hfin : DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω ≠ ∞ := by
    rw [fieldChaosMass_eq_ofReal_normalized_integral P Φ ν h γ ω hω]; exact ENNReal.ofReal_ne_top
  simp [(ENNReal.toReal_pos hposω.ne' hfin).ne', hfin]

private lemma field_neg_power_eq_mellin
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ p : ℝ) (hp : p < 0)
    (hpos : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S)) :
    ∫⁻ ω, DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω ^ p ∂P =
      ENNReal.ofReal (1 / Real.Gamma (-p)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-p - 1)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * (DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω).toReal)) ∂P := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  let M := fun ω => DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω
  let m := fun ω => if (M ω).toReal = 0 then 1 else (M ω).toReal
  have hMm := centeredGaussianField_fieldChaosMass_measurable P Φ hΦ (ν : Measure S) h hh γ
  have hmm : Measurable m := Measurable.ite (measurableSet_eq_fun hMm.ennreal_toReal measurable_const) measurable_const hMm.ennreal_toReal
  have hmpos : ∀ ω, 0 < m ω := fun ω => by dsimp [m]; split_ifs with hz; exact one_pos; exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
  have hEq : ∀ᵐ ω ∂P, M ω = ENNReal.ofReal (m ω) := fieldChaosMass_eq_ofReal_modified_toReal_ae P Φ hΦ ν hν h hh hhb γ hpos
  have hMellin := finite_rpow_neg_lintegral_eq_weighted_laplace P m hmpos hmm.aemeasurable (-p) (neg_pos.2 hp)
  rw [lintegral_congr_ae (hEq.mono fun ω hω => by change M ω ^ p = ENNReal.rpow (ENNReal.ofReal (m ω)) p; rw [hω]; rfl),
    show (∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (m ω)) p ∂P) =
      ENNReal.ofReal (1 / Real.Gamma (-p)) * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-p - 1)) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ω * t))) ∂P by simpa only [neg_neg] using hMellin]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_; congr 1
  refine lintegral_congr_ae (hEq.mono fun ω hω => ?_)
  change ENNReal.ofReal (Real.exp (-(m ω * t))) = ENNReal.ofReal (Real.exp (-t * (M ω).toReal))
  rw [hω, ENNReal.toReal_ofReal (hmpos ω).le, mul_comm, neg_mul]

theorem kahane_field_power_nonpos
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ p : ℝ) (hp : p ≤ 0)
    (hcov : ∀ᵐ xy ∂ν.prod ν, ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤ ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY)
    (hdiag : ∀ᵐ x ∂ν, ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, DOZZ.fieldChaosMass PX Φ ν h γ ω ^ p ∂PX ≤
      ∫⁻ ω, DOZZ.fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY := by
  have hPX : IsProbabilityMeasure PX := (hΦ.2 0 Fin.elim0).1
  have hPY : IsProbabilityMeasure PY := (hΨ.2 0 Fin.elim0).1
  by_cases hp0 : p = 0
  · simp [hp0, hPX.measure_univ, hPY.measure_univ]
  have hpneg : p < 0 := lt_of_le_of_ne hp hp0
  by_cases hν0 : ν = 0
  · simp [DOZZ.fieldChaosMass, hν0, ENNReal.zero_rpow_of_neg hpneg, hPX.measure_univ, hPY.measure_univ]
  let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
  have hνf : νf ≠ 0 := fun hz => hν0 (congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hz)
  have : Nonempty S := let ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.2 hν0); ⟨x⟩
  have hαnn : 0 ≤ ∫ x, (h x : ℝ) ∂(νf.normalize : Measure S) :=
    integral_nonneg_of_ae (ae_of_all _ fun x => NNReal.coe_nonneg _)
  by_cases hα0 : ∫ x, (h x : ℝ) ∂(νf.normalize : Measure S) = 0
  · have hX := centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral PX Φ νf h hh hhb γ hα0
    have hY := centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral PY Ψ νf h hh hhb γ hα0
    simp [show ν = (νf : Measure S) from rfl, hX, hY, ENNReal.zero_rpow_of_neg hpneg, hPX.measure_univ, hPY.measure_univ]
  have hαpos : 0 < ∫ x, (h x : ℝ) ∂(νf.normalize : Measure S) := lt_of_le_of_ne hαnn (Ne.symm hα0)
  rw [show ν = (νf : Measure S) from rfl,
    field_neg_power_eq_mellin PX Φ hΦ νf hνf h hh hhb γ p hpneg hαpos,
    field_neg_power_eq_mellin PY Ψ hΨ νf hνf h hh hhb γ p hpneg hαpos]
  refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  gcongr
  exact kahane_field_laplace_of_nonzero_finite_measure_eq PX PY Φ Ψ hΦ hΨ νf hνf h hh hhb γ t ht.le
    (hcov.mono fun _ h => by simpa [DOZZ.gaussianCovariance] using h)
    (hdiag.mono fun _ h => by simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using h)

end DOZZ.Proofs
