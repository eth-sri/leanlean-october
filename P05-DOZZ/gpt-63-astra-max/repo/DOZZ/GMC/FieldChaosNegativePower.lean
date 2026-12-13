/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosNegativePower
public import DOZZ.GMC.Moments.ChaosLawFDD

public section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! Negative-power Kahane comparison for continuum Gaussian fields. -/

/-- The pointwise variance of a jointly measurable centered Gaussian field is measurable in its
spatial variable. -/
theorem centeredGaussianField_variance_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ) :
    Measurable (fun x => DOZZ.gaussianVariance P (fun ω => Φ ω x)) := by
  have hzero := hΦ.2 0 (fun i : Fin 0 => Fin.elim0 i)
  have hPprob := hzero.1
  let f : S × Ω → ℝ := fun q => Φ q.2 q.1
  have hf := hΦ.1.comp (by fun_prop : Measurable fun q : S × Ω => (q.2, q.1))
  have hf2 := hf.mul hf
  have hint : Measurable (fun x => ∫ ω, f (x, ω) * f (x, ω) ∂P) := by
    exact hf2.stronglyMeasurable.integral_prod_right.measurable
  assumption

/-- The covariance kernel of a jointly measurable centered Gaussian field is measurable. -/
theorem centeredGaussianField_covariance_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ) :
    Measurable (fun xy : S × S =>
      DOZZ.gaussianCovariance P (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2)) := by
  have hzero := hΦ.2 0 Fin.elim0
  have : IsProbabilityMeasure P := hzero.1
  let f : (S × S) × Ω → ℝ := fun q => Φ q.2 q.1.1 * Φ q.2 q.1.2
  have hf : Measurable f := by
    apply Measurable.mul
    · exact hΦ.1.comp (by fun_prop : Measurable fun q : (S × S) × Ω => (q.2, q.1.1))
    · exact hΦ.1.comp (by fun_prop : Measurable fun q : (S × S) × Ω => (q.2, q.1.2))
  have hint : Measurable (fun xy => ∫ ω, f (xy, ω) ∂P) := by
    exact hf.stronglyMeasurable.integral_prod_right.measurable
  assumption

/-- A bounded nonnegative measurable weight is integrable under the normalized version of a
finite reference measure. -/
theorem centeredGaussianField_bounded_weight_integrable
    {S : Type*} [MeasurableSpace S] [Nonempty S] (ν : FiniteMeasure S)
    (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) :
    Integrable (fun x => (h x : ℝ)) (ν.normalize : Measure S) := by
  obtain ⟨c, hc⟩ := hhb
  refine (integrable_const (c : ℝ)).mono'
    (measurable_coe_nnreal_real.comp hh).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (h x))]
  exact_mod_cast hc x

/-- Almost every field section has an integrable weighted Wick density under a probability
reference measure. -/
theorem centeredGaussianField_ae_integrable_weighted_wick
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun x => (h x : ℝ) *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Φ ω x))) (ν.normalize : Measure S) := by
  /- Every point evaluation of a centered Gaussian field has the centered Gaussian law whose
variance is its covariance-form diagonal. -/
  have centeredGaussianField_pointwise_law (x : S) :
      HasLaw (fun ω => Φ ω x)
        (gaussianReal 0 (DOZZ.gaussianVariance P (fun ω => Φ ω x)).toNNReal) P := by
    let Z : Ω → Fin 1 → ℝ := fun ω _ => Φ ω x
    have hZ := hΦ.2 1 (fun _ => x)
    obtain ⟨v, hmap, _, hvar⟩ :=
      DOZZ.Proofs.coordinate_mean_variance P Z hZ 0
    have hv : (DOZZ.gaussianVariance P (fun ω => Φ ω x)).toNNReal = v := by
      rw [hvar]
      simp
    refine ⟨hZ.2.1 0, ?_⟩
    simpa [Z, hv] using hmap
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have hvar_nonneg (x : S) :
      0 ≤ DOZZ.gaussianVariance P (fun ω => Φ ω x) := by
    obtain ⟨v, _, _, hvar⟩ :=
      DOZZ.Proofs.coordinate_mean_variance P _
        (hΦ.2 1 (fun _ => x)) 0
    rw [hvar]
    positivity
  have hsections := ae_integrable_weighted_wick_sections (ν.normalize : Measure S) Φ
    (fun x => (DOZZ.gaussianVariance P (fun ω => Φ ω x)).toNNReal)
    (fun x => (h x : ℝ)) γ hΦ.1 (measurable_real_toNNReal.comp (centeredGaussianField_variance_measurable P Φ hΦ)) (measurable_coe_nnreal_real.comp hh) (centeredGaussianField_pointwise_law)
    (fun x => NNReal.coe_nonneg (h x))
    (centeredGaussianField_bounded_weight_integrable ν h hh hhb)
  filter_upwards [hsections] with ω hω
  exact hω.congr (ae_of_all _ fun x => congrFun (by
    funext x
    exact congrArg (fun t => h x *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 * t))
      (Real.coe_toNNReal _ (hvar_nonneg x))) x)

/-- The finite-cutoff field chaos mass is measurable. -/
theorem centeredGaussianField_fieldChaosMass_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : Measure S) [SFinite ν] (h : S → ℝ≥0) (hh : Measurable h) (γ : ℝ) :
    Measurable (fun ω => DOZZ.fieldChaosMass P Φ ν h γ ω) := by
  have hv := centeredGaussianField_variance_measurable P Φ hΦ
  have hvInt : Measurable (fun x => ∫ ω, Φ ω x ^ 2 ∂P) := by
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using hv
  have hfield : Measurable (fun q : Ω × S => Φ q.1 q.2) := hΦ.1
  have hvarInt : Measurable (fun q : Ω × S => ∫ ω, Φ ω q.2 ^ 2 ∂P) :=
    hvInt.comp measurable_snd
  have hexp : Measurable (fun q : Ω × S => ENNReal.ofReal
      (Real.exp (γ * Φ q.1 q.2 - γ ^ 2 / 2 *
        (∫ ω, Φ ω q.2 ^ 2 ∂P)))) := by
    fun_prop
  unfold DOZZ.fieldChaosMass
  fun_prop

theorem ae_empirical_average_tendsto
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν]
    (f : Ω → S → ℝ)
    (hjoint : Measurable (fun p : Ω × S => f p.1 p.2))
    (hint : ∀ᵐ ω ∂P, Integrable (f ω) ν) :
    ∀ᵐ ω ∂P, ∀ᵐ q ∂Measure.infinitePi (fun _ => ν),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
        atTop (𝓝 (∫ x, f ω x ∂ν)) := by
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ => ν)
  have hQ : IsProbabilityMeasure Q := by infer_instance
  have hEvalIdent (i : ℕ) : IdentDistrib (fun q : ℕ → S => q i) id Q ν := by
    refine ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, ?_⟩
    simpa [Q] using (Measure.infinitePi_map_eval _ i)
  have hCoordIdent (i : ℕ) :
      IdentDistrib (fun q : ℕ → S => q i) (fun q => q 0) Q Q :=
    (hEvalIdent i).trans (hEvalIdent 0).symm
  have hindepCoord : iIndepFun (fun i (q : ℕ → S) => q i) Q := by
    simpa [Q] using
      (iIndepFun_infinitePi (X := fun _ => id)
        (by fun_prop))
  have hInner (ω : Ω) (hω : Integrable (f ω) ν) :
      ∀ᵐ q ∂Q,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f ω (q i.val))
          atTop (𝓝 (∫ x, f ω x ∂ν)) := by
    have hfmeas : Measurable (f ω) :=
      hjoint.comp (by fun_prop : Measurable fun x : S => (ω, x))
    have hindep := hindepCoord.comp _ (fun _ => hfmeas)
    have hident : ∀ i, IdentDistrib (fun q => f ω (q i))
        (fun q => f ω (q 0)) Q Q := by
      intro i
      exact (hCoordIdent i).comp hfmeas
    have hsampleIdent : IdentDistrib (fun q => f ω (q 0)) (f ω) Q ν :=
      (hEvalIdent 0).comp hfmeas
    have hsampleInt : Integrable (fun q => f ω (q 0)) Q :=
      hsampleIdent.integrable_iff.mpr hω
    have hmean : (∫ q, f ω (q 0) ∂Q) = ∫ x, f ω x ∂ν :=
      hsampleIdent.integral_eq
    have hlln := ProbabilityTheory.strong_law_ae
      _ hsampleInt (by
        intro i j hij
        exact hindep.indepFun hij) hident
    filter_upwards [hlln] with q hq
    simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range, hmean] using hq
  filter_upwards [hint] with ω hω
  exact hInner ω hω

theorem fieldChaosMass_eq_ofReal_normalized_integral
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0) (γ : ℝ) (ω : Ω)
    (hint : Integrable (fun x => (h x : ℝ) *
      Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
        DOZZ.gaussianVariance P (fun ω => Φ ω x))) (ν.normalize : Measure S)) :
    DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω =
      ENNReal.ofReal ((ν.mass : ℝ) * ∫ x, (h x : ℝ) *
        Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
          DOZZ.gaussianVariance P (fun ω => Φ ω x)) ∂(ν.normalize : Measure S)) := by
  let f : S → ℝ := fun x => (h x : ℝ) *
    Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
      DOZZ.gaussianVariance P (fun ω => Φ ω x))
  have hνeq : (ν : Measure S) = (ν.mass : ℝ≥0) • (ν.normalize : Measure S) := congrArg _ ν.self_eq_mass_smul_normalize
  have hf_nonneg : ∀ x, 0 ≤ f x := by
    intro x
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)
  have hintegrand (x : S) :
      h x * ENNReal.ofReal (Real.exp
        (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P)) = ENNReal.ofReal (f x) := by
    conv_lhs => rhs; rhs; rhs; rhs; rhs; equals DOZZ.gaussianVariance P (fun ω => Φ ω x) =>
      symm
      simp [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg (h x))]
  unfold DOZZ.fieldChaosMass
  rw [show (fun x => h x * ENNReal.ofReal
        (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))) =
        fun x => ENNReal.ofReal (f x) from funext hintegrand,
    hνeq, lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ hf_nonneg)]
  simp [ENNReal.smul_def, smul_eq_mul]

theorem centeredGaussianField_covariance_order_samples
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ)
    (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0)
    (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∀ n, ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S)),
      ∀ i j : Fin n,
        DOZZ.gaussianCovariance PX (fun ω => Φ ω (u i.val)) (fun ω => Φ ω (u j.val)) ≤
          DOZZ.gaussianCovariance PY (fun ω => Ψ ω (u i.val)) (fun ω => Ψ ω (u j.val)) := by
  have hρν : (ν.normalize : Measure S) ≪ (ν : Measure S) := by
    rw [congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) ν.self_eq_mass_smul_normalize]
    apply Measure.absolutelyContinuous_smul
    exact ENNReal.coe_ne_zero.mpr (ν.mass_nonzero_iff.mpr hν)
  have hρprod := hρν.prod hρν
  let Q := Measure.infinitePi (fun _ : ℕ => (ν.normalize : Measure S))
  have hpair (i j : ℕ) (hij : i ≠ j) :
      Q.map (fun u : ℕ → S => (u i, u j)) =
        (ν.normalize : Measure S).prod (ν.normalize : Measure S) := id (Measure.infinitePi_map_eval_prod hij)
  have heval (i : ℕ) : Q.map (fun u : ℕ → S => u i) =
      (ν.normalize : Measure S) := by
    simpa [Q] using
      (Measure.infinitePi_map_eval _ i)
  have hpairMeas (i j : ℕ) : Measurable (fun u : ℕ → S => (u i, u j)) := by
    fun_prop
  have hevalMeas (i : ℕ) : Measurable (fun u : ℕ → S => u i) := by
    fun_prop
  have hcovSample (i j : ℕ) (hij : i ≠ j) : ∀ᵐ u ∂Q,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω (u i)) (fun ω => Φ ω (u j)) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω (u i)) (fun ω => Ψ ω (u j)) := by
    filter_upwards [(ae_map_iff (hpairMeas i j).aemeasurable (measurableSet_le (centeredGaussianField_covariance_measurable PX Φ hΦ) (centeredGaussianField_covariance_measurable PY Ψ hΨ))).1 (hpair i j hij ▸ hρprod.ae_le hcov)] with u hu
    exact hu
  have hdiagSample (i : ℕ) : ∀ᵐ u ∂Q,
      DOZZ.gaussianVariance PX (fun ω => Φ ω (u i)) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω (u i)) := by
    filter_upwards [(ae_map_iff (hevalMeas i).aemeasurable (measurableSet_le (centeredGaussianField_variance_measurable PX Φ hΦ) (centeredGaussianField_variance_measurable PY Ψ hΨ))).1 (heval i ▸ (hρν.ae_le hdiag))] with u hu
    exact hu
  intro n
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i.val = j.val
  · have hij' := Fin.ext hij
    subst j
    exact hdiagSample i.val
  · exact hcovSample i.val j.val hij

private theorem lintegral_order_of_laplace_approximants
    {ΩX ΩY A : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace A]
    (PX : Measure ΩX) (PY : Measure ΩY) (Q : Measure A)
    [IsProbabilityMeasure PX] [IsProbabilityMeasure PY] [IsProbabilityMeasure Q]
    (FX : ℕ → ΩX × A → ℝ≥0∞) (FY : ℕ → ΩY × A → ℝ≥0∞)
    (LX : ΩX → ℝ≥0∞) (LY : ΩY → ℝ≥0∞)
    (hFX : ∀ n, Measurable (FX n)) (hFY : ∀ n, Measurable (FY n))
    (hLX : Measurable LX) (hLY : Measurable LY)
    (hboundX : ∀ n p, FX n p ≤ 1) (hboundY : ∀ n p, FY n p ≤ 1)
    (horder : ∀ n, ∫⁻ p, FX n p ∂PX.prod Q ≤ ∫⁻ p, FY n p ∂PY.prod Q)
    (hlimX : ∀ᵐ p ∂PX.prod Q, Tendsto (fun n => FX n p) atTop (𝓝 (LX p.1)))
    (hlimY : ∀ᵐ p ∂PY.prod Q, Tendsto (fun n => FY n p) atTop (𝓝 (LY p.1))) :
    ∫⁻ ω, LX ω ∂PX ≤ ∫⁻ ω, LY ω ∂PY := by
  have hDCTX := tendsto_lintegral_of_dominated_convergence
    (bound := fun _ : ΩX × A => (1 : ℝ≥0∞)) hFX
    (fun n => ae_of_all _ (hboundX n)) (by simp) hlimX
  have hDCTY := tendsto_lintegral_of_dominated_convergence
    (bound := fun _ : ΩY × A => (1 : ℝ≥0∞)) hFY
    (fun n => ae_of_all _ (hboundY n)) (by simp) hlimY
  conv at hDCTX => arg 3; rhs; rw [lintegral_prod (fun p : ΩX × A => LX p.1)
    (hLX.comp measurable_fst).aemeasurable]; simp
  conv at hDCTY => arg 3; rhs; rw [lintegral_prod (fun p : ΩY × A => LY p.1)
    (hLY.comp measurable_fst).aemeasurable]; simp
  exact le_of_tendsto_of_tendsto hDCTX hDCTY (Filter.Eventually.of_forall horder)

private theorem kahane_field_laplace_of_nonzero_finite_measure
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ)
    (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c)
    (γ s : ℝ) (hs : 0 ≤ s)
    (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
      (DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω).toReal)) ∂PX ≤
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
      (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω).toReal)) ∂PY := by
  classical
  have hPXzero := hΦ.2 0 Fin.elim0
  have hPYzero := hΨ.2 0 Fin.elim0
  have : IsProbabilityMeasure PX := hPXzero.1
  have : IsProbabilityMeasure PY := hPYzero.1
  let ρ : Measure S := ν.normalize
  have hρprob : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  have : IsProbabilityMeasure ρ := hρprob
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ => ρ)
  have : IsProbabilityMeasure Q := by infer_instance
  let c : ℝ := (ν.mass : ℝ)
  let wx : ΩX → S → ℝ := fun ω x => (h x : ℝ) * Real.exp
    (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance PX (fun ω => Φ ω x))
  let wy : ΩY → S → ℝ := fun ω x => (h x : ℝ) * Real.exp
    (γ * Ψ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance PY (fun ω => Ψ ω x))
  have hwickX : Measurable (fun p : ΩX × S => wx p.1 p.2) := by
    have hvar := centeredGaussianField_variance_measurable PX Φ hΦ
    have hvar' : Measurable (fun p : ΩX × S =>
        DOZZ.gaussianVariance PX (fun ω => Φ ω p.2)) := hvar.comp measurable_snd
    have hfield : Measurable (fun p : ΩX × S => Φ p.1 p.2) := hΦ.1
    have hweight : Measurable (fun p : ΩX × S => (h p.2 : ℝ)) :=
      (measurable_coe_nnreal_real.comp hh).comp measurable_snd
    have hlog : Measurable (fun p : ΩX × S => γ * Φ p.1 p.2 - γ ^ 2 / 2 *
        DOZZ.gaussianVariance PX (fun ω => Φ ω p.2)) :=
      (measurable_const.mul hΦ.1).sub (measurable_const.mul hvar')
    exact hweight.mul (Real.measurable_exp.comp hlog)
  have hwickY : Measurable (fun p : ΩY × S => wy p.1 p.2) := by
    have hvar := centeredGaussianField_variance_measurable PY Ψ hΨ
    have hvar' : Measurable (fun p : ΩY × S =>
        DOZZ.gaussianVariance PY (fun ω => Ψ ω p.2)) := hvar.comp measurable_snd
    have hfield : Measurable (fun p : ΩY × S => Ψ p.1 p.2) := hΨ.1
    have hweight : Measurable (fun p : ΩY × S => (h p.2 : ℝ)) :=
      (measurable_coe_nnreal_real.comp hh).comp measurable_snd
    have hlog : Measurable (fun p : ΩY × S => γ * Ψ p.1 p.2 - γ ^ 2 / 2 *
        DOZZ.gaussianVariance PY (fun ω => Ψ ω p.2)) :=
      (measurable_const.mul hΨ.1).sub (measurable_const.mul hvar')
    exact hweight.mul (Real.measurable_exp.comp hlog)
  have hintX : ∀ᵐ ω ∂PX, Integrable (wx ω) ρ := by
    simpa [wx, ρ] using centeredGaussianField_ae_integrable_weighted_wick
      PX Φ hΦ ν h hh hhb γ
  have hintY : ∀ᵐ ω ∂PY, Integrable (wy ω) ρ := by
    simpa [wy, ρ] using centeredGaussianField_ae_integrable_weighted_wick
      PY Ψ hΨ ν h hh hhb γ
  have havgX := ae_empirical_average_tendsto PX ρ wx hwickX hintX
  have havgY := ae_empirical_average_tendsto PY ρ wy hwickY hintY
  have hρmeasX : Measurable (fun ω => ∫ x, wx ω x ∂ρ) :=
    hwickX.stronglyMeasurable.integral_prod_right'.measurable
  have hρmeasY : Measurable (fun ω => ∫ x, wy ω x ∂ρ) :=
    hwickY.stronglyMeasurable.integral_prod_right'.measurable
  let limitX : ΩX → ℝ := (c * ∫ x, wx · x ∂ρ)
  let limitY : ΩY → ℝ := (c * ∫ x, wy · x ∂ρ)
  let avgX : ℕ → ΩX × (ℕ → S) → ℝ := fun n p =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, wx p.1 (p.2 i.val)
  let avgY : ℕ → ΩY × (ℕ → S) → ℝ := fun n p =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, wy p.1 (p.2 i.val)
  let approxX : ℕ → ΩX × (ℕ → S) → ℝ := fun n p => c * avgX n p
  let approxY : ℕ → ΩY × (ℕ → S) → ℝ := fun n p => c * avgY n p
  let FX : ℕ → ΩX × (ℕ → S) → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal (Real.exp (-s * approxX n p))
  let FY : ℕ → ΩY × (ℕ → S) → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal (Real.exp (-s * approxY n p))
  have htermX (n : ℕ) (i : Fin n) :
      Measurable (fun p : ΩX × (ℕ → S) => wx p.1 (p.2 i.val)) := by
    have harg : Measurable (fun p : ΩX × (ℕ → S) => (p.1, p.2 i.val)) :=
      measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd)
    exact hwickX.comp harg
  have htermY (n : ℕ) (i : Fin n) :
      Measurable (fun p : ΩY × (ℕ → S) => wy p.1 (p.2 i.val)) := by
    have harg : Measurable (fun p : ΩY × (ℕ → S) => (p.1, p.2 i.val)) :=
      measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd)
    exact hwickY.comp harg
  have happroxXmeas (n : ℕ) : Measurable (fun p : ΩX × (ℕ → S) => approxX n p) := by
    dsimp [approxX, avgX]
    apply measurable_const.mul
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i hi
    exact htermX n i
  have happroxYmeas (n : ℕ) : Measurable (fun p : ΩY × (ℕ → S) => approxY n p) := by
    dsimp [approxY, avgY]
    apply measurable_const.mul
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i hi
    exact htermY n i
  have hFXmeas (n : ℕ) : Measurable (FX n) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul (happroxXmeas n)))
  have hFYmeas (n : ℕ) : Measurable (FY n) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul (happroxYmeas n)))
  have hformulaX (n : ℕ) (ω : ΩX) (u : ℕ → S) :
      DOZZ.finiteChaosMass PX (fun ω (i : Fin n) => Φ ω (u i.val))
        (fun (i : Fin n) => c * (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω =
          approxX n (ω, u) := by
    simp [DOZZ.finiteChaosMass, approxX, avgX, wx]
    trans (c * (n : ℝ)⁻¹) * ∑ i : Fin n,
      ((h (u i.val) : ℝ) * Real.exp (γ * Φ ω (u i.val) - γ ^ 2 / 2 *
        DOZZ.gaussianVariance PX (fun ω => Φ ω (u i.val))))
    · rw [Finset.mul_sum]
      ring
    ring
  have hformulaY (n : ℕ) (ω : ΩY) (u : ℕ → S) :
      DOZZ.finiteChaosMass PY (fun ω (i : Fin n) => Ψ ω (u i.val))
        (fun (i : Fin n) => c * (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω =
          approxY n (ω, u) := by
    simp [DOZZ.finiteChaosMass, approxY, avgY, wy]
    trans (c * (n : ℝ)⁻¹) * ∑ i : Fin n,
      ((h (u i.val) : ℝ) * Real.exp (γ * Ψ ω (u i.val) - γ ^ 2 / 2 *
        DOZZ.gaussianVariance PY (fun ω => Ψ ω (u i.val))))
    · rw [Finset.mul_sum]
      ring
    ring
  have hsample := centeredGaussianField_covariance_order_samples PX PY Φ Ψ hΦ hΨ
    ν hν hcov hdiag
  have hfiniteOrder (n : ℕ) : ∀ᵐ u ∂Q,
      (∫⁻ ω, FX n (ω, u) ∂PX) ≤ ∫⁻ ω, FY n (ω, u) ∂PY := by
    filter_upwards [(hsample n)] with u hu
    let Xn : ΩX → Fin n → ℝ := fun ω i => Φ ω (u i.val)
    let Yn : ΩY → Fin n → ℝ := fun ω i => Ψ ω (u i.val)
    have hXn : DOZZ.IsCenteredJointlyGaussian PX Xn := hΦ.2 n (u ·.val)
    have hYn : DOZZ.IsCenteredJointlyGaussian PY Yn := hΨ.2 n (u ·.val)
    have ha : ∀ i : Fin n, 0 ≤ c * (n : ℝ)⁻¹ * h (u i.val) := by
      intro i
      exact mul_nonneg (mul_nonneg (by positivity)
        (inv_nonneg.mpr (Nat.cast_nonneg n))) (NNReal.coe_nonneg _)
    have hfin := kahane_finite_laplace_lintegral_fintype PX PY Xn Yn hXn hYn
      (fun i => c * (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) ha γ s hs
      (fun i j => hu i j)
    refine le_of_eq_of_le (b := ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
      DOZZ.finiteChaosMass PX Xn
        (fun i => c * (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω)) ∂PX) ?_ ?_
    · apply lintegral_congr_ae
      exact ae_of_all _ fun ω => by
        simpa [FX, Xn] using congrArg
          (fun m => ENNReal.ofReal (Real.exp (-s * m)))
          (hformulaX n ω u).symm
    refine le_of_le_of_eq hfin ?_
    apply lintegral_congr_ae
    exact ae_of_all _ fun ω => by
      simpa [FY, Yn] using congrArg
        (fun m => ENNReal.ofReal (Real.exp (-s * m)))
        (hformulaY n ω u)
  have hproductOrder (n : ℕ) :
      ∫⁻ p, FX n p ∂PX.prod Q ≤ ∫⁻ p, FY n p ∂PY.prod Q := by
    have hswapX := lintegral_lintegral_swap (μ := PX) (ν := Q)
      (f := fun ω u => FX n (ω, u)) (hFXmeas n).aemeasurable
    have hswapY := lintegral_lintegral_swap (μ := PY) (ν := Q)
      (f := fun ω u => FY n (ω, u)) (hFYmeas n).aemeasurable
    rw [lintegral_prod _ (hFXmeas n).aemeasurable, hswapX,
      lintegral_prod _ (hFYmeas n).aemeasurable, hswapY]
    exact lintegral_mono_ae (hfiniteOrder n)
  have hboundX (n : ℕ) (p : ΩX × (ℕ → S)) : FX n p ≤ 1 := by
    have hsum : 0 ≤ ∑ i : Fin n, wx p.1 (p.2 i.val) := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)
    have havg : 0 ≤ avgX n p := by
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum
    have happ : 0 ≤ approxX n p := by
      exact mul_nonneg (by positivity) havg
    have hexp : Real.exp (-s * approxX n p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) happ)
    simpa [FX] using ENNReal.ofReal_le_ofReal hexp
  have hboundY (n : ℕ) (p : ΩY × (ℕ → S)) : FY n p ≤ 1 := by
    have hsum : 0 ≤ ∑ i : Fin n, wy p.1 (p.2 i.val) := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)
    have havg : 0 ≤ avgY n p := by
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum
    have happ : 0 ≤ approxY n p := by
      exact mul_nonneg (by positivity) havg
    have hexp : Real.exp (-s * approxY n p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) happ)
    simpa [FY] using ENNReal.ofReal_le_ofReal hexp
  have hlimitXNested : ∀ᵐ ω ∂PX, ∀ᵐ u ∂Q,
      Tendsto (FX · (ω, u)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-s * limitX ω)))) := by
    have havgX' : ∀ᵐ ω ∂PX, ∀ᵐ u ∂Q,
        Tendsto (avgX · (ω, u)) atTop (𝓝 (∫ x, wx ω x ∂ρ)) := by
      assumption
    filter_upwards [havgX'] with ω havg
    filter_upwards [havg] with u havg'
    have hmass : Tendsto (approxX · (ω, u)) atTop (𝓝 (limitX ω)) := by
      exact tendsto_const_nhds.mul havg'
    have harg : Tendsto (-s * approxX · (ω, u)) atTop (𝓝 (-s * limitX ω)) :=
      tendsto_const_nhds.mul hmass
    have hexp := (Real.continuous_exp.tendsto (-s * limitX ω)).comp harg
    exact ENNReal.tendsto_ofReal hexp
  have hlimitYNested : ∀ᵐ ω ∂PY, ∀ᵐ u ∂Q,
      Tendsto (FY · (ω, u)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-s * limitY ω)))) := by
    have havgY' : ∀ᵐ ω ∂PY, ∀ᵐ u ∂Q,
        Tendsto (avgY · (ω, u)) atTop (𝓝 (∫ x, wy ω x ∂ρ)) := by
      assumption
    filter_upwards [havgY'] with ω havg
    filter_upwards [havg] with u havg'
    have hmass : Tendsto (approxY · (ω, u)) atTop (𝓝 (limitY ω)) := by
      exact tendsto_const_nhds.mul havg'
    have harg : Tendsto (-s * approxY · (ω, u)) atTop (𝓝 (-s * limitY ω)) :=
      tendsto_const_nhds.mul hmass
    have hexp := (Real.continuous_exp.tendsto (-s * limitY ω)).comp harg
    exact ENNReal.tendsto_ofReal hexp
  have hlimitMeasX : Measurable (fun p : ΩX × (ℕ → S) =>
      ENNReal.ofReal (Real.exp (-s * limitX p.1))) := by
    fun_prop
  have hlimitMeasY : Measurable (fun p : ΩY × (ℕ → S) =>
      ENNReal.ofReal (Real.exp (-s * limitY p.1))) := by
    fun_prop
  have hseqMeasX : ∀ n, Measurable (fun p : ΩX × (ℕ → S) => FX n p) := hFXmeas
  have hseqMeasY : ∀ n, Measurable (fun p : ΩY × (ℕ → S) => FY n p) := hFYmeas
  have hsetY : MeasurableSet {p : ΩY × (ℕ → S) |
      Tendsto (FY · p) atTop (𝓝 (ENNReal.ofReal (Real.exp (-s * limitY p.1))))} := by
    exact measurableSet_tendsto_fun hseqMeasY hlimitMeasY
  have hlimitX : ∀ᵐ p ∂PX.prod Q,
      Tendsto (fun n => FX n p) atTop (𝓝 (ENNReal.ofReal (Real.exp (-s * limitX p.1)))) :=
    Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun (l := atTop) hseqMeasX hlimitMeasX) |>.2 hlimitXNested
  have hlimitY : ∀ᵐ p ∂PY.prod Q,
      Tendsto (fun n => FY n p) atTop (𝓝 (ENNReal.ofReal (Real.exp (-s * limitY p.1)))) :=
    Measure.ae_prod_iff_ae_ae hsetY |>.2 hlimitYNested
  have hlimitOrder := lintegral_order_of_laplace_approximants PX PY Q FX FY
    (fun ω => ENNReal.ofReal (Real.exp (-s * limitX ω)))
    (fun ω => ENNReal.ofReal (Real.exp (-s * limitY ω)))
    hFXmeas hFYmeas
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul hρmeasX))))
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul hρmeasY))))
    hboundX hboundY hproductOrder hlimitX hlimitY
  have htargetX :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
        (DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω).toReal)) ∂PX =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * limitX ω)) ∂PX := by
    apply lintegral_congr_ae
    filter_upwards [hintX] with ω hInt
    have hfieldMass := fieldChaosMass_eq_ofReal_normalized_integral PX Φ ν h γ ω
      (by assumption)
    have hlimNonneg : 0 ≤ limitX ω := by
      dsimp [limitX, c]
      apply mul_nonneg
      · positivity
      · positivity
    rw [show (DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω).toReal = limitX ω by
      exact hfieldMass ▸ ENNReal.toReal_ofReal hlimNonneg]
  have htargetY :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
        (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω).toReal)) ∂PY =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * limitY ω)) ∂PY := by
    apply lintegral_congr_ae
    filter_upwards [hintY] with ω hInt
    have hfieldMass := fieldChaosMass_eq_ofReal_normalized_integral PY Ψ ν h γ ω
      (by assumption)
    have hlimNonneg : 0 ≤ limitY ω := by
      dsimp [limitY, c]
      apply mul_nonneg
      · positivity
      · positivity
    conv_lhs => arg 1; arg 1; arg 2; equals limitY ω =>
      rw [hfieldMass]
      exact ENNReal.toReal_ofReal hlimNonneg
  refine le_of_eq_of_le htargetX ?_
  exact le_of_le_of_eq hlimitOrder htargetY.symm

theorem centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ)
    (hzero : ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S) = 0) :
    ∀ ω, DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω = 0 := by
  intro ω
  let f : S → ℝ := fun x => (h x : ℝ) * Real.exp
    (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P (fun ω => Φ ω x))
  have hzeroF : f =ᵐ[(ν.normalize : Measure S)] 0 := by
    filter_upwards [((integral_eq_zero_iff_of_nonneg (fun x => NNReal.coe_nonneg _) (centeredGaussianField_bounded_weight_integrable ν h hh hhb)).mp hzero)] with x hx
    simp [f, hx]
  rw [fieldChaosMass_eq_ofReal_normalized_integral P Φ ν h γ ω ((integrable_congr hzeroF).mpr (integrable_const (0 : ℝ)))]
  conv_lhs => rhs; rhs; rw [integral_congr_ae hzeroF]; simp
  simp

theorem centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ)
    (hpos : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S)) :
    ∀ᵐ ω ∂P, 0 < DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω := by
  have hbaseSupport :=
    (integral_pos_iff_support_of_nonneg
      (f := fun x => (h x : ℝ)) (μ := (ν.normalize : Measure S))
      (fun x => NNReal.coe_nonneg (h x)) (centeredGaussianField_bounded_weight_integrable ν h hh hhb)).mp hpos
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  filter_upwards [(centeredGaussianField_ae_integrable_weighted_wick
    P Φ hΦ ν h hh hhb γ)] with ω hω
  let f : S → ℝ := fun x => (h x : ℝ) * Real.exp
    (γ * Φ ω x - γ ^ 2 / 2 * DOZZ.gaussianVariance P (fun ω => Φ ω x))
  have hf_nonneg (x : S) : 0 ≤ f x :=
    mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)
  have hfpos : 0 < ∫ x, f x ∂(ν.normalize : Measure S) := by
    rw [integral_pos_iff_support_of_nonneg hf_nonneg hω]
    convert hbaseSupport using 2
    ext x
    simp [f, Function.mem_support, Real.exp_ne_zero]
  have hmasspos : 0 < (ν.mass : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (ν.mass_nonzero_iff.mpr hν))
  rw [fieldChaosMass_eq_ofReal_normalized_integral
    P Φ ν h γ ω (by assumption)]
  positivity

theorem fieldChaosMass_eq_ofReal_modified_toReal_ae
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ)
    (hpos : 0 < ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S)) :
    let M := fun ω => DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω
    let m := fun ω => if (M ω).toReal = 0 then 1 else (M ω).toReal
    ∀ᵐ ω ∂P, M ω = ENNReal.ofReal (m ω) := by
  dsimp
  filter_upwards [(centeredGaussianField_ae_integrable_weighted_wick
    P Φ hΦ ν h hh hhb γ), (centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
    P Φ hΦ ν hν h hh hhb γ hpos)] with ω hω hposω
  have hfinite : DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω ≠ ∞ := by
    rw [fieldChaosMass_eq_ofReal_normalized_integral
      P Φ ν h γ ω (by fun_prop)]
    exact ENNReal.ofReal_ne_top
  simp [ne_of_gt (ENNReal.toReal_pos hposω.ne' hfinite), hfinite]

theorem kahane_field_laplace_of_nonzero_finite_measure_eq
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ)
    (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0)
    (hh : Measurable h) (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c)
    (γ s : ℝ) (hs : 0 ≤ s)
    (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω xy.1) (fun ω => Φ ω xy.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω xy.1) (fun ω => Ψ ω xy.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
      (DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω).toReal)) ∂PX ≤
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s *
      (DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω).toReal)) ∂PY :=
  kahane_field_laplace_of_nonzero_finite_measure PX PY Φ Ψ hΦ hΨ ν hν h hh hhb γ s hs
    hcov hdiag

/-- Kahane's comparison for all nonpositive powers of continuum field chaos. -/
theorem kahane_field_power_nonpos
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ p : ℝ) (hp : p ≤ 0)
    (hcov : ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤ ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY)
    (hdiag : ∀ᵐ x ∂ν,
      ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, DOZZ.fieldChaosMass PX Φ ν h γ ω ^ p ∂PX ≤
      ∫⁻ ω, DOZZ.fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY := by
  classical
  have hPXzero := hΦ.2 0 Fin.elim0
  have hPYzero := hΨ.2 0 Fin.elim0
  have : IsProbabilityMeasure PX := hPXzero.1
  have : IsProbabilityMeasure PY := hPYzero.1
  by_cases hp0 : p = 0
  · simp [hp0, hPXzero.1.measure_univ, hPYzero.1.measure_univ]
  have hpneg := lt_of_le_of_ne hp hp0
  by_cases hνzero : ν = 0
  · have hmassX (ω : ΩX) : DOZZ.fieldChaosMass PX Φ ν h γ ω = 0 := by
      simp [DOZZ.fieldChaosMass, hνzero]
    have hmassY (ω : ΩY) : DOZZ.fieldChaosMass PY Ψ ν h γ ω = 0 := by
      simp [DOZZ.fieldChaosMass, hνzero]
    have hMY : ∫⁻ ω, DOZZ.fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY = ⊤ := by
      trans ∫⁻ _ω : ΩY, ⊤ ∂PY
      · apply lintegral_congr_ae
        exact ae_of_all _ fun ω => by
          simp [hmassY, ENNReal.zero_rpow_of_neg hpneg]
      simp
    conv_lhs => equals ⊤ =>
      trans ∫⁻ _ω : ΩX, ⊤ ∂PX
      · apply lintegral_congr_ae
        exact ae_of_all _ fun ω => by
          simp [hmassX, ENNReal.zero_rpow_of_neg hpneg]
      simp
    rw [hMY]
  let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
  have hνf : νf ≠ 0 := by
    intro hzero
    apply hνzero
    simpa [νf] using congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hzero
  have : Nonempty S := by
    obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hνzero)
    exact ⟨x⟩
  let ρ : Measure S := νf.normalize
  have hρprob : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  have : IsProbabilityMeasure ρ := hρprob
  let α := ∫ x, (h x : ℝ) ∂ρ
  by_cases hα0 : α = 0
  · conv_lhs => equals ⊤ =>
      trans ∫⁻ _ω : ΩX, ⊤ ∂PX
      · apply lintegral_congr_ae
        exact ae_of_all _ fun ω => by
          simp [show ν = (νf : Measure S) by rfl, centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
            PX Φ νf h hh hhb γ (by assumption) ω,
            ENNReal.zero_rpow_of_neg hpneg]
      simp
    rw [show ∫⁻ ω, DOZZ.fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY = ⊤ by
      trans ∫⁻ _ω : ΩY, ⊤ ∂PY
      · apply lintegral_congr_ae
        exact ae_of_all _ fun ω => by
          simp [show ν = νf by rfl, centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
            PY Ψ νf h hh hhb γ (by assumption),
            ENNReal.zero_rpow_of_neg hpneg]
      simp]
  have hαpos := lt_of_le_of_ne (by
    exact integral_nonneg_of_ae (ae_of_all _ fun x => NNReal.coe_nonneg _)) (Ne.symm hα0)
  have hdiag' : ∀ᵐ x ∂(νf : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x) := by
    filter_upwards [hdiag] with x hx
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using hx
  let MX : ΩX → ℝ≥0∞ := fun ω => DOZZ.fieldChaosMass PX Φ ν h γ ω
  let MY : ΩY → ℝ≥0∞ := fun ω => DOZZ.fieldChaosMass PY Ψ ν h γ ω
  let mX : ΩX → ℝ := fun ω => if (MX ω).toReal = 0 then 1 else (MX ω).toReal
  let mY : ΩY → ℝ := fun ω => if (MY ω).toReal = 0 then 1 else (MY ω).toReal
  have hmassMeasX := centeredGaussianField_fieldChaosMass_measurable PX Φ hΦ ν h hh γ
  have hmassMeasY := centeredGaussianField_fieldChaosMass_measurable PY Ψ hΨ ν h hh γ
  have hmXMeas : Measurable mX := by
    apply Measurable.ite
      (measurableSet_eq_fun hmassMeasX.ennreal_toReal measurable_const)
    · exact measurable_const
    · exact hmassMeasX.ennreal_toReal
  have hmYMeas : Measurable mY := by
    apply Measurable.ite
      (measurableSet_eq_fun hmassMeasY.ennreal_toReal measurable_const)
    · exact measurable_const
    · exact hmassMeasY.ennreal_toReal
  have hmX : ∀ ω, 0 < mX ω := by
    intro ω
    dsimp [mX]
    split_ifs with hzero
    · norm_num
    · positivity
  have hmY : ∀ ω, 0 < mY ω := by
    intro ω
    dsimp [mY]
    split_ifs with hzero
    · norm_num
    · positivity
  have hintX := centeredGaussianField_ae_integrable_weighted_wick PX Φ hΦ νf h hh hhb γ
  have hintY := centeredGaussianField_ae_integrable_weighted_wick PY Ψ hΨ νf h hh hhb γ
  have hmassPosX := centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
    PX Φ hΦ νf hνf h hh hhb γ (by assumption)
  have hmassPosY := centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
    PY Ψ hΨ νf hνf h hh hhb γ (by assumption)
  have hmassEqX : ∀ᵐ ω ∂PX, MX ω = ENNReal.ofReal (mX ω) := fieldChaosMass_eq_ofReal_modified_toReal_ae
    PX Φ hΦ νf hνf h hh hhb γ (by assumption)
  have hmassEqY : ∀ᵐ ω ∂PY, MY ω = ENNReal.ofReal (mY ω) := by
    exact fieldChaosMass_eq_ofReal_modified_toReal_ae
      PY Ψ hΨ νf hνf h hh hhb γ (by assumption)
  have htoRealEqX : ∀ᵐ ω ∂PX, (MX ω).toReal = mX ω := by
    filter_upwards [hmassEqX] with ω hω
    rw [hω, ENNReal.toReal_ofReal (le_of_lt (hmX ω))]
  have htoRealEqY : ∀ᵐ ω ∂PY, (MY ω).toReal = mY ω := by
    filter_upwards [hmassEqY] with ω hω
    rw [hω, ENNReal.toReal_ofReal (le_of_lt (hmY ω))]
  have hLaplace (t : ℝ) (ht : 0 ≤ t) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * mX ω)) ∂PX ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * mY ω)) ∂PY := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * (MX ω).toReal)) ∂PX := by
        apply lintegral_congr_ae
        filter_upwards [htoRealEqX] with ω hω
        rw [hω]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * (MY ω).toReal)) ∂PY := by
        simpa [νf, MX, MY] using kahane_field_laplace_of_nonzero_finite_measure_eq
          PX PY Φ Ψ hΦ hΨ νf hνf h hh hhb γ t ht (by
            filter_upwards [hcov] with xy hxy
            simpa [DOZZ.gaussianCovariance] using hxy) hdiag'
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [htoRealEqY] with ω hω
    rw [hω]
  have hMellinX := finite_rpow_neg_lintegral_eq_weighted_laplace PX mX hmX
    hmXMeas.aemeasurable (-p) (neg_pos.mpr hpneg)
  have hMellinY := finite_rpow_neg_lintegral_eq_weighted_laplace PY mY hmY
    hmYMeas.aemeasurable (-p) (neg_pos.mpr hpneg)
  have hMellinCompare :
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (-p - 1)) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (-(mX ω * t))) ∂PX) ∂volume ≤
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (-p - 1)) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (-(mY ω * t))) ∂PY) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    gcongr
    conv_lhs => arg 2; equals (fun ω => ENNReal.ofReal (Real.exp (-t * mX ω))) =>
      symm
      funext ω
      congr 2
      ring
    convert hLaplace t ht.le using 2
    symm
    funext ω
    congr 2
    ring
  have hMomentX :
      ∫⁻ ω, MX ω ^ p ∂PX = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mX ω)) p ∂PX := by
    apply lintegral_congr_ae
    filter_upwards [hmassEqX] with ω hω
    rw [hω]
    rfl
  have hMomentY :
      ∫⁻ ω, MY ω ^ p ∂PY = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (mY ω)) p ∂PY := by
    apply lintegral_congr_ae
    filter_upwards [hmassEqY] with ω hω
    rw [hω]
    rfl
  refine le_of_eq_of_le (b := ENNReal.ofReal (1 / Real.Gamma (-p)) *
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (-p - 1)) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(mX ω * t))) ∂PX) ∂volume) ?_ ?_
  · refine Eq.trans hMomentX ?_
    simpa using hMellinX
  refine le_of_le_of_eq (b := ENNReal.ofReal (1 / Real.Gamma (-p)) *
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (-p - 1)) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(mY ω * t))) ∂PY) ∂volume) ?_ ?_
  · gcongr
  refine Eq.trans ?_ hMomentY.symm
  symm
  simpa using hMellinY

/-! Finiteness of continuum chaos masses with bounded measurable weights. -/

/-- A field-chaos mass is finite almost surely under a bounded spatial weight. -/
theorem centeredGaussianField_fieldChaosMass_ne_top_ae
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) :
    ∀ᵐ ω ∂P, DOZZ.fieldChaosMass P Φ (ν : Measure S) h γ ω ≠ ∞ := by
  filter_upwards [centeredGaussianField_ae_integrable_weighted_wick
    P Φ hΦ ν h hh hhb γ] with ω hω
  rw [fieldChaosMass_eq_ofReal_normalized_integral
    P Φ ν h γ ω hω]
  exact ENNReal.ofReal_ne_top

end DOZZ.Proofs

namespace DOZZ.Proofs

open ENNReal MeasureTheory ProbabilityTheory
open scoped Distributions NNReal

/-! Signed finite tilting follows from positive tilting and integrability. -/

private lemma ennreal_ofReal_max_zero (x : ℝ) :
    ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  by_cases hx : 0 ≤ x
  · simp
  · simp

/-- Signed finite-dimensional Cameron--Martin tilt, derived by applying the nonnegative identity
to the positive and negative parts. -/
theorem finite_gaussian_tilt_signed
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (a : ι → ℝ)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F)
    (hI : Integrable (fun ω => F (fun i => Z ω i +
      ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j)) P) :
    ∫ ω, Real.exp ((∑ i, a i * Z ω i) -
        (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i)
          (fun ω => Z ω j) * a j) / 2) * F (Z ω) ∂P =
      ∫ ω, F (fun i => Z ω i +
        ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j) ∂P := by
  classical
  let shift : (ι → ℝ) → (ι → ℝ) := fun y i => y i +
    ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j
  let tiltExp : Ω → ℝ := fun ω => Real.exp ((∑ i, a i * Z ω i) -
    (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i)
      (fun ω => Z ω j) * a j) / 2)
  let G : Ω → ℝ := fun ω => tiltExp ω * F (Z ω)
  let pos : (ι → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (max (F y) 0)
  let neg : (ι → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (max (-F y) 0)
  let absF : (ι → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal |F y|
  have hZae : AEMeasurable Z P := by
    apply AEMeasurable.of_eval
    intro i
    exact hZ.2.1 i
  have hTiltExp : AEMeasurable tiltExp P := by
    simpa [Function.comp_def, tiltExp] using Real.measurable_exp.comp_aemeasurable (by fun_prop)
  have hGmeas : AEStronglyMeasurable G P := by
    exact (measurable_mul.comp_aemeasurable (hTiltExp.prodMk (hF.aemeasurable.comp_aemeasurable hZae))).aestronglyMeasurable
  have hAbsTilt := finite_gaussian_tilt P Z hZ a absF (by
    fun_prop)
  have hIShift := hI
  have hAbsShift := hIShift.norm
  have hLeftPos :
    ∫⁻ ω, ENNReal.ofReal (G ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (tiltExp ω) * pos (Z ω) ∂P := by
    apply lintegral_congr_ae
    exact ae_of_all _ (fun ω => by
      change ENNReal.ofReal (G ω) = _
      rw [show G ω = tiltExp ω * F (Z ω) by rfl,
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      change ENNReal.ofReal (tiltExp ω) * ENNReal.ofReal (F (Z ω)) =
        ENNReal.ofReal (tiltExp ω) * ENNReal.ofReal (max (F (Z ω)) 0)
      simp)
  have hLeftNeg :
    ∫⁻ ω, ENNReal.ofReal (-G ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (tiltExp ω) * neg (Z ω) ∂P := by
    apply lintegral_congr_ae
    exact ae_of_all _ (fun ω => by
      change ENNReal.ofReal (-G ω) = _
      rw [show -G ω = tiltExp ω * (-F (Z ω)) by simp [G],
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      change ENNReal.ofReal (tiltExp ω) * ENNReal.ofReal (-F (Z ω)) =
        ENNReal.ofReal (tiltExp ω) * ENNReal.ofReal (max (-F (Z ω)) 0)
      simp)
  have hRightNeg :
    ∫⁻ ω, neg (shift (Z ω)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (-F (shift (Z ω))) ∂P := by
    apply lintegral_congr_ae
    exact ae_of_all _ (fun ω => ennreal_ofReal_max_zero _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by
    rw [← integrable_norm_iff hGmeas]
    refine (lintegral_ofReal_ne_top_iff_integrable hGmeas.norm
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).mp ?_
    have hAbsG (ω : Ω) : |G ω| = tiltExp ω * |F (Z ω)| := by
      rw [abs_mul, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hpoint (ω : Ω) : ENNReal.ofReal ‖G ω‖ =
        ENNReal.ofReal (tiltExp ω) * absF (Z ω) := by
      simp
      exact congrArg ENNReal.ofReal (hAbsG ω) ▸ Eq.trans (ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))) rfl
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (tiltExp ω) * absF (Z ω) ∂P := by
        apply lintegral_congr_ae
        exact ae_of_all _ hpoint
      _ = ∫⁻ ω, absF (shift (Z ω)) ∂P := hAbsTilt
      _ = ∫⁻ ω, ENNReal.ofReal |F (shift (Z ω))| ∂P := by
        rfl
      _ ≠ ∞ := (lintegral_ofReal_ne_top_iff_integrable
        hAbsShift.aestronglyMeasurable (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).2
        hAbsShift),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIShift, hLeftPos, hLeftNeg, finite_gaussian_tilt P Z hZ a pos (by
    fun_prop), finite_gaussian_tilt P Z hZ a neg (by
    fun_prop), show ∫⁻ ω, pos (shift (Z ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (F (shift (Z ω))) ∂P by
    apply lintegral_congr_ae
    exact ae_of_all _ (fun ω => ennreal_ofReal_max_zero _),
    hRightNeg]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory
open scoped Distributions Topology

/-! Finite-dimensional Gaussian integration by parts from the signed Cameron--Martin identity. -/

/-- Gaussian integration by parts for a smooth function of a finite centered Gaussian vector.
The local domination assumptions are those needed to differentiate both sides of the signed
finite Gaussian tilt identity under the integral. No nondegeneracy assumption on the covariance is
used. -/
theorem finite_gaussian_integration_by_parts
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (i : ι)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F)
    (D : (ι → ℝ) → ι → ℝ)
    (hDint : ∀ j, Integrable (fun ω => D (Z ω) j) P)
    (hShiftInt : ∀ t, Integrable
      (fun ω => F (fun j => Z ω j + t *
        gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i))) P)
    (ε : ℝ) (hε : 0 < ε)
    (hLmeas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable
      (fun ω => Real.exp (t * Z ω i - t ^ 2 / 2 *
        gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) P)
    (hLint : Integrable
      (fun ω => Real.exp (0 * Z ω i - 0 ^ 2 / 2 *
        gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) P)
    (hLDmeas : AEStronglyMeasurable
      (fun ω => (Z ω i - 0 * gaussianCovariance P (fun ω => Z ω i)
        (fun ω => Z ω i)) * Real.exp (0 * Z ω i - 0 ^ 2 / 2 *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) P)
    (bL : Ω → ℝ) (hLb : Integrable bL P)
    (hLbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      ‖(Z ω i - t * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) *
        Real.exp (t * Z ω i - t ^ 2 / 2 *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)‖ ≤ bL ω)
    (hLdiff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt
        (fun s => Real.exp (s * Z ω i - s ^ 2 / 2 *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω))
        ((Z ω i - t * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) *
          Real.exp (t * Z ω i - t ^ 2 / 2 *
            gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) t)
    (hRmeas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable
      (fun ω => F (fun j => Z ω j + t *
        gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i))) P)
    (hRderivMeas : AEStronglyMeasurable
      (fun ω => ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        D (Z ω) j) P)
    (bR : Ω → ℝ) (hRb : Integrable bR P)
    (hRbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      ‖∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
        D (fun j => Z ω j + t *
          gaussianCovariance P (fun ω' => Z ω' j) (fun ω' => Z ω' i)) j‖ ≤ bR ω)
    (hRdiff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt
        (fun s => F (fun j => Z ω j + s *
          gaussianCovariance P (fun ω' => Z ω' j) (fun ω' => Z ω' i)))
        (∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
          D (fun j => Z ω j + t *
            gaussianCovariance P (fun ω' => Z ω' j) (fun ω' => Z ω' i)) j) t) :
    ∫ ω, Z ω i * F (Z ω) ∂P =
      ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        ∫ ω, D (Z ω) j ∂P := by
  classical
  let c : ℝ := gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)
  let L : ℝ → Ω → ℝ := fun t ω =>
    Real.exp (t * Z ω i - t ^ 2 / 2 * c) * F (Z ω)
  let L' : ℝ → Ω → ℝ := fun t ω =>
    (Z ω i - t * c) * Real.exp (t * Z ω i - t ^ 2 / 2 * c) * F (Z ω)
  let R : ℝ → Ω → ℝ := fun t ω =>
    F (fun j => Z ω j + t * gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i))
  let R' : ℝ → Ω → ℝ := fun t ω =>
    ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
      D (fun j => Z ω j + t * gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i)) j
  have hLmeas' : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (L t) P := by
    assumption
  have hLint' : Integrable (L 0) P := by assumption
  have hLDmeas' : AEStronglyMeasurable (L' 0) P := by assumption
  have hLbound' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε, ‖L' t ω‖ ≤ bL ω := by
    assumption
  have hLdiff' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt (L · ω) (L' t ω) t := by assumption
  have hRmeas' : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (R t) P := by
    assumption
  have hRderivMeas' : AEStronglyMeasurable (R' 0) P := by
    simpa [R', c] using hRderivMeas
  have hRbound' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε, ‖R' t ω‖ ≤ bR ω := by
    assumption
  have hRdiff' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt (R · ω) (R' t ω) t := by assumption
  have hLderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hε) hLmeas' hLint' hLDmeas' hLbound' hLb hLdiff'
  have hRderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hε) hRmeas' (hShiftInt 0) hRderivMeas' hRbound' hRb hRdiff'
  have hTilt (t : ℝ) : ∫ ω, L t ω ∂P = ∫ ω, R t ω ∂P := by
    let a : ι → ℝ := fun j => if j = i then t else 0
    have hlin (ω : Ω) : (∑ j, a j * Z ω j) = t * Z ω i := by
      simp [a]
    have hvar : (∑ k, ∑ j, a k * gaussianCovariance P
        (fun ω => Z ω k) (fun ω => Z ω j) * a j) = t ^ 2 * c := by
      simp [a, c]
      ring
    have hshift (k : ι) : (∑ j, gaussianCovariance P
        (fun ω => Z ω k) (fun ω => Z ω j) * a j) =
          t * gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω i) := by
      simp [a]
      ring
    trans ∫ ω, F (fun k => Z ω k +
      ∑ j, gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω j) * a j) ∂P
    · refine Eq.trans ?_ (finite_gaussian_tilt_signed P Z hZ a F hF (by
        refine (hShiftInt t).congr ?_
        filter_upwards [] with ω
        congr 2
        funext k
        rw [hshift k]))
      grind
    apply integral_congr_ae
    filter_upwards [] with ω
    congr 2
    funext k
    rw [hshift k]
  have heq : (fun t => ∫ ω, L t ω ∂P) = fun t => ∫ ω, R t ω ∂P := by
    funext t
    exact hTilt t
  have hderivEq := HasDerivAt.unique (heq ▸ hLderiv.2) hRderiv.2
  have hLvalue : (∫ ω, L' 0 ω ∂P) = ∫ ω, Z ω i * F (Z ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [L', c]
  refine Eq.trans hLvalue.symm ?_
  refine Eq.trans hderivEq ?_
  rw [show R' 0 = fun ω =>
    ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * D (Z ω) j by
    funext ω
    simp [R'],
    integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
  · intro j hj
    exact (hDint j).const_mul _

end DOZZ.Proofs
