/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Order.Disjointed
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-!
# Brownian exponential-moment foundations

This module starts the Brownian foundation layer from the pinned finite-dimensional law API.
-/

/-- The raw natural filtration of a pointwise measurable real process. -/
def brownianRawFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) :
    MeasureTheory.Filtration ℝ≥0 mΩ where
  seq t := ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
  mono' := by
    intro s t hst
    refine iSup_le fun u => iSup_le fun hus => ?_
    exact le_iSup_of_le u (le_iSup_of_le (hus.trans hst) le_rfl)
  le' := by
    intro t
    refine iSup_le fun s => iSup_le fun _ => ?_
    exact (hB s).comap_le

/-- The past-process map generates precisely the raw natural sigma algebra. -/
theorem brownianHistorySigma_eq
    {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω) inferInstance =
      ⨆ u : ℝ≥0, ⨆ (_ : u ≤ s), MeasurableSpace.comap (B u) inferInstance := by
  rw [MeasurableSpace.comap_process_pi]
  apply le_antisymm
  · refine iSup_le fun u => ?_
    exact le_iSup_of_le _ (le_iSup_of_le u.2 le_rfl)
  · refine iSup_le fun u => iSup_le fun hus => ?_
    exact le_iSup_of_le ⟨u, hus⟩ le_rfl

/-- Each fixed-time exponential of a Brownian motion is integrable. -/
theorem brownian_exp_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℝ≥0) (θ c : ℝ) :
    Integrable (fun ω => Real.exp (θ * B t ω + c)) P := by
  have h := (hB.hasLaw_eval t).integrable_comp (integrable_exp_mul_gaussianReal θ)
  conv_lhs => equals fun ω => Real.exp c * Real.exp (θ * B t ω) =>
    funext ω
    rw [Real.exp_add]
    ring_nf
  fun_prop

/-- Every time marginal of the Brownian exponential martingale has mean one. -/
theorem brownian_exponential_expectation_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℝ≥0) (θ : ℝ) :
    ∫ ω, Real.exp (θ * B t ω - θ ^ 2 * t / 2) ∂P = 1 := by
  conv_lhs => rhs; equals fun ω => Real.exp (- (θ ^ 2 * t / 2)) * Real.exp (θ * B t ω) =>
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [integral_const_mul]
  conv_lhs => rhs; equals Real.exp (t * θ ^ 2 / 2) =>
    have := mgf_gaussianReal (hB.hasLaw_eval t) θ
    simpa [ProbabilityTheory.mgf] using this
  rw [← Real.exp_add]
  simp; ring

/-- The standard exponential Brownian process is a martingale for the raw natural filtration.
Pointwise measurability is stated explicitly because Mathlib's `IsBrownianReal` only records
almost-everywhere measurability of each evaluation. -/
theorem brownian_exponential_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (θ : ℝ) :
    MeasureTheory.Martingale
      (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2))
      (brownianRawFiltration B hmeas) P := by
  let 𝓕 := brownianRawFiltration B hmeas
  have hP : IsProbabilityMeasure P :=
    (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · intro t
    have hBt : Measurable[𝓕 t] (B t) := by
      apply Measurable.of_comap_le
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    have harg : Measurable[𝓕 t] (fun ω => θ * B t ω - θ ^ 2 * t / 2) := by
      fun_prop
    exact harg.exp.stronglyMeasurable
  · intro s t hst
    let d : ℝ≥0 := t - s
    let Xf : Ω → ℝ≥0 → ℝ := fun ω u => B (s + u) ω - B s ω
    let Xh : Ω → Set.Iic s → ℝ := fun ω u => B u ω
    let mF : MeasurableSpace Ω := MeasurableSpace.comap Xf inferInstance
    let mH : MeasurableSpace Ω := MeasurableSpace.comap Xh inferInstance
    let : MeasurableSpace Ω := mΩ
    let G : (ℝ≥0 → ℝ) → ℝ := fun f => Real.exp (θ * f d - θ ^ 2 * d / 2)
    let g : Ω → ℝ := G ∘ Xf
    let M : ℝ≥0 → Ω → ℝ := fun u ω =>
      Real.exp (θ * B u ω - θ ^ 2 * u / 2)
    have hsd : s + d = t := by
      exact add_tsub_cancel_of_le hst
    have hdist : (nndist (t : ℝ) (s : ℝ) : ℝ) = (d : ℝ) := by
      conv_lhs => rw [coe_nndist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))]
      exact (NNReal.coe_sub hst).symm
    have hpast : mH = 𝓕 s := by
      exact brownianHistorySigma_eq B s
    have hXfMeas : Measurable[mΩ] Xf := by
      fun_prop
    have hXhMeas : Measurable[mΩ] Xh := by
      fun_prop
    have hshift := hB.toIsPreBrownianReal.indepFun_shift s
    change IndepFun Xf Xh P at hshift
    have hInd : Indep mF mH P := hshift
    have hGMeas : Measurable G := by
      fun_prop
    have hgMeas : Measurable[mF] g := by
      exact hGMeas.comp (comap_measurable Xf)
    have hgStrong : StronglyMeasurable[mF] g := hgMeas.stronglyMeasurable
    have hfutureLe : mF ≤ mΩ := hXfMeas.comap_le
    have hpastLe : mH ≤ mΩ := hXhMeas.comap_le
    have hgCond : P[g | mH] =ᵐ[P] fun _ => P[g] :=
      condExp_indep_eq hfutureLe hpastLe hgStrong hInd
    have hgInt : Integrable g P := by
      have heq : g = fun ω => Real.exp (-(θ ^ 2 * (d : ℝ) / 2)) *
          Real.exp (θ * (B t ω - B s ω)) := by
        funext ω
        dsimp [g, G, Xf]
        rw [hsd, ← Real.exp_add]
        congr 1
        ring
      exact heq ▸ ((hB.toIsPreBrownianReal.hasLaw_sub t s).integrable_comp
        (integrable_exp_mul_gaussianReal
          θ)).const_mul _
    have hgMean : P[g] = 1 := by
      have heq : g = fun ω => Real.exp (-(θ ^ 2 * (d : ℝ) / 2)) *
          Real.exp (θ * (B t ω - B s ω)) := by
        funext ω
        dsimp [g, G, Xf]
        rw [hsd, ← Real.exp_add]
        congr 1
        ring
      rw [heq, integral_const_mul]
      conv_lhs => rhs; equals Real.exp (nndist (t : ℝ) (s : ℝ) * θ ^ 2 / 2) =>
        simpa [ProbabilityTheory.mgf, mul_comm] using mgf_gaussianReal (hB.toIsPreBrownianReal.hasLaw_sub t s) θ
      rw [hdist, ← Real.exp_add]
      simp; ring
    have hMsStrong : StronglyMeasurable[mH] (M s) := by
      rw [hpast]
      have hBs : Measurable[𝓕 s] (B s) := by
        apply Measurable.of_comap_le
        exact le_iSup_of_le s (le_iSup_of_le le_rfl le_rfl)
      have harg : Measurable[𝓕 s]
          (fun ω => θ * B s ω - θ ^ 2 * s / 2) := by
        fun_prop
      exact harg.exp.stronglyMeasurable
    have hMtInt : Integrable (M t) P := by
      simpa [M, sub_eq_add_neg] using
        brownian_exp_integrable hB.toIsPreBrownianReal t θ
          _
    have hfactor : (fun ω => M s ω * g ω) = M t := by
      funext ω
      dsimp [M, g, G, Xf]
      rw [hsd, ← Real.exp_add]
      congr 1
      rw [NNReal.coe_sub hst]
      ring
    have hprodInt : Integrable (fun ω => M s ω * g ω) P := by
      exact hfactor ▸ hMtInt
    have hpull := condExp_mul_of_stronglyMeasurable_left hMsStrong hprodInt hgInt
    have hcond : P[M t | mH] =ᵐ[P] M s := by
      calc
        P[M t | mH] =ᵐ[P] P[fun ω => M s ω * g ω | mH] :=
          condExp_congr_ae (ae_of_all P (congrFun hfactor.symm))
        _ =ᵐ[P] M s := by
          filter_upwards [hpull, hgCond] with ω hpullω hcondω
          erw [hpullω]
          change _ * _ = M s ω
          rw [hcondω, hgMean]
          ring
    simpa [M, hpast] using hcond

/-- Continuous-time optional stopping follows from a bounded approximation by countable-range
stopping times. This is the Vitali-convergence step: all approximating stopped values are
conditional expectations of one fixed terminal value, hence uniformly integrable. -/
theorem brownian_exponential_bounded_optional_stopping_of_approx
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (θ : ℝ) (T : ℝ≥0)
    (τ : Ω → ℝ≥0)
    (τn : ℕ → Ω → ℝ≥0)
    (hτnStop : ∀ n, MeasureTheory.IsStoppingTime
      (brownianRawFiltration B hmeas) (fun ω => (τn n ω : WithTop ℝ≥0)))
    (hτnT : ∀ n ω, τn n ω ≤ T)
    (hτnRange : ∀ n, (Set.range (fun ω => (τn n ω : WithTop ℝ≥0))).Countable)
    (hτnTendsto : ∀ᵐ ω ∂P, Tendsto (τn · ω) atTop (𝓝 (τ ω))) :
    ∫ ω, Real.exp (θ * B (τ ω) ω - θ ^ 2 * τ ω / 2) ∂P = 1 := by
  /- Optional stopping for any bounded countable-range stopping time of the raw filtration. This
uses Mathlib's optional-sampling theorem directly and is the approximation input for general
bounded times. -/
  have brownian_exponential_countable_range_optional_stopping (τ : Ω → WithTop ℝ≥0)
      (hτ : MeasureTheory.IsStoppingTime
        (brownianRawFiltration B hmeas) τ) (hτT : ∀ ω, τ ω ≤ T)
      (hτrange : (Set.range τ).Countable) :
      ∫ ω, MeasureTheory.stoppedValue
        (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2)) τ ω ∂P = 1 := by
    have hP :=
      (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
    have hM := brownian_exponential_martingale hB hmeas θ
    have hstop := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      hτ hτT hτrange
    exact integral_congr_ae hstop ▸ Eq.trans (integral_condExp (hτ.measurableSpace_le_of_le hτT)) (brownian_exponential_expectation_one hB.toIsPreBrownianReal T θ)
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (θ * B t ω - θ ^ 2 * t / 2)
  let F : ℕ → Ω → ℝ := fun n ω => M (τn n ω) ω
  let Fτ : Ω → ℝ := fun ω => M (τ ω) ω
  let 𝓕 := brownianRawFiltration B hmeas
  have hP :=
    (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hM := brownian_exponential_martingale hB hmeas θ
  have hMTInt : Integrable (M T) P := by
    simpa [M, sub_eq_add_neg] using
      brownian_exp_integrable hB.toIsPreBrownianReal T θ
        _
  let G : ℕ → Ω → ℝ := fun n => P[M T | (hτnStop n).measurableSpace]
  have hτnEval (n : ℕ) (ω : Ω) :
      (τn n ω : WithTop ℝ≥0).untopA = τn n ω := by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
    apply WithTop.coe_inj.mp
    exact WithTop.coe_untop _ WithTop.coe_ne_top
  have hStopped (n : ℕ) (ω : Ω) :
      MeasureTheory.stoppedValue M (fun ω => τn n ω) ω = F n ω := by
    unfold F MeasureTheory.stoppedValue
    rw [hτnEval]
  have hStopCE (n : ℕ) :
      (fun ω => MeasureTheory.stoppedValue M
        (fun ω => τn n ω) ω) =ᵐ[P] G n := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      _ (fun ω => by exact_mod_cast hτnT n ω) (hτnRange n)
  have hFG : ∀ n, G n =ᵐ[P] F n := by
    intro n
    filter_upwards [hStopCE n] with ω hω
    exact hω.symm.trans (hStopped n ω)
  have hUI := (hMTInt.uniformIntegrable_condExp fun n =>
    (hτnStop n).measurableSpace_le_of_le
      (fun ω => by exact_mod_cast hτnT n ω)).ae_eq hFG
  have hMcont : ∀ᵐ ω ∂P, Continuous (M · ω) := by
    filter_upwards [hB.cont] with ω hω
    exact Real.continuous_exp.comp (by fun_prop)
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (F · ω) atTop (𝓝 (Fτ ω)) := by
    filter_upwards [hMcont, hτnTendsto] with ω hω hτω
    exact hω.continuousAt.tendsto.comp hτω
  have hFInt : ∀ n, Integrable (F n) P := by
    intro n
    exact integrable_condExp.congr (hFG n)
  have hIntegralTendsto :=
    tendsto_integral_of_L1' Fτ (Filter.Eventually.of_forall hFInt) (by
      apply (tendstoInMeasure_iff_tendsto_Lp_finite
        (by norm_num) (by simp)
        (fun n => memLp_one_iff_integrable.mpr (hFInt n))
        (memLp_one_iff_integrable.mpr (hUI.integrable_of_ae_tendsto hF_tendsto))).mp
      exact ⟨tendstoInMeasure_of_tendsto_ae (fun n => hUI.aestronglyMeasurable n) hF_tendsto, hUI.1⟩)
  have hStopOne (n : ℕ) := brownian_exponential_countable_range_optional_stopping
      _ (hτnStop n)
      (fun ω => by exact_mod_cast hτnT n ω) (hτnRange n)
  have hFτMean := tendsto_nhds_unique hIntegralTendsto (funext hStopOne ▸ tendsto_const_nhds)
  assumption

/-- The dyadic mesh used to approximate bounded stopping times from above. -/
def brownianDyadicMesh (n : ℕ) : ℝ≥0 := (2 : ℝ≥0) ^ n

/-- Round a nonnegative time upward to the next dyadic mesh point. -/
def brownianDyadicCeiling {Ω : Type*} (τ : Ω → ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (Nat.ceil (τ ω * brownianDyadicMesh n) : ℝ≥0) / brownianDyadicMesh n

private lemma brownian_dyadic_ceiling_upper (x q : ℝ≥0) (hq : 0 < q) :
    Nat.ceil (x * q) / q ≤ x + q⁻¹ := by
  apply (div_le_iff₀ hq).2
  conv_rhs => rw [add_mul, inv_mul_cancel₀ hq.ne']
  refine le_trans ?_ (add_le_add (Nat.floor_le zero_le) le_rfl)
  exact_mod_cast Nat.ceil_le_floor_add_one _

private lemma brownian_dyadic_mesh_pos (n : ℕ) : 0 < brownianDyadicMesh n :=
  pow_pos (by norm_num) n

private lemma brownian_dyadic_mesh_ge_one (n : ℕ) : 1 ≤ brownianDyadicMesh n := one_le_pow₀ (by norm_num)

private lemma brownian_dyadic_mesh_inv_tendsto_zero :
    Tendsto (fun n => (brownianDyadicMesh n)⁻¹) atTop (𝓝 0) := by
  have hEq : (fun n => (brownianDyadicMesh n)⁻¹) = fun n => (1 / 2) ^ n := by
    funext n
    simp [brownianDyadicMesh, div_eq_mul_inv, inv_pow]
  exact hEq ▸ tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)

/-- The dyadic ceilings of a bounded stopping time have countable range, stay below `T+1`, and
converge pointwise to the stopping time. -/
theorem brownian_dyadicCeiling_properties
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0)
    (hτ : MeasureTheory.IsStoppingTime 𝓕 (fun ω => τ ω))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) :
    (∀ n, MeasureTheory.IsStoppingTime 𝓕
      (fun ω => brownianDyadicCeiling τ n ω)) ∧
    (∀ n ω, brownianDyadicCeiling τ n ω ≤ T + 1) ∧
    (∀ ω, Tendsto (brownianDyadicCeiling τ · ω) atTop (𝓝 (τ ω))) ∧
    (∀ n, (Set.range (fun ω =>
      (brownianDyadicCeiling τ n ω : WithTop ℝ≥0))).Countable) := by
  /- A bounded stopping time rounded upward to a dyadic mesh is again a stopping time. Its
sublevel event at `t` is the original stopping event at the largest mesh point not exceeding `t`. -/
  have brownian_dyadicCeiling_isStoppingTime (n : ℕ) :
      MeasureTheory.IsStoppingTime 𝓕
        (fun ω => brownianDyadicCeiling τ n ω) := by
    intro t
    let q := brownianDyadicMesh n
    let g := Nat.floor (t * q) / q
    have hq := brownian_dyadic_mesh_pos n
    rw [show {ω | (brownianDyadicCeiling τ n ω : WithTop ℝ≥0) ≤ t} =
      {ω | τ ω ≤ g} by
      ext ω
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      constructor
      · intro h
        have h₂ :=
          (Nat.le_floor_iff zero_le).2 (by exact_mod_cast (div_le_iff₀ hq).1 h)
        exact (le_div_iff₀ hq).2 (by exact_mod_cast (Nat.ceil_le.mp h₂))
      · intro h
        apply (div_le_iff₀ hq).2
        exact_mod_cast (Nat.le_floor_iff zero_le).1 ((Nat.ceil_le).2 (by exact_mod_cast (le_div_iff₀ hq).1 h))]
    apply 𝓕.mono (by
      apply (div_le_iff₀ hq).2
      exact_mod_cast Nat.floor_le zero_le)
    simpa only [WithTop.coe_le_coe] using hτ.measurableSet_le g
  refine ⟨(brownian_dyadicCeiling_isStoppingTime), ?_, ?_, ?_⟩
  · intro n ω
    let q := brownianDyadicMesh n
    have hq := brownian_dyadic_mesh_pos n
    have hq1 := brownian_dyadic_mesh_ge_one n
    refine le_trans (brownian_dyadic_ceiling_upper _ q hq) ?_
    exact le_trans (add_le_add (hτT ω) le_rfl) (add_le_add le_rfl (by
      have hdiv : 1 / q ≤ 1 := (div_le_iff₀ hq).2 (by simpa using hq1)
      simpa [div_eq_mul_inv] using hdiv))
  · intro ω
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add brownian_dyadic_mesh_inv_tendsto_zero)
    · intro n
      apply (le_div_iff₀ (brownian_dyadic_mesh_pos n)).2
      exact_mod_cast (Nat.le_ceil _)
    · intro n
      exact brownian_dyadic_ceiling_upper _ _
        (brownian_dyadic_mesh_pos n)
  · intro n
    let q := brownianDyadicMesh n
    apply Set.Countable.mono ?_ (Set.countable_range fun k : ℕ =>
      ((k / q : ℝ≥0) : WithTop ℝ≥0))
    rintro x ⟨ω, rfl⟩
    refine ⟨Nat.ceil (τ ω * q), ?_⟩
    rfl

/-- Optional stopping for the Brownian exponential martingale at every bounded stopping time of the
raw natural filtration. The proof uses upward dyadic approximation and uniform integrability of
conditional expectations of one fixed terminal value. -/
theorem brownian_exponential_bounded_optional_stopping
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (θ : ℝ) (T : ℝ≥0)
    (τ : Ω → ℝ≥0) (hτ : MeasureTheory.IsStoppingTime
      (brownianRawFiltration B hmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) :
    ∫ ω, Real.exp (θ * B (τ ω) ω - θ ^ 2 * τ ω / 2) ∂P = 1 := by
  obtain ⟨hτnStop, hτnT, hτnTendsto, hτnRange⟩ :=
    brownian_dyadicCeiling_properties _ τ hτ T hτT
  exact brownian_exponential_bounded_optional_stopping_of_approx
    hB hmeas θ _ τ
    _
    hτnStop hτnT hτnRange (Filter.Eventually.of_forall hτnTendsto)

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory Real Set

/-!
# Analytic bound for the drifted killed Gaussian kernel

The probability barrier estimates still need the reflection identity identifying the path event
with the killed kernel. This file proves the explicit Gaussian difference estimate used after that
identity, with its exact dependence on the barrier height and time.
-/

/-- The reflected Gaussian difference is nonnegative for a nonnegative endpoint and barrier. -/
theorem gaussianKernelDifference_nonneg
    (t y β : ℝ) (ht : 0 < t) (hy : 0 ≤ y) (hβ : 0 ≤ β) :
    0 ≤ exp (-((y - β) ^ 2 / (2 * t))) -
      exp (-((y + β) ^ 2 / (2 * t))) := by
  have hz : 0 ≤ 2 * y * β / t := by positivity
  have hexp : exp (-(2 * y * β / t)) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith)
  conv_rhs => rhs; equals exp (-((y - β) ^ 2 / (2 * t))) * exp (-(2 * y * β / t)) =>
    rw [← exp_add]
    congr 1
    field_simp
    ring
  bound

end DOZZ.Proofs

namespace DOZZ.Proofs

open Function MeasureTheory
open scoped ENNReal

/-!
# Joint integration against a finite measure parameter

This is a finite-measure building block for the random translation action on lateral measures.
It expresses a parameter-dependent integral through the product of a Dirac measure and the
varying finite measure, then extends from measurable indicators by `ennreal_induction`.
-/

/-- If `f` is jointly measurable, integrating its sections against a varying finite measure is
jointly measurable in the section parameter and the measure. -/
theorem measurable_lintegral_finiteMeasure_parameter
    {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    {f : X × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun z : X × FiniteMeasure β =>
      ∫⁻ y, f (z.1, y) ∂(z.2 : Measure β)) := by
  classical
  let diracFinite : X → FiniteMeasure X := fun x =>
    ⟨Measure.dirac x, MeasureTheory.isFiniteMeasure_dirac⟩
  have hdirac : Measurable diracFinite := by
    apply Measurable.subtype_mk
    exact Measure.measurable_dirac
  have hpair : Measurable (fun z : X × FiniteMeasure β => (diracFinite z.1, z.2)) := by
    fun_prop
  have hprodEval (s : Set (X × β)) (hs : MeasurableSet s) :
    Measurable (fun z : X × FiniteMeasure β =>
        ((diracFinite z.1).toMeasure.prod z.2.toMeasure) s) := by
    exact (Measure.measurable_coe hs).comp (Measurable.comp FiniteMeasure.measurable_fun_prod hpair)
  refine Measurable.ennreal_induction
    (motive := fun g : X × β → ℝ≥0∞ =>
      Measurable (fun z : X × FiniteMeasure β =>
        ∫⁻ y, g (z.1, y) ∂(z.2 : Measure β))) ?_ ?_ ?_ hf
  · intro c s hs
    have hsec (x : X) : MeasurableSet (Prod.mk x ⁻¹' s) :=
      hs.preimage (measurable_const.prodMk measurable_id)
    have hprodSection (x : X) (μ : FiniteMeasure β) :
        (Measure.dirac x).prod (μ : Measure β) s =
      (μ : Measure β) (Prod.mk x ⁻¹' s) := by
      rw [Measure.prod_apply hs]
      exact lintegral_dirac' x (measurable_measure_prodMk_left hs)
    have hformula (x : X) (μ : FiniteMeasure β) :
        ∫⁻ y, (s.indicator fun _ => c) (x, y) ∂(μ : Measure β) =
          c * ((Measure.dirac x).prod (μ : Measure β) s) := by
      simp only [← Set.indicator_comp_right]
      erw [lintegral_indicator_const (hsec x) c, hprodSection]
    have hmeas : Measurable (fun z : X × FiniteMeasure β =>
        c * ((Measure.dirac z.1).prod (z.2 : Measure β) s)) := by
      fun_prop
    measurability
  · rintro g k - hg hk hgm hkm
    simp only [Pi.add_apply]
    have hsection_meas (z : X × FiniteMeasure β) : Measurable (fun y : β => g (z.1, y)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    conv => rhs; equals fun z => (∫⁻ y, g (z.1, y) ∂(z.2 : Measure β)) +
      ∫⁻ y, k (z.1, y) ∂(z.2 : Measure β) =>
      funext z
      exact lintegral_add_left (hsection_meas z) _
    fun_prop
  · intro g hg hgmono hgm
    have hsection_meas (n : ℕ) (z : X × FiniteMeasure β) :
        Measurable (fun y : β => g n (z.1, y)) :=
      (hg n).comp (measurable_const.prodMk measurable_id)
    have hmono (z : X × FiniteMeasure β) : Monotone fun n y => g n (z.1, y) :=
      fun i j hij y => hgmono hij (z.1, y)
    conv => rhs; equals fun z => ⨆ n, ∫⁻ y, g n (z.1, y) ∂(z.2 : Measure β) =>
      funext z
      exact lintegral_iSup (hsection_meas · z) (hmono z)
    fun_prop

/-- Translation is jointly measurable on finite measures. The proof checks evaluations on
measurable sets and writes each evaluation as an integral of a jointly measurable indicator. -/
theorem measurable_translateFiniteMeasure :
    Measurable (fun z : ℝ × FiniteMeasure ℝ => z.2.map (· + z.1)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let integrand : ℝ × ℝ → ℝ≥0∞ := fun z => A.indicator (fun _ => 1) (z.2 + z.1)
  have hint := measurable_lintegral_finiteMeasure_parameter (f := integrand) (by fun_prop)
  have hEq (t : ℝ) (μ : FiniteMeasure ℝ) :
      ((μ : Measure ℝ).map (· + t)) A =
        ∫⁻ s, A.indicator (fun _ => 1) (s + t) ∂μ := by
    exact Measure.map_apply (by fun_prop : Measurable (fun s : ℝ => s + t)) hA ▸ (lintegral_indicator_one (hA.preimage (by fun_prop))).symm
  convert hint using 1
  funext z
  exact hEq _ _

/-- A bounded window used to approximate a locally finite measure on the line. -/
def translationWindow (n : ℕ) : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)

/-- Finiteness on the standard compact exhaustion of the real line. -/
def LocallyFiniteOnTranslationWindows (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, μ (translationWindow n) < ⊤

theorem measurableSet_locallyFiniteOnTranslationWindows :
    MeasurableSet {μ : Measure ℝ | LocallyFiniteOnTranslationWindows μ} := by
  conv => rhs; equals ⋂ n : ℕ, {μ | μ (translationWindow n) < ⊤} =>
    ext μ
    simp [LocallyFiniteOnTranslationWindows]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_Iio.preimage
    (Measure.measurable_coe measurableSet_Icc)

/-- A countable measurable partition of the line obtained by disjointizing the compact windows. -/
def translationShell (n : ℕ) : Set ℝ := disjointed translationWindow n

theorem translationShell_subset_window (n : ℕ) :
    translationShell n ⊆ translationWindow n :=
  disjointed_subset _ _

theorem translationShell_pairwise_disjoint :
    Pairwise (Disjoint on translationShell) :=
  disjoint_disjointed _

theorem translationShell_iUnion : (⋃ n, translationShell n) = Set.univ := by
  erw [iUnion_disjointed]
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine ⟨n, ?_⟩
  exact abs_le.mp (le_of_lt (by exact_mod_cast hn))

theorem measurableSet_translationShell (n : ℕ) : MeasurableSet (translationShell n) := by
  unfold translationShell
  rw [disjointed_eq_inter_compl]
  refine measurableSet_Icc.inter ?_
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro hi
  exact measurableSet_Icc.compl

/-- Restrict a measure to a measurable set, retaining it as a finite measure when the mass is
finite and using zero as a measurable fallback otherwise. -/
def finiteRestrictionOnSet (A : Set ℝ) (μ : Measure ℝ) : FiniteMeasure ℝ :=
  if h : μ A < ⊤ then
    ⟨μ.restrict A, (MeasureTheory.isFiniteMeasure_restrict).2 (ne_of_lt h)⟩
  else 0

theorem measurable_finiteRestrictionOnSet (A : Set ℝ) (hA : MeasurableSet A) :
    Measurable (finiteRestrictionOnSet A) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have heq : (fun μ => (finiteRestrictionOnSet A μ : Measure ℝ) s) =
      fun μ => if h : μ A < ⊤ then μ (s ∩ A) else 0 := by
    funext μ
    by_cases h : μ A < ⊤
    · simp [finiteRestrictionOnSet, h, Measure.restrict_apply hs]
    · simp [finiteRestrictionOnSet, h]
  exact heq ▸ Measurable.ite (measurableSet_Iio.preimage
    (Measure.measurable_coe hA)) (Measure.measurable_coe (hs.inter hA)) measurable_const

/-- A globally measurable extension of translation to locally finite measures. It is the sum of
the translated restrictions to a measurable disjoint exhaustion; on locally finite measures this
agrees with translating the original measure. -/
def locallyFiniteTranslation (z : ℝ × Measure ℝ) : Measure ℝ :=
  Measure.sum (fun n =>
    ((finiteRestrictionOnSet (translationShell n) z.2).map (fun s => s + z.1) : Measure ℝ)
  )

theorem measurable_locallyFiniteTranslation : Measurable locallyFiniteTranslation := by
  let terms : (ℝ × Measure ℝ) → ℕ → Measure ℝ := fun z n =>
    (finiteRestrictionOnSet (translationShell n) z.2).map (· + z.1)
  change Measurable (fun z => Measure.sum (terms z))
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hterm (n : ℕ) : Measurable (terms · n A) := by
    dsimp [terms]
    have hmap := measurable_translateFiniteMeasure.comp (measurable_fst.prodMk ((measurable_finiteRestrictionOnSet _ (measurableSet_translationShell n)).comp
      measurable_snd))
    exact (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp hmap)
  measurability

theorem locallyFiniteTranslation_eq_map
    (t : ℝ) (μ : Measure ℝ) (hμ : LocallyFiniteOnTranslationWindows μ) :
    locallyFiniteTranslation (t, μ) = μ.map (· + t) := by
  classical
  let D := translationShell
  have hfinite (n : ℕ) : μ (D n) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (translationShell_subset_window n))
    exact hμ n
  trans Measure.sum (fun n => (μ.restrict (D n)).map (· + t))
  · simp only [locallyFiniteTranslation, D]
    congr 1
    funext n
    rw [show finiteRestrictionOnSet (D n) μ =
      ⟨μ.restrict (D n), (MeasureTheory.isFiniteMeasure_restrict).2 (ne_of_lt (hfinite n))⟩ by
      apply Subtype.ext
      simp [finiteRestrictionOnSet, hfinite]]
    rfl
  refine Eq.trans (Measure.map_sum (Measurable.aemeasurable ?_)).symm ?_
  · fun_prop
  rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint measurableSet_translationShell,
    translationShell_iUnion, Measure.restrict_univ]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-!
# Local finiteness of the polar lateral projection

On a compact logarithmic-radius interval the radial Wick weight is bounded, since the radial
path is continuous. A finite plane measure therefore has finite projected mass on every bounded
interval. This is one carrier condition needed for the lateral GMC layer.
-/

/-- The polar projection of a finite source measure has finite mass on every compact interval.
The bound depends on the compact interval and the continuous radial path. -/
theorem lateralProjectedGMC_Icc_ne_top
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) [IsFiniteMeasure M]
    (a b : ℝ) :
    lateralProjectedGMC γ A M (Set.Icc a b) < ⊤ := by
  by_cases hab : a ≤ b
  · obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) (continuous_abs.comp A.continuous).continuousOn
    let K := |A s₀|
    let R := max |a| |b|
    let C := |γ| * K + |γ * Q γ| * R
    have hweight (x : ℂ)
        (hx : -Real.log ‖x‖ ∈ Set.Icc a b) :
        ENNReal.ofReal (if ‖x‖ = 0 then 0 else
          Real.exp (-γ * A (-Real.log ‖x‖) +
            γ * Q γ * |Real.log ‖x‖|)) ≤ ENNReal.ofReal (Real.exp C) := by
      by_cases hx0 : ‖x‖ = 0
      · simp [hx0]
      · have hs := hx
        have hAs : |A (-Real.log ‖x‖)| ≤ K := by
          simpa [K, Function.comp_apply] using (isMaxOn_iff.mp hmax) (-Real.log ‖x‖) hs
        have hlog : |Real.log ‖x‖| ≤ R := by
          have hlowR : -R ≤ -Real.log ‖x‖ := by
            dsimp [R]
            refine le_trans ?_ hs.1
            exact le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le a)
          have hupR : -Real.log ‖x‖ ≤ R := by
            simpa [R] using hs.2.trans ((le_abs_self b).trans (le_max_right _ _))
          simpa [abs_neg] using abs_le.mpr ⟨hlowR, hupR⟩
        have hexp : -γ * A (-Real.log ‖x‖) +
            γ * Q γ * |Real.log ‖x‖| ≤ C := by
          dsimp [C]
          refine le_trans (add_le_add (le_abs_self _) (le_abs_self _)) ?_
          simp
          gcongr
        have hexp' : Real.exp (-γ * A (-Real.log ‖x‖) +
              γ * Q γ * |Real.log ‖x‖|) ≤ Real.exp C :=
          Real.exp_le_exp.mpr hexp
        bound
    let ρ : ℂ → ℝ := fun x => -Real.log ‖x‖
    let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (if ‖x‖ = 0 then 0 else
      Real.exp (-γ * A (ρ x) + γ * Q γ * |Real.log ‖x‖|))
    have hρ : Measurable ρ := measurable_neg.comp (Real.measurable_log.comp measurable_norm)
    have hpre : MeasurableSet (ρ ⁻¹' Set.Icc a b) :=
      measurableSet_Icc.preimage hρ
    unfold lateralProjectedGMC
    rw [Measure.map_apply hρ measurableSet_Icc,
      withDensity_apply w hpre]
    exact lt_of_le_of_lt (by
      apply setLIntegral_mono' hpre
      intro x hx
      exact hweight x hx) (by
      rw [setLIntegral_const]
      finiteness)
  · have hρ : Measurable (fun x : ℂ => -Real.log ‖x‖) :=
      measurable_neg.comp (Real.measurable_log.comp measurable_norm)
    rw [lateralProjectedGMC, Measure.map_apply hρ measurableSet_Icc, Set.Icc_eq_empty hab]
    simp

/-- A finite random GMC source and any samplewise continuous radial path give the almost-sure
compact-interval finiteness clause of the lateral carrier. -/
theorem ae_lateralProjectedGMC_interval_ne_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (A : Ω → TwoSidedPath) (M : Ω → Measure ℂ)
    (hM : ∀ ω, IsFiniteMeasure (M ω)) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ,
      lateralProjectedGMC γ (A ω) (M ω) (Set.Icc a b) < ⊤ := Filter.Eventually.of_forall fun ω => @lateralProjectedGMC_Icc_ne_top γ (A ω) (M ω) (hM ω)

/-!
# Polar integral formula for the lateral projection

The lateral projection `DOZZ.lateralProjectedGMC` is a weighted pushforward under logarithmic
radius. This module records its exact annular-integral formula, which is the measure-theoretic
change of variables needed before identifying a polar GMC limit.
-/

/-- Integrating any nonnegative measurable test against the lateral projection is equivalent to
integrating its logarithmic-radius pullback against the plane GMC with the radial Wick weight.
This is the full weighted pushforward identity behind the interval formula above. -/
theorem lateralProjectedGMC_lintegral_eq
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ s, f s ∂lateralProjectedGMC γ A M =
      ∫⁻ x, (ENNReal.ofReal (if ‖x‖ = 0 then 0 else
        Real.exp (-γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖|)) *
          f (-Real.log ‖x‖)) ∂M := by
  let ρ : ℂ → ℝ := fun x => -Real.log ‖x‖
  let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (if ‖x‖ = 0 then 0 else
    Real.exp (-γ * A (ρ x) + γ * Q γ * |Real.log ‖x‖|))
  have hρ : Measurable ρ := measurable_neg.comp (Real.measurable_log.comp measurable_norm)
  have hw : Measurable w := by
    dsimp [w, ρ]
    apply ENNReal.measurable_ofReal.comp
    refine Measurable.ite ?_ measurable_const ?_
    · simp
    · fun_prop
  have hpull : Measurable (fun x => f (ρ x)) := hf.comp hρ
  change ∫⁻ s, f s ∂(M.withDensity w).map ρ =
    ∫⁻ x, (w x * f (ρ x)) ∂M
  rw [lintegral_map hf hρ, lintegral_withDensity_eq_lintegral_mul M hw hpull]
  rfl

/-!
# First moments of lateral GMC intervals

The lateral carrier `DOZZ.IsLateralGMCOf` already specifies its intensity. This file extracts the
exact interval mean and the corresponding uniform moment bound at order one; higher and negative
orders require the subcritical chaos estimates.
-/

/-!
# Positive lateral moments through order one

The exact first-moment intensity and the probability normalization imply all nonnegative moments
through order one by the concave-power form of Hölder's inequality. This gives a uniform strip of
the lateral interval moment theorem without invoking any higher-order chaos estimate.
-/

/-- On a probability space, the moment of order `q ∈ [0,1]` is bounded by the first moment to the
power `q`. -/
theorem lintegral_rpow_le_mean_rpow
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable X P) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫⁻ ω, X ω ^ q ∂P) ≤ (∫⁻ ω, X ω ∂P) ^ q := by
  simpa using ENNReal.lintegral_mul_norm_pow_le
    hX (measurable_const.aemeasurable : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) P)
    hq0 (by linarith) (by linarith : q + (1 - q) = 1)

/-!
# Normalization of the Williams maximum law

The reference measure in the Williams disintegration is the rate-`2ν` exponential law. This
module identifies its density with Mathlib's exponential distribution and records its probability
normalization.
-/

/-- The Brownian maximum reference density is Mathlib's exponential density at rate `2ν`. -/
theorem brownianMaximumReferenceLaw_eq_expMeasure (ν : ℝ) :
    brownianMaximumReferenceLaw ν = ProbabilityTheory.expMeasure (2 * ν) := by
  apply withDensity_congr_ae
  filter_upwards [MeasureTheory.volume.ae_ne 0] with x hx
  by_cases hxpos : 0 < x
  · simp [ProbabilityTheory.gammaPDF_eq, hxpos.le, hxpos]
  · have hxneg := lt_of_le_of_ne (le_of_not_gt hxpos) hx
    simp [ProbabilityTheory.gammaPDF_eq, not_lt.mpr hxneg.le, not_le_of_gt hxneg]

/-- The Williams reference law is a probability measure whenever the drift is positive. -/
theorem isProbabilityMeasure_brownianMaximumReferenceLaw {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (brownianMaximumReferenceLaw ν) := by
  rw [brownianMaximumReferenceLaw_eq_expMeasure]
  exact ProbabilityTheory.isProbabilityMeasure_expMeasure (by nlinarith)

/-!
# Reflection moment transport under joint-law equality

The unit-volume reflection moment is a function of the joint input law of the two conditioned
paths and the lateral measure. This file proves that transport statement; source-level uniqueness
of the lateral law and the conditioned path law remain separate inputs.
-/

/-- Evaluate the two-sided conditioned path and its lateral mass on a single joint input point. -/
def twoSidedReflectionMassInput (γ : ℝ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (Real.exp (γ *
    (if hs : 0 ≤ s then z.1.1 ⟨s, hs⟩ else z.1.2 ⟨-s, by linarith⟩))) ∂z.2

/-!
# Measurability of the reflection mass input

The two-sided exponential mass is integrated against a locally finite, generally infinite
measure. We partition the line into the disjoint compact shells already used for measurable
translation, integrate over finite restrictions, and sum the measurable pieces.
-/

/-- The joined value of a pair of continuous entrance paths at a signed time. -/
def reflectionPairValue (b : BrownianPath × BrownianPath) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then b.1 ⟨s, hs⟩ else b.2 ⟨-s, by linarith⟩

private theorem measurable_reflectionPairValue :
    Measurable (Function.uncurry reflectionPairValue) := by
  classical
  have heval : Measurable (fun z : (ℝ≥0 × BrownianPath) => z.2 z.1) :=
    by fun_prop
  let pos : (BrownianPath × BrownianPath) × ℝ → ℝ := fun z =>
    z.1.1 ⟨max z.2 0, le_max_right _ _⟩
  let neg : (BrownianPath × BrownianPath) × ℝ → ℝ := fun z =>
    z.1.2 ⟨max (-z.2) 0, le_max_right _ _⟩
  convert Measurable.ite (measurableSet_le measurable_const measurable_snd)
    (heval.comp ((by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
      ((⟨max z.2 0, le_max_right _ _⟩ : ℝ≥0), z.1.1)))) (heval.comp ((by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
      ((⟨max (-z.2) 0, le_max_right _ _⟩ : ℝ≥0), z.1.2)))) using 1
  funext z
  change (if hs : 0 ≤ z.2 then z.1.1 ⟨z.2, hs⟩ else
      z.1.2 ⟨-z.2, by linarith⟩) =
    (if 0 ≤ z.2 then pos z else neg z)
  grind

/-- The exponential integrand as a jointly measurable function of a path pair and signed time. -/
def reflectionMassInputIntegrand (γ : ℝ)
    (z : (BrownianPath × BrownianPath) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1 z.2))

/-- The contribution of one finite shell to the reflection mass input. -/
def reflectionMassInputShell (γ : ℝ) (n : ℕ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, reflectionMassInputIntegrand γ (z.1, s) ∂
    (finiteRestrictionOnSet (translationShell n) z.2 : Measure ℝ)

/-- Summing the shell contributions gives a measurable extension to arbitrary path-measure pairs. -/
def reflectionMassInputShellSum (γ : ℝ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∑' n, reflectionMassInputShell γ n z

theorem measurable_reflectionMassInputShell (γ : ℝ) (n : ℕ) :
    Measurable (reflectionMassInputShell γ n) := by
  exact (measurable_lintegral_finiteMeasure_parameter
    (by
        have hval := measurable_reflectionPairValue
        unfold reflectionMassInputIntegrand
        fun_prop)).comp (measurable_fst.prodMk ((measurable_finiteRestrictionOnSet _ (measurableSet_translationShell n)).comp
    measurable_snd))

/-- If the lateral measure is locally finite almost surely, the reflection mass input is
almost-everywhere measurable under its joint path-measure law. -/
theorem aemeasurable_reflectionMassInput_map_of_locallyFinite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ)
    (hpair : AEMeasurable pair P)
    (hlocal : ∀ᵐ ω ∂P, LocallyFiniteOnTranslationWindows (pair ω).2) :
    AEMeasurable (twoSidedReflectionMassInput γ) (P.map pair) := by
  have hlocalMap : ∀ᵐ z ∂P.map pair, LocallyFiniteOnTranslationWindows z.2 := by
    have hp : MeasurableSet {z : (BrownianPath × BrownianPath) × Measure ℝ |
        LocallyFiniteOnTranslationWindows z.2} :=
      measurableSet_locallyFiniteOnTranslationWindows.preimage measurable_snd
    rw [ae_map_iff hpair hp]
    exact hlocal
  have hEq : twoSidedReflectionMassInput γ =ᵐ[P.map pair]
      reflectionMassInputShellSum γ := by
    filter_upwards [hlocalMap] with z hz
    /- On measures finite on every compact translation window, the shell sum agrees with the full
reflection mass input. -/
    let f : ℝ → ℝ≥0∞ := fun s => reflectionMassInputIntegrand γ (z.1, s)
    have hfinite (n : ℕ) := lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hz n)
    have hshellMeasure (n : ℕ) :
        finiteRestrictionOnSet (translationShell n) z.2 =
          ⟨z.2.restrict (translationShell n),
            (MeasureTheory.isFiniteMeasure_restrict).2 (ne_of_lt (hfinite n))⟩ := by
      apply Subtype.ext
      simp [finiteRestrictionOnSet, hfinite]
    change (∫⁻ s, f s ∂z.2) = ∑' n, reflectionMassInputShell γ n z
    rw [← show Measure.sum (fun n => z.2.restrict (translationShell n)) = z.2 by
      rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint
        measurableSet_translationShell, translationShell_iUnion,
        Measure.restrict_univ],
      lintegral_sum_measure f _]
    apply tsum_congr
    intro n
    rw [reflectionMassInputShell, hshellMeasure n]
    rfl
  exact (Measurable.tsum (measurable_reflectionMassInputShell γ)).aemeasurable.congr hEq.symm

/-!
# Reflection moment transport with measurable input laws

The joint-law transport lemma only needs almost-everywhere measurability of the induced mass
moment. Reflection data provide this through their path measurability and the lateral measure's
almost-sure local finiteness, so the measurability premise can be discharged at the data boundary.
-/

/-- Joint input-law equality transports the reflection moment for reflection data without a
separate measurability premise on the mass functional. -/
theorem reflectionBarR_eq_of_joint_input_law_of_reflectionData
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (γ α : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (B' : Ω' → BrownianPath × BrownianPath) (Z' : Ω' → Measure ℝ)
    (hData : IsReflectionData P γ α B Z)
    (hData' : IsReflectionData P' γ α B' Z')
    (hLaw : P.map (fun ω => (B ω, Z ω)) = P'.map (fun ω => (B' ω, Z' ω))) :
    reflectionBarR P γ α B Z = reflectionBarR P' γ α B' Z' := by
  rcases hData with ⟨hB, hZ, _hInd⟩
  rcases hData' with ⟨hB', hZ', _hInd'⟩
  rcases hB with ⟨hB₁, hB₂, _hPathInd⟩
  rcases hB' with ⟨hB₁', hB₂', _hPathInd'⟩
  rcases hB₁ with ⟨hB₁m, _⟩
  rcases hB₂ with ⟨hB₂m, _⟩
  rcases hB₁' with ⟨hB₁'m, _⟩
  rcases hB₂' with ⟨hB₂'m, _⟩
  rcases hZ with ⟨_, _, _, hZm, hZlocal, _, _, _, _⟩
  rcases hZ' with ⟨_, _, _, hZ'm, _, _, _, _, _⟩
  let pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (B ω, Z ω)
  let pair' : Ω' → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (B' ω, Z' ω)
  have hBm : AEMeasurable B P := by
    have hp := hB₁m.prodMk hB₂m
    exact hp.congr (Eventually.of_forall fun ω => rfl)
  have hB'm : AEMeasurable B' P' := by
    exact (hB₁'m.prodMk hB₂'m).congr (Eventually.of_forall fun ω => rfl)
  have hpair := AEMeasurable.prodMk hBm hZm
  have hLocal : ∀ᵐ ω ∂P, LocallyFiniteOnTranslationWindows (Z ω) := by
    filter_upwards [hZlocal] with ω hω
    intro n
    simpa [LocallyFiniteOnTranslationWindows, translationWindow] using
      hω _ n
  have hMass := aemeasurable_reflectionMassInput_map_of_locallyFinite
    P γ pair hpair (by assumption)
  have hpow : Measurable (ENNReal.rpow · (reflectionExponent γ α)) :=
    ENNReal.continuous_rpow_const.measurable
  /- Equal joint laws of the Brownian pair and lateral measure give equal unit-volume reflection
moments, assuming the induced mass moment is a.e. measurable. -/
  have hMassMoment : AEMeasurable
    (fun z : (BrownianPath × BrownianPath) × Measure ℝ =>
      ENNReal.rpow (twoSidedReflectionMassInput γ z) (reflectionExponent γ α))
    (P.map (fun ω => (B ω, Z ω))) := by fun_prop
  apply congrArg ENNReal.toReal
  refine Eq.trans (lintegral_map' hMassMoment hpair).symm ?_
  rw [hLaw]
  exact lintegral_map' (by
    exact hLaw.symm ▸ hMassMoment) (AEMeasurable.prodMk hB'm hZ'm)

/-!
# Gaussian heat-kernel normalization identities

These identities reduce half-line Gaussian integrals to the full Gaussian mass by reflection.
They are the scalar integration layer for normalizing the explicit conditioned transition kernels.
-/

/-- The Brownian heat density is integrable for every positive time. -/
theorem integrable_brownianHeatDensity {t : ℝ} (ht : 0 < t) :
    Integrable (brownianHeatDensity t) (volume : Measure ℝ) := by
  have hcoef : 0 < 1 / (2 * t) := by positivity
  refine ((integrable_exp_neg_mul_sq hcoef).mul_const ((Real.sqrt (2 * Real.pi * t))⁻¹)).congr ?_
  filter_upwards [] with x
  unfold DOZZ.brownianHeatDensity Distrib.toMul
  grind

/-- The heat density has total mass one. -/
theorem integral_brownianHeatDensity {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, brownianHeatDensity t x = 1 := by
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  conv_lhs => rhs; equals (fun x => Real.exp (-(1 / (2 * t)) * x ^ 2) * (Real.sqrt (2 * Real.pi * t))⁻¹) =>
    funext x
    change (if 0 < t then Real.exp (-(x ^ 2) / (2 * t)) / Real.sqrt (2 * Real.pi * t)
        else 0) = _
    rw [ite_eq_left ht, div_eq_mul_inv]
    congr 1
    field_simp [ht.ne', hsqrt.ne']
  rw [integral_mul_const, integral_gaussian]
  field_simp

private theorem volume_map_add_right (a : ℝ) :
    volume.map (· + a) = volume :=
  Measure.IsAddRightInvariant.map_add_right_eq_self a

/-- Translating a heat density does not change its full-line integral. -/
theorem integral_brownianHeatDensity_translate {t a : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, brownianHeatDensity t (x + a) = 1 := by
  let e := (Homeomorph.addRight a).toMeasurableEquiv
  trans ∫ y : ℝ, brownianHeatDensity t y ∂volume.map e
  · symm
    exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integral_map _
  refine Eq.trans ?_ (integral_brownianHeatDensity ht)
  conv_lhs => arg 1; equals volume => exact volume_map_add_right a

/-- A reflected pair of translates of a normalized even density has total half-line mass one. -/
theorem integral_brownianHeatDensity_halfline_pair {t a : ℝ} (ht : 0 < t) :
    (∫ y in Set.Ioi 0, brownianHeatDensity t (y - a) ∂volume) +
      ∫ y in Set.Ioi 0, brownianHeatDensity t (y + a) ∂volume = 1 := by
  have hshiftInt : Integrable (fun y => brownianHeatDensity t (y - a))
      volume := by
    have hmapInt := integrable_brownianHeatDensity ht
    rw [← volume_map_add_right (-a)] at hmapInt
    exact (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt
  conv_lhs => rhs; equals ∫ y in Set.Iic 0, brownianHeatDensity t (y - a) ∂volume =>
    trans ∫ y in Set.Ioi 0, brownianHeatDensity t (-(y + a)) ∂volume
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp [brownianHeatDensity, ht]
      ring
    simpa [sub_eq_add_neg, add_comm] using
      (integral_comp_neg_Ioi (f := fun y => brownianHeatDensity t (y - a)) 0)
  rw [add_comm _ _]
  trans ∫ y : ℝ, brownianHeatDensity t (y - a)
  · simpa using integral_add_compl
     
      measurableSet_Iic hshiftInt
  simpa [sub_eq_add_neg] using
    integral_brownianHeatDensity_translate ht

/-!
# Normalization of the explicit conditioned transition kernel

The positive-drift transition density is expanded into four translated Gaussian terms. Pairing
the two terms with opposite shifts gives its total mass by the half-line Gaussian identity.
-/

/-- Completing the square shifts a heat density by the Gaussian exponential tilt. -/
theorem brownianHeatDensity_tilt {t ν z : ℝ} (ht : 0 < t) :
    Real.exp (ν * z - ν ^ 2 * t / 2) * brownianHeatDensity t z =
      brownianHeatDensity t (z - ν * t) := by
  have hden : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  simp only [brownianHeatDensity, ht, ite_true]
  field_simp [hden]
  rw [← Real.exp_add, Real.exp_injective.eq_iff]
  field_simp; ring

private theorem brownianHeatDensity_shift_exp {t ν z : ℝ} (ht : 0 < t) :
    Real.exp (-2 * ν * z) * brownianHeatDensity t (z - ν * t) =
      brownianHeatDensity t (z + ν * t) := by
  have hden : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  simp only [brownianHeatDensity, ht, ite_true]
  field_simp [hden]
  rw [← Real.exp_add, Real.exp_injective.eq_iff]
  field_simp; ring

private theorem integrable_brownianHeatDensity_translate {t a : ℝ} (ht : 0 < t) :
    Integrable (fun y => brownianHeatDensity t (y + a)) volume := by
  have hmapInt : Integrable (brownianHeatDensity t)
      (volume.map (· + a)) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
    exact integrable_brownianHeatDensity ht
  exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt

/-- For positive drift and positive start, the explicit transition density integrates to one. -/
theorem conditionedPositiveTransitionDensity_integral_eq_one_pos
    {ν t x : ℝ} (hν : 0 < ν) (ht : 0 < t) (hx : 0 < x) :
    ∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x y
      ∂volume = 1 := by
  have hH : conditionedH ν x = 1 - Real.exp (-2 * ν * x) := by
    simp [conditionedH, hν.ne']
  have hexpansion : ∀ y : ℝ, 0 < y →
      conditionedPositiveTransitionDensity ν t x y =
        (brownianHeatDensity t (y - (x + ν * t)) -
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
          brownianHeatDensity t (y + (x + ν * t))) /
          conditionedH ν x := by
    intro y hy
    have htilt₁ := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y - x) ht
    have htilt₂ := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y + x) ht
    have hshift₁ := brownianHeatDensity_shift_exp (t := t) (ν := ν) (z := y - x) ht
    have hshift₂ := brownianHeatDensity_shift_exp (t := t) (ν := ν) (z := y + x) ht
    have hfactor₂ : Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
        brownianHeatDensity t (y + x) =
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y + x - ν * t) := by
      conv_lhs => arg 1; arg 1; equals (-2 * ν * x) + (ν * (y + x) - ν ^ 2 * t / 2) => ring
      rw [Real.exp_add]
      rw [mul_assoc, htilt₂]
    have hcross₁ : Real.exp (-2 * ν * y) *
        brownianHeatDensity t (y - x - ν * t) =
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y - x + ν * t) := by
      conv_lhs => lhs; rhs; equals (-2 * ν * x) + (-2 * ν * (y - x)) => ring
      rw [Real.exp_add, mul_assoc, hshift₁]
    have hcross₂ : Real.exp (-2 * ν * (x + y)) *
        brownianHeatDensity t (y + x - ν * t) =
          brownianHeatDensity t (y + x + ν * t) := by
      grind
    have htilt₁' : Real.exp (ν * y - ν * x - ν ^ 2 * t / 2) *
        brownianHeatDensity t (y - x) =
          brownianHeatDensity t (y - (x + ν * t)) := by
      trans brownianHeatDensity t (y - x - ν * t)
      · refine Eq.trans ?_ htilt₁
        ring
      ring
    have hfactor₂' : Real.exp (ν * y - ν * x - ν ^ 2 * t / 2) *
        brownianHeatDensity t (y + x) =
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) := by
      trans Real.exp (-2 * ν * x) * brownianHeatDensity t (y + x - ν * t)
      · refine Eq.trans ?_ hfactor₂
        ring
      ring
    have hcross₁' : brownianHeatDensity t (y - x - ν * t) * Real.exp (-2 * ν * y) =
        Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) := by
      grind
    have hcross₂' : Real.exp (-2 * ν * x) *
        brownianHeatDensity t (y + x - ν * t) * Real.exp (-2 * ν * y) =
        brownianHeatDensity t (y + x + ν * t) := by
      trans Real.exp (-2 * ν * x + -2 * ν * y) *
        brownianHeatDensity t (y + x - ν * t)
      · rw [Real.exp_add]
        ring
      refine Eq.trans ?_ hcross₂
      ring
    have hcrossA : brownianHeatDensity t (y - (x + ν * t)) * Real.exp (-2 * ν * y) =
        Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) := by
      grind
    have hcrossD : Real.exp (-2 * ν * x) *
        brownianHeatDensity t (y + (x - ν * t)) * Real.exp (-2 * ν * y) =
          brownianHeatDensity t (y + (x + ν * t)) := by
      trans brownianHeatDensity t (y + x + ν * t)
      · refine Eq.trans ?_ hcross₂'
        ring
      ring
    rw [conditionedPositiveTransitionDensity,
      ite_eq_left (show 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y by grind)]
    rw [hH, show conditionedH ν y = 1 - Real.exp (-2 * ν * y) by
      simp [conditionedH, hν.ne']]
    simp only [mul_sub, sub_mul, mul_one, htilt₁', hfactor₂', hcrossA, hcrossD]
    ring
  have hAint : Integrable (fun y : ℝ => brownianHeatDensity t (y - (x + ν * t)))
      (volume : Measure ℝ) := by
    simpa only [sub_eq_add_neg] using
      integrable_brownianHeatDensity_translate (t := t) ht
  have hBint : Integrable (fun y : ℝ => brownianHeatDensity t (y + (x - ν * t)))
      (volume : Measure ℝ) :=
    integrable_brownianHeatDensity_translate (t := t) ht
  have hCint : Integrable (fun y : ℝ => brownianHeatDensity t (y - (x - ν * t)))
      (volume : Measure ℝ) := by
    simpa only [sub_eq_add_neg] using
      integrable_brownianHeatDensity_translate (t := t) ht
  have hDint : Integrable (fun y : ℝ => brownianHeatDensity t (y + (x + ν * t)))
      (volume : Measure ℝ) :=
    integrable_brownianHeatDensity_translate (t := t) ht
  have hA : IntegrableOn (fun y : ℝ => brownianHeatDensity t (y - (x + ν * t)))
      (Set.Ioi 0) (volume : Measure ℝ) := hAint.integrableOn
  have hB : IntegrableOn (fun y : ℝ => brownianHeatDensity t (y + (x - ν * t)))
      (Set.Ioi 0) volume := hBint.integrableOn
  have hC : IntegrableOn (fun y : ℝ => brownianHeatDensity t (y - (x - ν * t)))
      (Set.Ioi 0) volume := hCint.integrableOn
  have hD : IntegrableOn (fun y : ℝ => brownianHeatDensity t (y + (x + ν * t)))
      (Set.Ioi 0) volume := hDint.integrableOn
  have hsum :
      (∫ y in Set.Ioi 0, brownianHeatDensity t (y - (x + ν * t)) ∂volume) +
        ∫ y in Set.Ioi 0, brownianHeatDensity t (y + (x + ν * t)) ∂volume = 1 :=
    integral_brownianHeatDensity_halfline_pair ht
  have hsum' :
      (∫ y in Set.Ioi 0, brownianHeatDensity t (y - (x - ν * t)) ∂volume) +
        ∫ y in Set.Ioi 0, brownianHeatDensity t (y + (x - ν * t)) ∂volume = 1 :=
    integral_brownianHeatDensity_halfline_pair ht
  have hB' : IntegrableOn (fun y : ℝ => Real.exp (-2 * ν * x) *
      brownianHeatDensity t (y + (x - ν * t))) (Set.Ioi 0) volume :=
    hB.const_mul _
  have hC' : IntegrableOn (fun y : ℝ => Real.exp (-2 * ν * x) *
      brownianHeatDensity t (y - (x - ν * t))) (Set.Ioi 0) volume :=
    hC.const_mul _
  have hsum'' :
      (∫ y in Set.Ioi 0, brownianHeatDensity t (y + (x - ν * t)) ∂volume) +
        ∫ y in Set.Ioi 0, brownianHeatDensity t (y - (x - ν * t)) ∂volume = 1 := by
    rw [add_comm]
    exact hsum'
  have hlin :
      (∫ y in Set.Ioi 0, (brownianHeatDensity t (y - (x + ν * t)) -
        Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
        Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
        brownianHeatDensity t (y + (x + ν * t))) ∂volume) =
        1 - Real.exp (-2 * ν * x) := by
    trans ∫ y in Set.Ioi 0,
      (brownianHeatDensity t (y - (x + ν * t)) +
        brownianHeatDensity t (y + (x + ν * t)) -
        Real.exp (-2 * ν * x) *
          (brownianHeatDensity t (y + (x - ν * t)) +
            brownianHeatDensity t (y - (x - ν * t)))) ∂volume
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      ring
    refine Eq.trans (integral_sub (hA.add hD) ((hB.add hC).const_mul _)) ?_
    rw [integral_add hA hD, integral_const_mul, integral_add hB hC]
    grind
  have hint :
      (∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x y
        ∂volume) =
          (∫ y in Set.Ioi 0,
          (brownianHeatDensity t (y - (x + ν * t)) -
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
            brownianHeatDensity t (y + (x + ν * t))) / conditionedH ν x ∂volume) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact hexpansion y hy
  have hscale :
      (∫ y in Set.Ioi 0,
        (brownianHeatDensity t (y - (x + ν * t)) -
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
          Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
          brownianHeatDensity t (y + (x + ν * t))) / conditionedH ν x
        ∂volume) =
        (∫ y in Set.Ioi 0,
          brownianHeatDensity t (y - (x + ν * t)) -
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
            brownianHeatDensity t (y + (x + ν * t)) ∂volume) /
          conditionedH ν x := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
  have hHpos : 0 < conditionedH ν x := by
    rw [hH]
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    have hmul : 0 < 2 * ν * x := mul_pos (mul_pos (by norm_num) hν) hx
    have harg : -2 * ν * x = -(2 * ν * x) := by ring
    simpa using neg_lt_zero.mpr hmul
  have hHpos' : 0 < 1 - Real.exp (-(2 * ν * x)) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) hν) hx)
  grind

end DOZZ.Proofs
