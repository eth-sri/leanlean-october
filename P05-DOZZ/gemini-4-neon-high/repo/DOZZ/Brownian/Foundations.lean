/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Martingale.OptionalSampling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The raw natural filtration of a pointwise measurable real process. -/
def brownianRawFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) :
    MeasureTheory.Filtration ℝ≥0 mΩ where
  seq t := ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
  mono' _ _ hst := iSup_le fun u => iSup_le fun hus => le_iSup_of_le u (le_iSup_of_le (hus.trans hst) le_rfl)
  le' _ := iSup_le fun s => iSup_le fun _ => (hB s).comap_le

/-- The past-process map generates precisely the raw natural sigma algebra. -/
theorem brownianHistorySigma_eq {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω) inferInstance =
      ⨆ u : ℝ≥0, ⨆ (_ : u ≤ s), MeasurableSpace.comap (B u) inferInstance := by
  rw [MeasurableSpace.comap_process_pi]
  exact le_antisymm (iSup_le fun u => le_iSup_of_le u.1 (le_iSup_of_le u.2 le_rfl))
    (iSup_le fun u => iSup_le fun hus => le_iSup_of_le (⟨u, hus⟩ : Set.Iic s) le_rfl)

/-- Every time marginal of the Brownian exponential martingale has mean one. -/
theorem brownian_exponential_expectation_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) (θ : ℝ) :
    ∫ ω, Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2) ∂P = 1 := by
  have hmoment : ∫ ω, Real.exp (θ * B t ω) ∂P = Real.exp ((t : ℝ) * θ ^ 2 / 2) := by
    simpa [ProbabilityTheory.mgf] using mgf_gaussianReal (hB.hasLaw_eval t) θ
  rw [show (fun ω => Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2)) =
      fun ω => Real.exp (-(θ ^ 2 * (t : ℝ) / 2)) * Real.exp (θ * B t ω) from
      funext fun ω => by rw [← Real.exp_add]; congr 1; ring,
    integral_const_mul, hmoment, ← Real.exp_add]
  simp; ring

/-- The dyadic mesh used to approximate bounded stopping times from above. -/
def brownianDyadicMesh (n : ℕ) : ℝ≥0 := (2 : ℝ≥0) ^ n

/-- Round a nonnegative time upward to the next dyadic mesh point. -/
noncomputable def brownianDyadicCeiling {Ω : Type*} (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (Nat.ceil (τ ω * brownianDyadicMesh n) : ℝ≥0) / brownianDyadicMesh n

/-- The dyadic ceilings of a bounded stopping time have countable range, stay below `T+1`, and
converge pointwise to the stopping time. -/
theorem brownian_dyadicCeiling_properties
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : MeasureTheory.IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) :
    (∀ n, MeasureTheory.IsStoppingTime 𝓕 (fun ω => (brownianDyadicCeiling τ n ω : WithTop ℝ≥0))) ∧
    (∀ n ω, brownianDyadicCeiling τ n ω ≤ T + 1) ∧
    (∀ ω, Tendsto (fun n => brownianDyadicCeiling τ n ω) atTop (𝓝 (τ ω))) ∧
    (∀ n, (Set.range (fun ω => (brownianDyadicCeiling τ n ω : WithTop ℝ≥0))).Countable) := by
  have hpos (n : ℕ) : 0 < brownianDyadicMesh n := pow_pos (by norm_num : (0 : ℝ≥0) < 2) n
  have hlo (n : ℕ) (ω : Ω) : τ ω ≤ brownianDyadicCeiling τ n ω :=
    (le_div_iff₀ (hpos n)).2 (by exact_mod_cast Nat.le_ceil _)
  have hup (n : ℕ) (ω : Ω) : brownianDyadicCeiling τ n ω ≤ τ ω + (brownianDyadicMesh n)⁻¹ :=
    (div_le_iff₀ (hpos n)).2 (by
      rw [add_mul, inv_mul_cancel₀ (hpos n).ne']
      exact (show (Nat.ceil (τ ω * brownianDyadicMesh n) : ℝ≥0) ≤ (Nat.floor (τ ω * brownianDyadicMesh n) : ℝ≥0) + 1 by
        exact_mod_cast Nat.ceil_le_floor_add_one _).trans (add_le_add (Nat.floor_le zero_le) le_rfl))
  refine ⟨fun n t => ?_, fun n ω => ?_, fun ω => ?_, fun n => ?_⟩
  · let q := brownianDyadicMesh n; let g := (Nat.floor (t * q) : ℝ≥0) / q
    have hg : g ≤ t := (div_le_iff₀ (hpos n)).2 (by exact_mod_cast Nat.floor_le zero_le)
    rw [show {ω | (brownianDyadicCeiling τ n ω : WithTop ℝ≥0) ≤ t} = {ω | τ ω ≤ g} from Set.ext fun ω => by
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, brownianDyadicCeiling]
      exact ⟨fun h => (le_div_iff₀ (hpos n)).2 (by exact_mod_cast Nat.ceil_le.mp ((Nat.le_floor_iff zero_le).2 (by exact_mod_cast (div_le_iff₀ (hpos n)).1 h))),
        fun h => (div_le_iff₀ (hpos n)).2 (by exact_mod_cast (Nat.le_floor_iff zero_le).1 (Nat.ceil_le.2 (by exact_mod_cast (le_div_iff₀ (hpos n)).1 h)))⟩]
    exact 𝓕.mono hg _ (by simpa only [WithTop.coe_le_coe] using hτ.measurableSet_le g)
  · have hInv : (brownianDyadicMesh n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))
    exact (hup n ω).trans (add_le_add (hτT ω) hInv)
  · have hδ : Tendsto (fun n : ℕ => (brownianDyadicMesh n)⁻¹) atTop (𝓝 0) := by
      rw [show (fun n : ℕ => (brownianDyadicMesh n)⁻¹) = fun n => (1 / 2 : ℝ≥0) ^ n from
        funext fun n => by simp [brownianDyadicMesh, div_eq_mul_inv, inv_pow]]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add hδ) (hlo · ω) (hup · ω)
  · refine (Set.countable_range fun k : ℕ => (((k : ℝ≥0) / brownianDyadicMesh n : ℝ≥0) : WithTop ℝ≥0)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨Nat.ceil (τ ω * brownianDyadicMesh n), rfl⟩

/-- Optional stopping for the Brownian exponential martingale at every bounded stopping time of the
raw natural filtration. -/
theorem brownian_exponential_bounded_optional_stopping
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (θ : ℝ) (T : ℝ≥0)
    (τ : Ω → ℝ≥0) (hτ : MeasureTheory.IsStoppingTime
      (brownianRawFiltration B hmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτT : ∀ ω, τ ω ≤ T) :
    ∫ ω, Real.exp (θ * B (τ ω) ω - θ ^ 2 * ((τ ω : ℝ)) / 2) ∂P = 1 := by
  let _ : IsProbabilityMeasure P := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let 𝓕 := brownianRawFiltration B hmeas
  let M : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2)
  have hMexpInt (t : ℝ≥0) : Integrable (M t) P := by
    rw [show M t = fun ω => Real.exp (-(θ ^ 2 * (t : ℝ) / 2)) * Real.exp (θ * B t ω) from
      funext fun ω => by dsimp [M]; rw [← Real.exp_add]; congr 1; ring]
    exact ((hB.toIsPreBrownianReal.hasLaw_eval t).integrable_comp (integrable_exp_mul_gaussianReal θ)).const_mul _
  have hMstrong (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (M t) := by
    have hBt : Measurable[𝓕 t] (B t) := Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl))
    exact (by fun_prop : Measurable[𝓕 t] fun ω => θ * B t ω - θ ^ 2 * (t : ℝ) / 2).exp.stronglyMeasurable
  have hM : MeasureTheory.Martingale M 𝓕 P := ⟨hMstrong, fun s t hst => by
    let d : ℝ≥0 := t - s
    let Xf : Ω → ℝ≥0 → ℝ := fun ω u => B (s + u) ω - B s ω
    let Xh : Ω → Set.Iic s → ℝ := fun ω u => B u ω
    let G : (ℝ≥0 → ℝ) → ℝ := fun f => Real.exp (θ * f d - θ ^ 2 * (d : ℝ) / 2)
    let g : Ω → ℝ := G ∘ Xf
    have hsd : s + d = t := add_tsub_cancel_of_le hst
    have hpast : MeasurableSpace.comap Xh inferInstance = 𝓕 s := brownianHistorySigma_eq B s
    have hdist : (nndist (t : ℝ) (s : ℝ) : ℝ) = (d : ℝ) := by
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)), NNReal.coe_sub hst]
    have hgEq : g = fun ω => Real.exp (-(θ ^ 2 * (d : ℝ) / 2)) * Real.exp (θ * (B t ω - B s ω)) :=
      funext fun ω => by dsimp [g, G, Xf]; rw [hsd, ← Real.exp_add]; congr 1; ring
    have hgInt : Integrable g P := hgEq ▸ ((hB.toIsPreBrownianReal.hasLaw_sub t s).integrable_comp
      (integrable_exp_mul_gaussianReal θ)).const_mul _
    have hgMean : P[g] = 1 := by
      have hmgf : ∫ ω, Real.exp (θ * (B t ω - B s ω)) ∂P = Real.exp ((nndist (t : ℝ) (s : ℝ) : ℝ) * θ ^ 2 / 2) := by
        simpa [ProbabilityTheory.mgf, mul_comm] using mgf_gaussianReal (hB.toIsPreBrownianReal.hasLaw_sub t s) θ
      rw [hgEq, integral_const_mul, hmgf, hdist, ← Real.exp_add]; simp; ring
    have hfactor : M s * g = M t := funext fun ω => by
      change M s ω * g ω = M t ω
      dsimp [M, g, G, Xf]; rw [hsd, ← Real.exp_add]; congr 1; dsimp [d]; rw [NNReal.coe_sub hst]; ring
    have hgCond : P[g | 𝓕 s] =ᵐ[P] fun _ => P[g] := hpast ▸
      condExp_indep_eq (measurable_pi_iff.mpr fun u => (hmeas (s + u)).sub (hmeas s)).comap_le
        (measurable_pi_iff.mpr fun u : Set.Iic s => hmeas u.1).comap_le
        ((by fun_prop : Measurable G).comp (comap_measurable Xf)).stronglyMeasurable
        (hB.toIsPreBrownianReal.indepFun_shift s)
    have hpull := condExp_mul_of_stronglyMeasurable_left (hMstrong s) (hfactor ▸ hMexpInt t) hgInt
    refine (condExp_congr_ae (ae_of_all P fun ω => congrFun hfactor.symm ω)).trans ?_
    filter_upwards [hpull, hgCond] with ω h1 h2
    rw [h1]; change M s ω * P[g | 𝓕 s] ω = _; rw [h2, hgMean]; ring⟩
  obtain ⟨hτnStop, hτnT, hτnTendsto, hτnRange⟩ := brownian_dyadicCeiling_properties 𝓕 τ hτ T hτT
  let F : ℕ → Ω → ℝ := fun n ω => M (brownianDyadicCeiling τ n ω) ω
  let Fτ : Ω → ℝ := fun ω => M (τ ω) ω
  let G : ℕ → Ω → ℝ := fun n ω => P[M (T + 1) | (hτnStop n).measurableSpace] ω
  have hStopped (n : ℕ) (ω : Ω) : MeasureTheory.stoppedValue M (fun ω => (brownianDyadicCeiling τ n ω : WithTop ℝ≥0)) ω = F n ω := by
    change M ((brownianDyadicCeiling τ n ω : WithTop ℝ≥0).untopA) ω = M _ ω
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.coe_inj.mp (WithTop.coe_untop _ WithTop.coe_ne_top)]
  have hFG (n : ℕ) : G n =ᵐ[P] F n :=
    (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτnStop n) (fun ω => by exact_mod_cast hτnT n ω) (hτnRange n)).mono
      fun ω hω => hω.symm.trans (hStopped n ω)
  have hUI : UniformIntegrable F 1 P :=
    ((hMexpInt (T + 1)).uniformIntegrable_condExp fun n => (hτnStop n).measurableSpace_le_of_le fun ω => by exact_mod_cast hτnT n ω).ae_eq hFG
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Fτ ω)) :=
    hB.cont.mono fun ω hω => (Real.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ≥0 => θ * B t ω - θ ^ 2 * (t : ℝ) / 2)).continuousAt.tendsto.comp (hτnTendsto ω)
  have hFInt (n : ℕ) : Integrable (F n) P := integrable_condExp.congr (hFG n)
  have hLp : Tendsto (fun n => eLpNorm (F n - Fτ) 1 P) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_tendsto_Lp_finite (p := (1 : ℝ≥0∞)) (by norm_num) (by simp)
      (fun n => memLp_one_iff_integrable.mpr (hFInt n)) (memLp_one_iff_integrable.mpr (hUI.integrable_of_ae_tendsto hF_tendsto))).mp
      ⟨tendstoInMeasure_of_tendsto_ae (fun n => hUI.aestronglyMeasurable n) hF_tendsto, hUI.1⟩
  have hStopOne (n : ℕ) : ∫ ω, F n ω ∂P = 1 :=
    (integral_congr_ae (hFG n).symm).trans ((integral_condExp ((hτnStop n).measurableSpace_le_of_le fun ω => by exact_mod_cast hτnT n ω)).trans
      (brownian_exponential_expectation_one hB.toIsPreBrownianReal (T + 1) θ))
  exact tendsto_nhds_unique (tendsto_integral_of_L1' Fτ (Eventually.of_forall hFInt) hLp)
    (by simp [hStopOne])

end DOZZ.Proofs

end
