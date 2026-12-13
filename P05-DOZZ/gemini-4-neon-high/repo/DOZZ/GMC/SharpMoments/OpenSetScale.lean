/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Exact affine scaling of open-set masses -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

/-- A continuous cutoff increasing to the indicator of an open set `U`. It vanishes off `U` and
saturates at `1` once the distance to `Uᶜ` exceeds `1 / n`. -/
noncomputable def openSetApproxFun (U : Set ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  min 1 ((n : ℝ) * Metric.infDist x Uᶜ)

theorem openSetApproxFun_continuous (U : Set ℂ) (n : ℕ) :
    Continuous (openSetApproxFun U n) := by
  unfold openSetApproxFun; fun_prop

theorem openSetApproxFun_bounds (U : Set ℂ) (n : ℕ) (x : ℂ) :
    0 ≤ openSetApproxFun U n x ∧ openSetApproxFun U n x ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg), min_le_left _ _⟩

theorem openSetApproxFun_eq_zero_of_notMem {U : Set ℂ} {x : ℂ} (hx : x ∉ U) (n : ℕ) :
    openSetApproxFun U n x = 0 := by
  simp [openSetApproxFun, Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)]

/-- A subset of a closed ball has nonempty complement. -/
theorem openSetScale_compl_nonempty {R : ℝ} {U : Set ℂ} (hUR : U ⊆ Metric.closedBall 0 R) :
    Uᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℂ R
  exact ⟨x, fun hxU => absurd (by simpa using hUR hxU) (not_le_of_gt hx)⟩

/-- Compactly supported test integrals of an `IsGMCOf` version are a.e. measurable, since they are
limits in measure of the measurable cutoff test integrals. -/
theorem openSetScale_test_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : MeasurableSet K) (hKunit : ∀ x ∈ K, ‖x‖ ≤ 1)
    (f : BoundedContinuousFunction ℂ ℝ) (hfzero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  have ht : TendstoInMeasure P (fun (n : ℕ) ω => ∫ x, f x ∂regularizedGMC P Xc γ (n : ℝ) ω) atTop
      (fun ω => ∫ x, f x ∂M ω) := (hMlim f).comp tendsto_natCast_atTop_atTop
  exact ht.aemeasurable fun n : ℕ =>
    regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ (n : ℝ) K hK hKunit f f.continuous.measurable hfzero

/-- Exact scaling of the `p`th moment of the mass of an open set `U ⊆ closedBall 0 R` under the
affine map `y ↦ a + c • y`, for every `IsGMCOf` version and every real order. -/
theorem gmc_affine_openSet_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {a : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (U : Set ℂ) (hU : IsOpen U) (hUR : U ⊆ Metric.closedBall 0 R) (p : ℝ) :
    gmcMassMoment P M ((fun y => a + c • y) '' U) p =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        gmcMassMoment P M U p := by
  let _ : IsProbabilityMeasure P := hX.1
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let _ : IsProbabilityMeasure G := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  let s : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  have hs : Measurable s := by dsimp [s]; fun_prop
  have hne := openSetScale_compl_nonempty hUR
  let V : Set ℂ := (fun y : ℂ => a + c • y) '' U
  have hVeq : V = (fun y : ℂ => c⁻¹ • (y - a)) ⁻¹' U :=
    congrFun (Set.image_eq_preimage_of_inverse (fun x => by simp [hc.ne']) (fun y => by simp [hc.ne'])) U
  have hVopen : IsOpen V := by rw [hVeq]; exact hU.preimage (by fun_prop)
  have hVball : V ⊆ Metric.closedBall a (c * R) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (by simpa using hUR hx) hc.le
  let g (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (openSetApproxFun U n) (openSetApproxFun_continuous U n) 1 fun x => by
      have h := openSetApproxFun_bounds U n x; rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  let f (n : ℕ) : BoundedContinuousFunction ℂ ℝ := (g n).compContinuous ⟨fun y => c⁻¹ • (y - a), by fun_prop⟩
  have hftend (x : ℂ) : Tendsto (fun n : ℕ => openSetApproxFun U n x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ U
    · have hpos : 0 < Metric.infDist x Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (Set.notMem_compl_iff.2 hx)
      have hev := (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1
      simpa [hx] using tendsto_const_nhds.congr' (hev.mono fun n hn => by simp [openSetApproxFun, hn])
    · simp [hx, openSetApproxFun_eq_zero_of_notMem hx]
  have hsuppG (n : ℕ) : tsupport (g n : ℂ → ℝ) ⊆ Metric.closedBall 0 R :=
    closure_minimal (fun x hx => hUR (by by_contra h; exact hx (openSetApproxFun_eq_zero_of_notMem h n))) Metric.isClosed_closedBall
  have hsuppF (n : ℕ) : tsupport (f n : ℂ → ℝ) ⊆ Metric.closedBall a (c * R) :=
    closure_minimal (fun y hy => hVball (by rw [hVeq]; by_contra h; exact hy (by simpa [f, g] using openSetApproxFun_eq_zero_of_notMem (U := U) (x := c⁻¹ • (y - a)) h n))) Metric.isClosed_closedBall
  have hcut {z : ℂ} {r : ℝ} (hzr : ‖z‖ + r ≤ 1) {A : Set ℂ} (hA : MeasurableSet A)
      (h : ℕ → BoundedContinuousFunction ℂ ℝ) (hsupp : ∀ n, tsupport (h n : ℂ → ℝ) ⊆ Metric.closedBall z r)
      (hbd : ∀ n x, 0 ≤ h n x ∧ h n x ≤ 1)
      (hlim : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) x))) :
      (∀ n, AEMeasurable (fun ω => ∫ x, h n x ∂M ω) P) ∧
        TendstoInMeasure P (fun n ω => ∫ x, h n x ∂M ω) atTop (fun ω => (M ω A).toReal) := by
    have hunit : ∀ x ∈ Metric.closedBall z r, ‖x‖ ≤ 1 := fun x hx => by
      have hx' : ‖x - z‖ ≤ r := by simpa [dist_eq_norm] using hx
      have := norm_add_le (x - z) z; rw [sub_add_cancel] at this; linarith
    have hm (n : ℕ) : AEMeasurable (fun ω => ∫ x, h n x ∂M ω) P :=
      openSetScale_test_integral_aemeasurable P X hX γ M hM (Metric.closedBall z r)
        Metric.isClosed_closedBall.measurableSet hunit (h n)
        (boundedContinuousFunction_eq_zero_off_tsupport_subset (h n) _ (hsupp n))
    refine ⟨hm, ?_⟩
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    refine ae_of_all P fun ω => ?_
    have _ := hM.1 ω
    have hconv := tendsto_integral_of_dominated_convergence (μ := M ω) (fun _ : ℂ => (1 : ℝ))
      (fun n => (h n).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hbd n x).1]; exact (hbd n x).2)
      (ae_of_all _ hlim)
    rwa [integral_indicator_const 1 hA, smul_eq_mul, mul_one, Measure.real_def] at hconv
  obtain ⟨hfM, hfConv⟩ := hcut hTsmall.le hVopen.measurableSet f hsuppF
    (fun n y => openSetApproxFun_bounds U n (c⁻¹ • (y - a))) fun y => by
      have hind : V.indicator (fun _ => (1 : ℝ)) y = U.indicator (fun _ => (1 : ℝ)) (c⁻¹ • (y - a)) := by
        rw [hVeq]; by_cases h : c⁻¹ • (y - a) ∈ U
        · rw [Set.indicator_of_mem (show y ∈ (fun y => c⁻¹ • (y - a)) ⁻¹' U from h), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (show y ∉ (fun y => c⁻¹ • (y - a)) ⁻¹' U from h), Set.indicator_of_notMem h]
      rw [hind]; exact hftend (c⁻¹ • (y - a))
  obtain ⟨hgM, hgConv⟩ := hcut (by simpa using hRsmall.le) hU.measurableSet g hsuppG
    (fun n x => openSetApproxFun_bounds U n x) hftend
  have hmV := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM V hVopen.measurableSet
  have hmU := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM U hU.measurableSet
  have hVr : AEMeasurable (fun ω => (M ω V).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable hmV
  have hUr : AEMeasurable (fun ω => (M ω U).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable hmU
  have hsnd : AEMeasurable (fun q : Ω × ℝ => s q.2) (P.prod G) := (hs.comp measurable_snd).aemeasurable
  have hmul := tendstoInMeasure_mul_snd_of_tendstoInMeasure (Q := G)
    (fun n ω => ∫ x, g n x ∂M ω) (fun ω => (M ω U).toReal) s hs hgConv
  have hLaw : Measure.map (fun ω (_ : Fin 1) => (M ω V).toReal) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * (M q.1 U).toReal) (P.prod G) :=
    gmc_limit_test_vector_law (fun n ω (_ : Fin 1) => ∫ x, f n x ∂M ω)
      (fun n (q : Ω × ℝ) (_ : Fin 1) => s q.2 * ∫ x, g n x ∂M q.1)
      (fun ω (_ : Fin 1) => (M ω V).toReal) (fun (q : Ω × ℝ) (_ : Fin 1) => s q.2 * (M q.1 U).toReal)
      (fun n => aemeasurable_pi_iff.2 fun _ => hfM n)
      (fun n => aemeasurable_pi_iff.2 fun _ => hsnd.mul (hgM n).comp_fst)
      (aemeasurable_pi_iff.2 fun _ => hVr) (aemeasurable_pi_iff.2 fun _ => hsnd.mul hUr.comp_fst)
      (fun n => by
        have h := gmc_affine_test_vector_law P X hX γ M hM (a := a) (c := c) (R := R)
          hc hc1 hR hRsmall hTsmall (fun _ : Fin 1 => f n)
          (fun _ y => (openSetApproxFun_bounds U n _).1) (fun _ => hsuppF n)
        simpa only [f, g, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
          add_sub_cancel_left, inv_smul_smul₀ hc.ne'] using h)
      (fun _ => hfConv) (fun _ => hmul)
  have hψ : Measurable (fun v : Fin 1 → ℝ => ENNReal.rpow (ENNReal.ofReal (v 0)) p) :=
    ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp (measurable_pi_apply 0))
  have hGeq : ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (s w)) p ∂G =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) :=
    gaussianScaleFactor_rpow_integral γ c p hc hc1
  calc gmcMassMoment P M V p
      = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (M ω V).toReal) p ∂P := lintegral_congr fun ω => by
          have _ := hM.1 ω; rw [ENNReal.ofReal_toReal (measure_ne_top (M ω) _)]
    _ = ∫⁻ v, ENNReal.rpow (ENNReal.ofReal (v 0)) p ∂Measure.map (fun ω (_ : Fin 1) => (M ω V).toReal) P :=
          (lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hVr)).symm
    _ = ∫⁻ q, ENNReal.rpow (ENNReal.ofReal (s q.2 * (M q.1 U).toReal)) p ∂P.prod G := by
          rw [hLaw]; exact lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hsnd.mul hUr.comp_fst)
    _ = ∫⁻ q, ENNReal.rpow (M q.1 U) p * ENNReal.rpow (ENNReal.ofReal (s q.2)) p ∂P.prod G :=
          lintegral_congr fun q => by
            have _ := hM.1 q.1; have hnt := measure_ne_top (M q.1) U
            rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt]
            exact (ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hnt p).trans (mul_comm _ _)
    _ = gmcMassMoment P M U p * ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (s w)) p ∂G :=
          lintegral_prod_mul (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hmU)
            (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (ENNReal.measurable_ofReal.comp_aemeasurable hs.aemeasurable))
    _ = _ := by rw [hGeq, mul_comm]

end DOZZ.Proofs
