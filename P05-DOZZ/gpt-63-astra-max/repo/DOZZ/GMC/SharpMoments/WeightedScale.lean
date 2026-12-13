/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.WeightedDyadic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! # Exact affine scaling of open-set masses

The exact affine mass law and moment scaling of `gmc_affine_openBall_mass_law` and
`gmc_affine_openBall_moment_scale` hold for an arbitrary open set `U ⊆ closedBall 0 R` and its
affine image `y ↦ a + c • y`, not only for balls. The only ball-specific ingredient is the family of
continuous inner approximants: for an open set `U` they are `min 1 (n * infDist x Uᶜ)`, which vanish
off `U` and increase to the indicator of `U`. -/

/-! ### Inner approximants of an open set -/

/-- A continuous cutoff increasing to the indicator of an open set `U`. It vanishes off `U` and
saturates at `1` once the distance to `Uᶜ` exceeds `1 / n`. -/
def openSetApproxFun (U : Set ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  min 1 ((n : ℝ) * Metric.infDist x Uᶜ)

theorem openSetApproxFun_continuous (U : Set ℂ) (n : ℕ) :
    Continuous (openSetApproxFun U n) := by
  unfold openSetApproxFun
  fun_prop

theorem openSetApproxFun_bounds (U : Set ℂ) (n : ℕ) (x : ℂ) :
    0 ≤ openSetApproxFun U n x ∧ openSetApproxFun U n x ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg), min_le_left _ _⟩

theorem openSetApproxFun_eq_zero_of_notMem {U : Set ℂ} {x : ℂ} (hx : x ∉ U) (n : ℕ) :
    openSetApproxFun U n x = 0 := by
  have h : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
  simp [openSetApproxFun, h]

/-- The open-set approximants as bounded continuous functions. -/
def openSetApprox (U : Set ℂ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (openSetApproxFun U n)
    (openSetApproxFun_continuous U n) 1 (fun x => by
      have h := openSetApproxFun_bounds U n x
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)

theorem openSetApprox_apply (U : Set ℂ) (n : ℕ) (x : ℂ) :
    openSetApprox U n x = openSetApproxFun U n x := rfl

/-- Off the open set the cutoffs vanish, so their topological support stays in any closed set
containing it. -/
theorem openSetApprox_tsupport_subset {U K : Set ℂ} (hK : IsClosed K) (hUK : U ⊆ K) (n : ℕ) :
    tsupport (openSetApprox U n) ⊆ K := by
  refine closure_minimal (fun x hx => hUK ?_) hK
  by_contra hxU
  exact hx (openSetApproxFun_eq_zero_of_notMem hxU n)

/-- The cutoffs converge pointwise to the indicator of an open set with nonempty complement. -/
theorem openSetApproxFun_tendsto {U : Set ℂ} (hU : IsOpen U) (hne : Uᶜ.Nonempty) (x : ℂ) :
    Tendsto (openSetApproxFun U · x) atTop
      (𝓝 (U.indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ U
  · have hev :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const ((hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx))).eventually_ge_atTop 1
    have hT : Tendsto (openSetApproxFun U · x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hev.mono fun n hn => by simp [openSetApproxFun, hn])
    simpa [hx] using hT
  · have hT : Tendsto (openSetApproxFun U · x) atTop (𝓝 0) := by
      simp [openSetApproxFun_eq_zero_of_notMem hx]
    simpa [hx] using hT

/-- Dominated convergence for cutoffs with values in `[0, 1]` converging pointwise to the indicator
of a measurable set. -/
theorem openSetScale_integral_tendsto_of_pointwise
    {f : ℕ → BoundedContinuousFunction ℂ ℝ} {A : Set ℂ} (hA : MeasurableSet A)
    (hbd : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1)
    (hlim : ∀ x, Tendsto (f · x) atTop (𝓝 (A.indicator (fun _ => 1) x)))
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real A)) := by
  exact (integral_indicator_one hA).symm ▸ tendsto_integral_of_dominated_convergence _
    (fun n => (f n).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1) (fun n =>
      ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbd n x).1]
        exact (hbd n x).2) (ae_of_all _ hlim)

/-! ### Affine pullbacks -/

/-- The affine image of a set under `y ↦ a + c • y` is the preimage under the inverse map. -/
theorem openSetScale_image_eq_preimage {c : ℝ} (hc : c ≠ 0) (a : ℂ) (U : Set ℂ) :
    (a + c • ·) '' U = (fun y => c⁻¹ • (y - a)) ⁻¹' U :=
  congrFun (Set.image_eq_preimage_of_inverse
    (fun x => by simp [hc]) (fun y => by simp [hc])) U

/-- The affine image of an open set is open. -/
theorem openSetScale_image_isOpen {c : ℝ} (hc : c ≠ 0) (a : ℂ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen ((a + c • ·) '' U) := by
  exact openSetScale_image_eq_preimage hc a U ▸ hU.preimage (by fun_prop)

/-- The affine image of a subset of `closedBall 0 R` lies in `closedBall a (c * R)`. -/
theorem openSetScale_image_subset_closedBall {c R : ℝ} (hc : 0 < c) (a : ℂ) {U : Set ℂ}
    (hUR : U ⊆ Metric.closedBall 0 R) :
    (a + c • ·) '' U ⊆ Metric.closedBall a (c * R) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa using hUR hx
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hc.le]
  gcongr

/-- A subset of a closed ball has nonempty complement. -/
theorem openSetScale_compl_nonempty {R : ℝ} {U : Set ℂ} (hUR : U ⊆ Metric.closedBall 0 R) :
    Uᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℂ R
  exact ⟨x, fun hxU => absurd (by simpa using hUR hxU) (not_le_of_gt hx)⟩

/-- Pulling back the centered cutoff of `U` by the inverse affine map `y ↦ c⁻¹ • (y - a)`. -/
def openSetAffineApprox (U : Set ℂ) (a : ℂ) (c : ℝ) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ :=
  (openSetApprox U n).compContinuous ⟨fun y => c⁻¹ • (y - a), by fun_prop⟩

theorem openSetAffineApprox_apply (U : Set ℂ) (a : ℂ) (c : ℝ) (n : ℕ) (y : ℂ) :
    openSetAffineApprox U a c n y = openSetApproxFun U n (c⁻¹ • (y - a)) := rfl

/-- Applying the affine map to the pulled-back cutoff recovers the source cutoff. -/
theorem openSetAffineApprox_comp_affine (U : Set ℂ) (a : ℂ) {c : ℝ} (hc : c ≠ 0) (n : ℕ)
    (x : ℂ) : openSetAffineApprox U a c n (a + c • x) = openSetApprox U n x := by
  simp [openSetAffineApprox_apply, hc, openSetApprox_apply]

/-- The affine pullback cutoff has support inside any closed set containing the affine image. -/
theorem openSetAffineApprox_tsupport_subset {U : Set ℂ} {a : ℂ} {c : ℝ} (hc : c ≠ 0)
    {K : Set ℂ} (hK : IsClosed K) (hUK : (a + c • ·) '' U ⊆ K) (n : ℕ) :
    tsupport (openSetAffineApprox U a c n) ⊆ K := by
  refine closure_minimal (fun y hy => hUK ?_) hK
  rw [openSetScale_image_eq_preimage hc a U, Set.mem_preimage]
  by_contra hyU
  exact hy (openSetApproxFun_eq_zero_of_notMem hyU n)

/-- Integrals of the affine pullback cutoffs converge to the mass of the affine image. -/
theorem openSetAffineApprox_integral_tendsto {U : Set ℂ} (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    {a : ℂ} {c : ℝ} (hc : c ≠ 0) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ y, openSetAffineApprox U a c n y ∂μ) atTop
      (𝓝 (μ.real ((fun y : ℂ => a + c • y) '' U))) := by
  refine openSetScale_integral_tendsto_of_pointwise
    (openSetScale_image_isOpen hc a hU).measurableSet
    (fun n y => openSetApproxFun_bounds U n (c⁻¹ • (y - a))) (fun y => ?_) μ
  have h := openSetApproxFun_tendsto hU hne (c⁻¹ • (y - a))
  have hind : ((fun y => c⁻¹ • (y - a)) ⁻¹' U).indicator (fun _ => (1 : ℝ)) y =
      U.indicator (fun _ => 1) (c⁻¹ • (y - a)) :=
    Set.indicator_comp_right (s := U) (g := fun _ => 1) _
  rw [openSetScale_image_eq_preimage hc a U, hind]
  exact h

/-! ### Passing the cutoff laws to the limit -/

/-- Compactly supported test integrals of an `IsGMCOf` version are a.e. measurable, since they are
limits in measure of the measurable cutoff test integrals. This is the form of
`gmc_test_integral_aemeasurable_of_support` that is private to `ExactScaleBallMass`. -/
theorem openSetScale_test_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : MeasurableSet K) (hKunit : ∀ x ∈ K, ‖x‖ ≤ 1)
    (f : BoundedContinuousFunction ℂ ℝ) (hfzero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  have hcut (n : ℕ) :=
    regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ n K hK hKunit f
      f.continuous.measurable hfzero
  exact ((hMlim f).comp
    tendsto_natCast_atTop_atTop).aemeasurable hcut

/-- Cutoffs supported in a closed ball inside the unit disk have a.e. measurable test integrals,
and these converge in measure to the real mass of the limit set. -/
theorem openSetScale_cutoff_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ + r ≤ 1) (A : Set ℂ)
    (f : ℕ → BoundedContinuousFunction ℂ ℝ)
    (hsupp : ∀ n, tsupport (f n) ⊆ Metric.closedBall z r)
    (hlim : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real A))) :
    (∀ n, AEMeasurable (fun ω => ∫ x, f n x ∂M ω) P) ∧
      TendstoInMeasure P (fun n ω => ∫ x, f n x ∂M ω) atTop (fun ω => (M ω A).toReal) := by
  have : IsProbabilityMeasure P := hX.1
  have hmeas (n : ℕ) :=
    openSetScale_test_integral_aemeasurable P X hX γ M hM (Metric.closedBall z r)
      Metric.isClosed_closedBall.measurableSet (by
        intro x hx
        have hx' := hx
        simp [dist_eq_norm] at hx'
        trans ‖x - z‖ + ‖z‖
        · refine le_of_eq_of_le ?_ (norm_add_le _ _)
          ring
        linarith) (f n)
      (boundedContinuousFunction_eq_zero_off_tsupport_subset (f n) _ (hsupp n))
  refine ⟨hmeas, tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable)
    (ae_of_all P fun ω => ?_)⟩
  have := hM.1 ω
  exact hlim _

/-- If the cutoff vectors have equal laws for every `n` and the cutoff integrals converge in measure
to the masses, then the limiting mass vectors have equal laws. The target side lives on `Ω` and the
source side on the product with an independent factor `G`, scaled by a measurable function `s`. -/
theorem openSetScale_limit_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Measure ℝ} [IsProbabilityMeasure G] {s : ℝ → ℝ} (hs : Measurable s)
    (If Ig : ℕ → Ω → ℝ) (mA mB : Ω → ℝ)
    (hIf : ∀ n, AEMeasurable (If n) P) (hIg : ∀ n, AEMeasurable (Ig n) P)
    (hmA : AEMeasurable mA P) (hmB : AEMeasurable mB P)
    (hfconv : TendstoInMeasure P If atTop mA) (hgconv : TendstoInMeasure P Ig atTop mB)
    (hlaw : ∀ n, Measure.map (fun ω (_ : Fin 1) => If n ω) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * Ig n q.1) (P.prod G)) :
    Measure.map (fun ω (_ : Fin 1) => mA ω) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * mB q.1) (P.prod G) := by
  have hsnd : AEMeasurable (fun q : Ω × ℝ => s q.2) (P.prod G) :=
    (hs.comp measurable_snd).aemeasurable
  exact gmc_limit_test_vector_law (fun n ω (_ : Fin 1) => If n ω)
    (fun n (q : Ω × ℝ) (_ : Fin 1) => s q.2 * Ig n q.1) (fun ω (_ : Fin 1) => mA ω)
    (fun q (_ : Fin 1) => s q.2 * mB q.1)
    (fun n => aemeasurable_pi_iff.2 fun _ => hIf n)
    (fun n => aemeasurable_pi_iff.2 fun _ => hsnd.mul (hIg n).comp_fst)
    (aemeasurable_pi_iff.2 fun _ => hmA) (aemeasurable_pi_iff.2 fun _ => hsnd.mul hmB.comp_fst)
    hlaw (fun _ => hfconv)
    (fun _ => tendstoInMeasure_mul_snd_of_tendstoInMeasure Ig mB s hs hgconv)

/-- The exact affine mass law for any pair of measurable sets with cutoff approximants: the
cutoffs `f n` on the target and `g n` on the source are nonnegative, supported in the target and
source closed balls, related by `f n (a + c • x) = g n x`, and their integrals converge to the
masses of the two sets. -/
theorem openSetScale_mass_law_of_approx
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {a : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f g : ℕ → BoundedContinuousFunction ℂ ℝ) (hfNonneg : ∀ n x, 0 ≤ f n x)
    (hfSupport : ∀ n, tsupport (f n) ⊆ Metric.closedBall a (c * R))
    (hgSupport : ∀ n, tsupport (g n) ⊆ Metric.closedBall 0 R)
    (hfg : ∀ n x, f n (a + c • x) = g n x)
    (hfLim : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real A)))
    (hgLim : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (μ.real B))) :
    Measure.map (fun ω : Ω => fun _ : Fin 1 => (M ω A).toReal) P =
    Measure.map (fun p => fun _ =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * (M p.1 B).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsProbabilityMeasure (gaussianReal 0 ⟨-Real.log c,
      neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
    instIsProbabilityMeasureGaussianReal 0 _
  obtain ⟨hfmeas, hfconv⟩ := openSetScale_cutoff_tendstoInMeasure P X hX γ M hM
    hTsmall.le A f hfSupport hfLim
  obtain ⟨hgmeas, hgconv⟩ := openSetScale_cutoff_tendstoInMeasure P X hX γ M hM
    (by simpa using hRsmall.le) B g hgSupport hgLim
  refine openSetScale_limit_law
    (s := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))) (by fun_prop)
    (fun n ω => ∫ x, f n x ∂M ω) (fun n ω => ∫ x, g n x ∂M ω)
    (fun ω => (M ω A).toReal) (fun ω => (M ω B).toReal) hfmeas hgmeas
    (ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA))
    (ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B hB))
    hfconv hgconv fun n => ?_
  have h := gmc_affine_test_vector_law P X hX γ M hM (a := a) (c := c) (R := R)
    hc hc1 hR hRsmall hTsmall (fun _ : Fin 1 => f n) (fun _ x => hfNonneg n x)
    (fun _ => hfSupport n)
  simp only [hfg] at h
  exact h

/-! ### The exact affine mass law for open sets -/

/-! ### Moment scaling -/

/-- An extended power of a real factor times a finite mass splits as a product of extended
powers. -/
private theorem openSetScale_rpow_ofReal_mul_toReal {s : ℝ} {m : ℝ≥0∞} (hm : m ≠ ∞) (p : ℝ) :
    ENNReal.rpow (ENNReal.ofReal (s * m.toReal)) p =
      ENNReal.rpow m p * ENNReal.rpow (ENNReal.ofReal s) p := by
  rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
  simpa [mul_comm] using
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hm p

/-- Integrating an extended power against the one-coordinate pushforward of a real function. -/
private theorem openSetScale_lintegral_map_fin_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} (hφ : AEMeasurable φ μ) (p : ℝ) :
    ∫⁻ v, ENNReal.rpow (ENNReal.ofReal (v 0)) p ∂Measure.map (fun x (_ : Fin 1) => φ x) μ =
      ∫⁻ x, ENNReal.rpow (ENNReal.ofReal (φ x)) p ∂μ := by
  have hψ : Measurable (fun v : Fin 1 → ℝ => ENNReal.rpow (ENNReal.ofReal (v 0)) p) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply 0))
  rw [lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hφ)]

/-- Moment transfer through an equality of mass laws: if the mass vector of `A` has the law of the
mass of `B` scaled by an independent factor `s w`, then the `p`th moments are related by the `p`th
moment of the factor. -/
theorem openSetScale_moment_transfer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Measure ℝ} [IsProbabilityMeasure G] {s : ℝ → ℝ} (hs : Measurable s)
    {M : Ω → Measure ℂ} (hfin : ∀ ω, IsFiniteMeasure (M ω)) {A B : Set ℂ}
    (hmassA : AEMeasurable (M · A) P) (hmassB : AEMeasurable (M · B) P)
    (hLaw : Measure.map (fun ω : Ω => fun _ : Fin 1 => (M ω A).toReal) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * (M q.1 B).toReal) (P.prod G))
    (p : ℝ) :
    gmcMassMoment P M A p =
      gmcMassMoment P M B p * ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (s w)) p ∂G := by
  calc
    gmcMassMoment P M A p = ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (M ω A).toReal) p ∂P := by
      refine lintegral_congr fun ω => ?_
      simp
    _ = ∫⁻ v, ENNReal.rpow (ENNReal.ofReal (v 0)) p
          ∂Measure.map (fun ω (_ : Fin 1) => (M ω A).toReal) P :=
      (openSetScale_lintegral_map_fin_one (ENNReal.measurable_toReal.comp_aemeasurable hmassA) p).symm
    _ = ∫⁻ v, ENNReal.rpow (ENNReal.ofReal (v 0)) p
          ∂Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * (M q.1 B).toReal)
            (P.prod G) := by rw [hLaw]
    _ = ∫⁻ q, ENNReal.rpow (ENNReal.ofReal (s q.2 * (M q.1 B).toReal)) p ∂P.prod G :=
      openSetScale_lintegral_map_fin_one ((hs.comp measurable_snd).aemeasurable.mul (ENNReal.measurable_toReal.comp_aemeasurable hmassB).comp_fst) p
    _ = ∫⁻ q, ENNReal.rpow (M q.1 B) p * ENNReal.rpow (ENNReal.ofReal (s q.2)) p ∂P.prod G := by
      refine lintegral_congr fun q => ?_
      have := hfin q.1
      exact openSetScale_rpow_ofReal_mul_toReal (measure_ne_top _ _) p
    _ = (∫⁻ ω, ENNReal.rpow (M ω B) p ∂P) * ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (s w)) p ∂G :=
      lintegral_prod_mul (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hmassB) (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (ENNReal.measurable_ofReal.comp_aemeasurable hs.aemeasurable))

/-- Exact scaling of the `p`th moment of the mass of an open set `U ⊆ closedBall 0 R` under the
affine map `y ↦ a + c • y`, for every `IsGMCOf` version and every real order. At zero mass the
extended-power convention is retained, in particular zero to a negative power is infinite. -/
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
  /- Exact affine scaling of the mass of an open set `U ⊆ closedBall 0 R` and of its affine image
under `y ↦ a + c • y`, for every `IsGMCOf` version: the target mass vector has the law of the source
mass scaled by `c ^ 2 * exp (γ w - γ ^ 2 / 2 * (-log c))` for an independent Gaussian `w`. -/
  have gmc_affine_openSet_mass_law :
      Measure.map (fun ω : Ω => fun _ : Fin 1 =>
          (M ω ((fun y => a + c • y) '' U)).toReal) P =
        Measure.map (fun p => fun _ =>
          c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) * (M p.1 U).toReal)
          (P.prod (gaussianReal 0 ⟨-Real.log c,
            neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := have hne := openSetScale_compl_nonempty hUR
    openSetScale_mass_law_of_approx P X hX γ hγ hγ2 M hM hc hc1 hR hRsmall hTsmall
      (openSetScale_image_isOpen hc.ne' a hU).measurableSet hU.measurableSet
      (openSetAffineApprox U a c) (openSetApprox U)
      (fun n _ => (openSetApproxFun_bounds U n _).1)
      (openSetAffineApprox_tsupport_subset hc.ne' Metric.isClosed_closedBall
        (openSetScale_image_subset_closedBall hc a hUR))
      (openSetApprox_tsupport_subset Metric.isClosed_closedBall hUR)
      (openSetAffineApprox_comp_affine U a hc.ne')
      (fun μ _ => openSetAffineApprox_integral_tendsto hU hne hc.ne' μ)
      (fun μ _ => openSetScale_integral_tendsto_of_pointwise hU.measurableSet
        (fun n x => openSetApproxFun_bounds U n x) (openSetApproxFun_tendsto hU hne) μ)
  have : IsProbabilityMeasure P := hX.1
  have : IsProbabilityMeasure (gaussianReal 0 ⟨-Real.log c,
      neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
    instIsProbabilityMeasureGaussianReal 0 _
  rw [openSetScale_moment_transfer
    (s := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))) (by fun_prop) hM.1
    (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      (openSetScale_image_isOpen hc.ne' a hU).measurableSet)
    (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM U hU.measurableSet)
    (gmc_affine_openSet_mass_law) p,
    gaussianScaleFactor_rpow_integral γ c p hc hc1, mul_comm]

end DOZZ.Proofs

section

/-! # Divergence of the critical moment

At the critical order `p_c = 4/γ²` the scaling exponent is `ξ(p_c) = 2`, so the four half-size
open subsquares of a reference square carry together exactly the `p_c`-th moment of the square
(`4 · (1/2)² = 1`). If that moment were finite, strict superadditivity of `t ↦ t^{p_c}` on the event
that the subsquares all have positive mass would make it strictly larger than itself. Hence the
critical moment is infinite as soon as the subsquare masses are almost surely positive. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The open square of half-side `s` centered at the origin. -/
def gmcOpenSquare (s : ℝ) : Set ℂ := {z | |z.re| < s ∧ |z.im| < s}

/-- One of the four half-size subsquares, with center `(σ₁ s/2, σ₂ s/2)`. -/
def gmcSubSquare (s σ₁ σ₂ : ℝ) : Set ℂ :=
  (fun y => (⟨σ₁ * s / 2, σ₂ * s / 2⟩ : ℂ) + (1 / 2 : ℝ) • y) '' gmcOpenSquare s

theorem isOpen_gmcOpenSquare (s : ℝ) : IsOpen (gmcOpenSquare s) := by
  exact (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem mem_gmcSubSquare_iff (s σ₁ σ₂ : ℝ) (z : ℂ) :
    z ∈ gmcSubSquare s σ₁ σ₂ ↔
      |z.re - σ₁ * s / 2| < s / 2 ∧ |z.im - σ₂ * s / 2| < s / 2 := by
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    grind
  · rintro ⟨h1, h2⟩
    refine ⟨⟨2 * (z.re - σ₁ * s / 2), 2 * (z.im - σ₂ * s / 2)⟩, ⟨?_, ?_⟩, ?_⟩
    · grind
    · grind
    · apply Complex.ext
      · simp
      · simp

theorem gmcSubSquare_subset (s : ℝ) {σ₁ σ₂ : ℝ} (h₁ : |σ₁| = 1) (h₂ : |σ₂| = 1) :
    gmcSubSquare s σ₁ σ₂ ⊆ gmcOpenSquare s := by
  intro z hz
  rw [mem_gmcSubSquare_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hs : 0 < s := by
    have := abs_nonneg (z.re - σ₁ * s / 2)
    linarith
  have hr : |σ₁ * s / 2| = s / 2 := by
    rw [abs_div, abs_mul, h₁, abs_of_pos hs]; norm_num
  have hi : |σ₂ * s / 2| = s / 2 := by
    rw [abs_div, abs_mul, h₂, abs_of_pos hs]; norm_num
  constructor
  · refine lt_of_eq_of_lt (b := |(z.re - σ₁ * s / 2) + σ₁ * s / 2|) ?_ ?_
    · ring_nf
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    refine lt_of_lt_of_eq (b := s / 2 + s / 2) ?_ ?_
    · linarith
    ring
  · refine lt_of_eq_of_lt (b := |(z.im - σ₂ * s / 2) + σ₂ * s / 2|) ?_ ?_
    · ring_nf
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    refine lt_of_lt_of_eq (b := s / 2 + s / 2) ?_ ?_
    · linarith
    ring

/-- Two subsquares whose first sign differs are disjoint. -/
theorem gmcSubSquare_disjoint_re (s σ₂ τ₂ : ℝ) :
    Disjoint (gmcSubSquare s 1 σ₂) (gmcSubSquare s (-1) τ₂) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [mem_gmcSubSquare_iff] at hz hz'
  have h1 := abs_lt.mp hz.1
  have h2 := abs_lt.mp hz'.1
  linarith

/-- Two subsquares whose second sign differs are disjoint. -/
theorem gmcSubSquare_disjoint_im (s σ₁ τ₁ : ℝ) :
    Disjoint (gmcSubSquare s σ₁ 1) (gmcSubSquare s τ₁ (-1)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [mem_gmcSubSquare_iff] at hz hz'
  have h1 := abs_lt.mp hz.2
  have h2 := abs_lt.mp hz'.2
  linarith

theorem norm_gmcSubSquare_center (s : ℝ) (hs : 0 ≤ s) {σ₁ σ₂ : ℝ} (h₁ : |σ₁| = 1)
    (h₂ : |σ₂| = 1) : ‖(⟨σ₁ * s / 2, σ₂ * s / 2⟩ : ℂ)‖ ≤ s := by
  have := Complex.norm_le_abs_re_add_abs_im (⟨σ₁ * s / 2, σ₂ * s / 2⟩ : ℂ)
  grind

/-- The critical moment of a subsquare is one quarter of the critical moment of the square. -/
theorem gmc_subSquare_critical_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (s : ℝ) (hs : 0 < s) (hs2 : s < 1 / 4) {σ₁ σ₂ : ℝ} (h₁ : |σ₁| = 1) (h₂ : |σ₂| = 1) :
    gmcMassMoment P M (gmcSubSquare s σ₁ σ₂) (4 / γ ^ 2) =
      ENNReal.ofReal (1 / 4) * gmcMassMoment P M (gmcOpenSquare s) (4 / γ ^ 2) := by
  have h := gmc_affine_openSet_moment_scale P X hX γ hγ hγ2 M hM
    (a := ⟨σ₁ * s / 2, σ₂ * s / 2⟩) (c := 1 / 2) (R := 2 * s) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
    (by have := norm_gmcSubSquare_center s hs.le h₁ h₂; linarith)
    (gmcOpenSquare s) (isOpen_gmcOpenSquare s) (by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im z
        linarith [hz.1, hz.2]) (4 / γ ^ 2)
  conv at h => rhs; lhs; rhs; rhs; equals 2 =>
    field_simp
    ring
  convert! h using 3
  symm
  norm_num

/-- If the four subsquare masses are almost surely positive, the critical moment of the square
is infinite. -/
theorem gmc_openSquare_critical_moment_eq_top
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (s : ℝ) (hs : 0 < s) (hs2 : s < 1 / 4)
    (hpos : ∀ᵐ ω ∂P, 0 < M ω (gmcSubSquare s 1 1) ∧ 0 < M ω (gmcSubSquare s (-1) 1) ∧
      0 < M ω (gmcSubSquare s (-1) (-1)) ∧ 0 < M ω (gmcSubSquare s 1 (-1))) :
    gmcMassMoment P M (gmcOpenSquare s) (4 / γ ^ 2) = ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  set p : ℝ := 4 / γ ^ 2 with hpdef
  have hp1 : 1 < p := by
    rw [hpdef, lt_div_iff₀ (by positivity)]
    nlinarith
  have hp0 : 0 ≤ p := by linarith
  set T₁ := gmcSubSquare s 1 1
  set T₂ := gmcSubSquare s (-1) 1
  set T₃ := gmcSubSquare s (-1) (-1)
  set T₄ := gmcSubSquare s 1 (-1)
  have habs1 : |(1 : ℝ)| = 1 := abs_one
  have habsm1 : |(-1 : ℝ)| = 1 := by norm_num
  have hTopen : ∀ σ₁ σ₂ : ℝ, IsOpen (gmcSubSquare s σ₁ σ₂) := by
    intro σ₁ σ₂
    have hset : gmcSubSquare s σ₁ σ₂ =
        {z : ℂ | |z.re - σ₁ * s / 2| < s / 2 ∧ |z.im - σ₂ * s / 2| < s / 2} := by
      ext z
      exact mem_gmcSubSquare_iff s σ₁ σ₂ z
    exact hset ▸ (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
      continuous_const).inter (isOpen_lt (continuous_abs.comp
        (Complex.continuous_im.sub continuous_const)) continuous_const)
  have hTmeas : ∀ σ₁ σ₂ : ℝ, MeasurableSet (gmcSubSquare s σ₁ σ₂) :=
    fun σ₁ σ₂ => (hTopen σ₁ σ₂).measurableSet
  -- the four subsquares are disjoint subsets of the square
  have hsum_le : ∀ ω, M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄ ≤ M ω (gmcOpenSquare s) := by
    intro ω
    have h1 : M ω (T₁ ∪ T₂ ∪ T₃ ∪ T₄) = M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄ := by
      rw [measure_union (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨gmcSubSquare_disjoint_im s 1 1, (gmcSubSquare_disjoint_re s (-1) 1).symm⟩,
          (gmcSubSquare_disjoint_re s (-1) (-1)).symm⟩) (hTmeas 1 (-1)),
        measure_union (Set.disjoint_union_left.mpr ⟨gmcSubSquare_disjoint_re s 1 (-1), gmcSubSquare_disjoint_im s (-1) (-1)⟩) (hTmeas (-1) (-1)),
        measure_union (gmcSubSquare_disjoint_re s 1 1) (hTmeas (-1) 1)]
    exact h1.symm ▸ measure_mono (by
      refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_
      · exact gmcSubSquare_subset s habs1 habs1
      · exact gmcSubSquare_subset s habsm1 habs1
      · exact gmcSubSquare_subset s habsm1 habsm1
      · exact gmcSubSquare_subset s habs1 habsm1)
  -- scaling of the critical moments
  have hscale : ∀ σ₁ σ₂ : ℝ, |σ₁| = 1 → |σ₂| = 1 →
      gmcMassMoment P M (gmcSubSquare s σ₁ σ₂) p =
        ENNReal.ofReal (1 / 4) * gmcMassMoment P M (gmcOpenSquare s) p :=
    fun σ₁ σ₂ h₁ h₂ => gmc_subSquare_critical_moment P X hX γ hγ hγ2 M hM s hs hs2 h₁ h₂
  by_contra hfin
  set E : ℝ≥0∞ := gmcMassMoment P M (gmcOpenSquare s) p with hEdef
  have hmeasT : ∀ σ₁ σ₂ : ℝ, AEMeasurable (M · (gmcSubSquare s σ₁ σ₂) ^ p) P :=
    fun σ₁ σ₂ => (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      (hTmeas σ₁ σ₂)).pow_const p
  -- the sum of the four subsquare moments equals the square moment
  have hsumE : ∫⁻ ω, (M ω T₁ ^ p + M ω T₂ ^ p + M ω T₃ ^ p + M ω T₄ ^ p) ∂P = E := by
    rw [lintegral_add_right' _ (hmeasT 1 _), lintegral_add_right' _ (hmeasT _ _),
      lintegral_add_right' _ (hmeasT (-1) 1)]
    change gmcMassMoment P M T₁ p + gmcMassMoment P M T₂ p + gmcMassMoment P M T₃ p +
      gmcMassMoment P M T₄ p = E
    rw [hscale 1 1 habs1 habs1, hscale (-1) 1 habsm1 habs1, hscale (-1) (-1) habsm1 habsm1,
      hscale 1 (-1) habs1 habsm1, ← add_mul, ← add_mul, ← add_mul,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  -- strict superadditivity on the almost sure event of positive subsquare masses
  have hstrict : ∀ᵐ ω ∂P, (M ω T₁ ^ p + M ω T₂ ^ p + M ω T₃ ^ p + M ω T₄ ^ p) <
      (M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄) ^ p := by
    filter_upwards [hpos] with ω ⟨h1, h2, h3, h4⟩
    have hfinω := hM.1 ω
    have t1 : M ω T₁ ≠ ⊤ := measure_ne_top _ _
    have t2 : M ω T₂ ≠ ⊤ := measure_ne_top _ _
    have t3 : M ω T₃ ≠ ⊤ := measure_ne_top _ _
    have t4 : M ω T₄ ≠ ⊤ := measure_ne_top _ _
    have hreal := rpow_four_sum_gt_sum_of_pos (ENNReal.toReal_pos h1.ne' t1)
      (ENNReal.toReal_pos h2.ne' t2) (ENNReal.toReal_pos h3.ne' t3)
      (ENNReal.toReal_pos h4.ne' t4) hp1
    have hpowE : ∀ t : ℝ≥0∞, t ≠ ⊤ → t ^ p = ENNReal.ofReal (t.toReal ^ p) := by
      intro t ht
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0, ENNReal.ofReal_toReal ht]
    rw [hpowE _ t1, hpowE _ t2, hpowE _ t3, hpowE _ t4, hpowE _ (by
      simp only [ne_eq, ENNReal.add_eq_top, not_or]
      exact ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩),
      ENNReal.toReal_add (by finiteness) t4, ENNReal.toReal_add (by finiteness) t3,
      ENNReal.toReal_add t1 t2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hreal)).mpr hreal
  have hgmeas : AEMeasurable (fun ω => (M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄) ^ p) P := by
    have hm := fun σ₁ σ₂ => gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      (hTmeas σ₁ σ₂)
    exact ((((hm 1 1).add (hm (-1) 1)).add (hm (-1) (-1))).add (hm 1 (-1))).pow_const p
  have hlt := lintegral_strict_mono (IsProbabilityMeasure.ne_zero P) hgmeas
    (hsumE ▸ hfin) hstrict
  rw [hsumE] at hlt
  have hle : ∫⁻ ω, (M ω T₁ + M ω T₂ + M ω T₃ + M ω T₄) ^ p ∂P ≤ E := by
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow (hsum_le ω) hp0
  grind

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! # Weighted moments from sharp ball bounds at the center

Sharp ball upper bounds `E M(B(z,ρ))^p ≤ C ρ^ξ` at a center `z`, with `ξ - γ α p > 0`, make the
weighted local moment at `z` finite. The proof sums the dyadic shell estimate for the singular
weight: each shell has `p`th moment bounded by a geometric sequence, and the series is controlled
by subadditivity of `x ↦ x ^ p` for `p ≤ 1` and by Minkowski's inequality for `p > 1`. -/

/-! ### Summation of terms with geometrically decaying moments -/

/-- The `r`th power of a natural power commutes with taking the natural power of the `r`th
power. -/
theorem weightedDyadicSum_pow_rpow_comm (q : ℝ≥0∞) (r : ℝ) (n : ℕ) :
    (q ^ n) ^ r = (q ^ r) ^ n := by
  calc
    (q ^ n) ^ r = (q ^ (n : ℝ)) ^ r := by simp
    _ = q ^ (n * r) := (ENNReal.rpow_mul _ _ _).symm
    _ = q ^ (r * n) := by ac_rfl
    _ = (q ^ r) ^ (n : ℝ) := ENNReal.rpow_mul _ _ _
  exact ENNReal.rpow_natCast _ _

/-- A series of nonnegative terms whose `p`th moments, for `p > 0`, are dominated by a finite
geometric sequence has a finite `p`th moment. -/
theorem weightedDyadicSum_lintegral_tsum_rpow_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) P) {p : ℝ} (hp : 0 < p)
    {K q : ℝ≥0∞} (hK : K ≠ ⊤) (hq : q < 1)
    (hbound : ∀ n, ∫⁻ ω, f n ω ^ p ∂P ≤ K * q ^ n) :
    ∫⁻ ω, (∑' n, f n ω) ^ p ∂P < ⊤ := by
  rcases le_or_gt p 1 with hp1 | hp1
  · refine lt_of_le_of_lt (lintegral_mono fun ω => ennreal_rpow_tsum_le_tsum_rpow _ hp hp1) ?_
    refine lt_of_eq_of_lt (lintegral_tsum (fun n =>
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hf n))) ?_
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top hK.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq))
  · have hp0 := zero_lt_one.trans hp1
    have hinv := one_div_pos.2 hp0
    have hroot (n : ℕ) :=
      calc
        (∫⁻ ω, f n ω ^ p ∂P) ^ (1 / p) ≤ (K * q ^ n) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (hbound n) hinv.le
        _ = K ^ (1 / p) * (q ^ n) ^ (1 / p) := ENNReal.mul_rpow_of_nonneg _ _ hinv.le
        _ = K ^ (1 / p) * (q ^ (1 / p)) ^ n := by rw [weightedDyadicSum_pow_rpow_comm]
    refine lt_of_le_of_lt (ennreal_lintegral_rpow_tsum_le_of_roots_summable f p hp1.le hf) ?_
    refine lt_of_le_of_lt (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum hroot) hp0.le) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hinv.le hK).ne.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt (ENNReal.rpow_lt_one hq hinv)))).ne

/-! ### The dyadic shell terms -/

/-- Real-variable identity: the dyadic coefficient times the sharp bound at the dyadic radius is a
constant times the `n`th power of `(1/2) ^ (ξ - γ α p)`. -/
theorem weightedDyadicSum_real_term (γ α p ξ C R : ℝ) (hR : 0 < R) (n : ℕ) :
    (R / 2 ^ (n + 1)) ^ (-γ * α * p) * (C * (R / 2 ^ n) ^ ξ) =
      (C * (R / 2) ^ (-γ * α * p) * R ^ ξ) * ((1 / 2) ^ (ξ - γ * α * p)) ^ n := by
  have hhalf : (1 / 2 : ℝ) ^ n = (2 ^ n)⁻¹ := by
    simp
  have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have h2 : R / 2 ^ n = R * (1 / 2) ^ n := by
    rw [hhalf, div_eq_mul_inv]
  have hmerge : ((1 / 2 : ℝ) ^ n) ^ (-γ * α * p) * ((1 / 2) ^ n) ^ ξ =
      ((1 / 2) ^ (ξ - γ * α * p)) ^ n := by
    rw [← Real.rpow_add hpos, Real.rpow_pow_comm (by norm_num)]
    congr 1
    ring
  conv_lhs => lhs; lhs; equals (R / 2) * (1 / 2) ^ n =>
    rw [pow_succ, hhalf]
    field_simp
  rw [h2, Real.mul_rpow (by positivity) hpos.le, Real.mul_rpow hR.le hpos.le]
  grind

/-! ### Main theorem -/

/-- Sharp ball upper bounds `E M(B(z,ρ))^p ≤ C ρ^ξ` at a center with positive insertion exponent
`ξ - γ α p > 0` make the weighted moment at that center finite. -/
theorem weightedGmcBallMoment_lt_top_of_ball_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Ω → Measure ℂ)
    (hM : ∀ s : Set ℂ, MeasurableSet s → AEMeasurable (M · s) P)
    (γ α p ξ C R : ℝ) (z : ℂ) (hγ : 0 < γ) (hα : 0 < α) (hp : 0 < p) (hR : 0 < R)
    (hR1 : R ≤ 1) (he : 0 < ξ - γ * α * p)
    (hball : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      gmcMassMoment P M (Metric.ball z ρ) p ≤ ENNReal.ofReal (C * ρ ^ ξ)) :
    weightedGmcBallMoment P M γ α z R p < ⊤ := by
  let qReal : ℝ := (1 / 2) ^ (ξ - γ * α * p)
  let shell : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
      M ω (Metric.ball z (R / 2 ^ n))
  have hqNonneg : 0 ≤ qReal := Real.rpow_nonneg (by norm_num) _
  have hqLt : qReal < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have hshellMeas (n : ℕ) : AEMeasurable (shell n) P :=
    aemeasurable_const.mul (hM _ Metric.isOpen_ball.measurableSet)
  have hshellBound (n : ℕ) : ∫⁻ ω, shell n ω ^ p ∂P ≤
      ENNReal.ofReal (C * (R / 2) ^ (-γ * α * p) * R ^ ξ) * ENNReal.ofReal qReal ^ n := by
    /- The `p`th moment of the `n`th shell term is bounded by the sharp ball bound evaluated at the
dyadic radius, times the `p`th power of the coefficient. -/
    have weightedDyadicSum_shell_moment_le :
        ∫⁻ ω, (ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
            M ω (Metric.ball z (R / 2 ^ n))) ^ p ∂P ≤
          ENNReal.ofReal ((R / 2 ^ (n + 1)) ^ (-γ * α * p) *
            (C * (R / 2 ^ n) ^ ξ)) := by
      have hrad : 0 < R / 2 ^ (n + 1) := by positivity
      refine le_of_eq_of_le (b := (ENNReal.rpow (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) (-γ * α)) ^ p *
        gmcMassMoment P M (Metric.ball z (R / (2 : ℝ) ^ n)) p) ?_ ?_
      · rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          (hM _ Metric.isOpen_ball.measurableSet))
      refine le_of_le_of_eq (b := ENNReal.ofReal ((R / 2 ^ (n + 1)) ^ (-γ * α * p)) *
        ENNReal.ofReal (C * (R / 2 ^ n) ^ ξ)) ?_ ?_
      · conv_lhs => lhs; rw [ENNReal.rpow_eq_pow, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by positivity)]
        bound
      exact (ENNReal.ofReal_mul (Real.rpow_nonneg hrad.le _)).symm
    refine (weightedDyadicSum_shell_moment_le).trans ?_
    rw [weightedDyadicSum_real_term γ α p ξ C R hR n, ENNReal.ofReal_mul' (pow_nonneg hqNonneg n),
      ENNReal.ofReal_pow hqNonneg]
  exact lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow
    (weightedGmcBallMass_le_dyadic_charge_center _ γ α R z hγ hα hR hR1) hp.le) (weightedDyadicSum_lintegral_tsum_rpow_lt_top shell hshellMeas hp ENNReal.ofReal_ne_top
    (ENNReal.ofReal_lt_one.2 hqLt) hshellBound)

/-! # Exact scaling of singular weighted GMC masses

The singular weighted mass `∫_{B(0,r)} |x|^β M(dx)` of an `IsGMCOf` version obeys the same exact
affine scaling as the plain mass. The proof approximates the extended-valued weighted integrand
from below by bounded continuous cutoffs, applies the affine test law to each one, and passes to
the (possibly infinite) monotone limit at the level of laws on `[0, ∞]`. -/

/-! ### Laws of monotone suprema -/

/-- The strict upper level sets of a pointwise supremum are the union of those of the terms. -/
theorem weightedScale_preimage_iSup {Z : Type*} (c : ℕ → Z → ℝ≥0∞) (t : ℝ≥0∞) :
    (fun z => ⨆ n, c n z) ⁻¹' Ioi t = ⋃ n, c n ⁻¹' Ioi t := by
  ext z
  simp [lt_iSup_iff]

/-- The mass of a strict upper level set of a monotone supremum is the supremum of the masses of
the level sets of the terms. -/
theorem weightedScale_measure_iSup {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (c : ℕ → Z → ℝ≥0∞) (hc : ∀ z, Monotone (c · z)) (t : ℝ≥0∞) :
    μ ((fun z => ⨆ n, c n z) ⁻¹' Ioi t) = ⨆ n, μ (c n ⁻¹' Ioi t) := by
  /- For monotone terms the strict upper level sets increase. -/
  have weightedScale_preimage_monotone : Monotone fun n => c n ⁻¹' Ioi t := fun _ _ hmn _ hz => lt_of_lt_of_le hz (hc _ hmn)
  rw [weightedScale_preimage_iSup, (weightedScale_preimage_monotone).measure_iUnion]

/-- If two monotone sequences of extended random variables have equal laws for every index, then
their suprema have equal laws. -/
theorem weightedScale_map_iSup_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a : ℕ → Ω → ℝ≥0∞) (b : ℕ → Ω' → ℝ≥0∞)
    (ha : ∀ n, AEMeasurable (a n) P) (hb : ∀ n, AEMeasurable (b n) Q)
    (hamono : ∀ ω, Monotone (a · ω)) (hbmono : ∀ q, Monotone (b · q))
    (hlaw : ∀ n, Measure.map (a n) P = Measure.map (b n) Q) :
    Measure.map (fun ω => ⨆ n, a n ω) P = Measure.map (fun q => ⨆ n, b n q) Q := by
  have hIoi (t : ℝ≥0∞) : Measure.map (fun ω => ⨆ n, a n ω) P (Ioi t) =
      Measure.map (fun q => ⨆ n, b n q) Q (Ioi t) := by
    rw [Measure.map_apply_of_aemeasurable (AEMeasurable.iSup ha) measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable (AEMeasurable.iSup hb) measurableSet_Ioi,
      weightedScale_measure_iSup a hamono, weightedScale_measure_iSup b hbmono]
    refine iSup_congr fun n => ?_
    rw [← Measure.map_apply_of_aemeasurable (ha n) measurableSet_Ioi,
      ← Measure.map_apply_of_aemeasurable (hb n) measurableSet_Ioi, hlaw n]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    hIoi t]

/-! ### The truncated radial weight -/

/-- The singular radial weight `|x| ^ β` as an extended nonnegative real; at the center it takes
the value `0 ^ β`, which is infinite for negative `β`. -/
def weightedScale_weight (β : ℝ) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖x‖ ^ β

/-- The radial profile of the weight truncated at height `n`, as a real function. -/
def weightedScale_profile (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (min (n : ℝ≥0∞) (ENNReal.ofReal t ^ β)).toReal

/-- The truncated profile is finite. -/
theorem weightedScale_profile_ne_top (β : ℝ) (n : ℕ) (t : ℝ) :
    min (n : ℝ≥0∞) (ENNReal.ofReal t ^ β) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_left _ _)

/-- The truncated profile is nonnegative. -/
theorem weightedScale_profile_nonneg (β : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ weightedScale_profile β n t :=
  ENNReal.toReal_nonneg

/-- The truncated profile at height `n` is bounded by `n`. -/
theorem weightedScale_profile_le (β : ℝ) (n : ℕ) (t : ℝ) :
    weightedScale_profile β n t ≤ n := by
  exact le_of_le_of_eq (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_left _ _)) (ENNReal.toReal_natCast n)

/-- The truncated profiles increase with the height. -/
theorem weightedScale_profile_mono (β : ℝ) (t : ℝ) {m n : ℕ} (h : m ≤ n) :
    weightedScale_profile β m t ≤ weightedScale_profile β n t :=
  ENNReal.toReal_mono (weightedScale_profile_ne_top β n t)
    (min_le_min_right _ (Nat.cast_le.2 h))

/-- The extended value of the truncated profile is the truncation of the extended weight. -/
theorem weightedScale_ofReal_profile (β : ℝ) (n : ℕ) (t : ℝ) :
    ENNReal.ofReal (weightedScale_profile β n t) = min (n : ℝ≥0∞) (ENNReal.ofReal t ^ β) :=
  ENNReal.ofReal_toReal (weightedScale_profile_ne_top β n t)

/-- The truncated profiles increase to the extended radial weight at every radius. -/
theorem weightedScale_profile_tendsto (β : ℝ) (t : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (weightedScale_profile β n t)) atTop
      (𝓝 (ENNReal.ofReal t ^ β)) := by
  simp_rw [weightedScale_ofReal_profile]
  simpa using ENNReal.tendsto_nat_nhds_top.min (tendsto_const_nhds)

/-! ### Cutoff tests approximating the weight from below -/

/-- The open-ball cutoffs increase with the index. -/
theorem weightedScale_cutoff_mono (U : Set ℂ) (x : ℂ) {m n : ℕ} (h : m ≤ n) :
    openSetApproxFun U m x ≤ openSetApproxFun U n x :=
  min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) Metric.infDist_nonneg)

/-- The truncated radial weight times the cutoff of the ball `B(0,R)`. -/
def weightedScale_fun (β R : ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  weightedScale_profile β n ‖x‖ * openSetApproxFun (Metric.ball 0 R) n x

/-- The truncated weight tests are continuous. -/
theorem weightedScale_fun_continuous (β R : ℝ) (n : ℕ) :
    Continuous (weightedScale_fun β R n) :=
  ((ENNReal.continuousOn_toReal.comp_continuous
    (continuous_const.min (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal))
    (weightedScale_profile_ne_top β n)).comp continuous_norm).mul
    (openSetApproxFun_continuous _ n)

/-- The truncated weight tests are nonnegative. -/
theorem weightedScale_fun_nonneg (β R : ℝ) (n : ℕ) (x : ℂ) : 0 ≤ weightedScale_fun β R n x :=
  mul_nonneg (weightedScale_profile_nonneg β n _) (openSetApproxFun_bounds _ n x).1

/-- The truncated weight test at height `n` is bounded by `n`. -/
theorem weightedScale_fun_le (β R : ℝ) (n : ℕ) (x : ℂ) : weightedScale_fun β R n x ≤ n := by
  refine le_of_le_of_eq (mul_le_mul (weightedScale_profile_le β n _) (openSetApproxFun_bounds _ n x).2
    (openSetApproxFun_bounds _ n x).1 (Nat.cast_nonneg n)) ?_
  exact mul_one _

/-- The truncated weight tests vanish off the ball. -/
theorem weightedScale_fun_eq_zero_of_notMem {β R : ℝ} {x : ℂ} (hx : x ∉ Metric.ball 0 R)
    (n : ℕ) : weightedScale_fun β R n x = 0 := by
  simp [weightedScale_fun, openSetApproxFun_eq_zero_of_notMem hx n]

/-- The truncated weight tests increase with the index. -/
theorem weightedScale_fun_mono (β R : ℝ) (x : ℂ) {m n : ℕ} (h : m ≤ n) :
    weightedScale_fun β R m x ≤ weightedScale_fun β R n x :=
  mul_le_mul (weightedScale_profile_mono β _ h) (weightedScale_cutoff_mono _ x h)
    (openSetApproxFun_bounds _ m x).1 (weightedScale_profile_nonneg β n _)

/-- The truncated weight tests as bounded continuous functions. -/
def weightedScale_test (β R : ℝ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (weightedScale_fun β R n)
    (weightedScale_fun_continuous β R n) n (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedScale_fun_nonneg β R n x)]
      exact weightedScale_fun_le β R n x)

/-- The bounded continuous test evaluates as the underlying function. -/
theorem weightedScale_test_apply (β R : ℝ) (n : ℕ) (x : ℂ) :
    weightedScale_test β R n x = weightedScale_fun β R n x := rfl

/-- The truncated weight tests are supported in the closed ball. -/
theorem weightedScale_test_tsupport_subset (β R : ℝ) (n : ℕ) :
    tsupport (weightedScale_test β R n) ⊆ Metric.closedBall 0 R := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra hxc
  exact hx (weightedScale_fun_eq_zero_of_notMem
    (fun hxb => hxc (Metric.ball_subset_closedBall hxb)) n)

/-- The cutoff tests increase pointwise to the indicator of the ball times the weight. -/
theorem weightedScale_fun_tendsto (β R : ℝ) (x : ℂ) :
    Tendsto (fun n => ENNReal.ofReal (weightedScale_fun β R n x)) atTop
      (𝓝 ((Metric.ball 0 R).indicator (weightedScale_weight β) x)) := by
  by_cases hx : x ∈ Metric.ball 0 R
  · have weightedScale_cutoff_eventually_one :
        ∀ᶠ n : ℕ in atTop, openSetApproxFun (Metric.ball 0 R) n x = 1 := by
      exact ((tendsto_natCast_atTop_atTop.atTop_mul_const ((Metric.isOpen_ball.isClosed_compl.notMem_iff_infDist_pos (openSetScale_compl_nonempty Metric.ball_subset_closedBall)).1 (by simpa using hx))).eventually_ge_atTop 1).mono fun n hn => by simp [openSetApproxFun, hn]
    rw [Set.indicator_of_mem hx]
    refine (weightedScale_profile_tendsto β _).congr' ?_
    filter_upwards [(weightedScale_cutoff_eventually_one)] with n hn
    simp [weightedScale_fun, hn]
  · simp [Set.indicator_of_notMem hx, weightedScale_fun_eq_zero_of_notMem hx]

/-! ### Monotone limits of test integrals -/

/-- Monotone bounded continuous nonnegative tests whose extended values converge pointwise have
integrals increasing to the extended integral of the pointwise limit. -/
theorem weightedScale_iSup_integral {μ : Measure ℂ} [IsFiniteMeasure μ]
    (h : ℕ → BoundedContinuousFunction ℂ ℝ) (hnn : ∀ n x, 0 ≤ h n x)
    (hmono : ∀ x, Monotone (h · x)) {F : ℂ → ℝ≥0∞}
    (hlim : ∀ x, Tendsto (fun n => ENNReal.ofReal (h n x)) atTop (𝓝 (F x))) :
    ⨆ n, ENNReal.ofReal (∫ x, h n x ∂μ) = ∫⁻ x, F x ∂μ := by
  have hint (n : ℕ) : ENNReal.ofReal (∫ x, h n x ∂μ) = ∫⁻ x, ENNReal.ofReal (h n x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal ((h n).integrable μ) (ae_of_all _ (hnn n))
  have hmeas (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (h n x)) μ :=
    (ENNReal.measurable_ofReal.comp (h n).continuous.measurable).aemeasurable
  simp_rw [hint]
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ hmn => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hmono x hmn))) (lintegral_tendsto_of_tendsto_of_monotone hmeas
    (ae_of_all _ fun x _ _ hmn => ENNReal.ofReal_le_ofReal (hmono x hmn))
    (ae_of_all _ hlim))

/-- The weighted ball mass is the extended integral of the indicator of the ball times the
weight. -/
theorem weightedScale_mass_eq_lintegral (γ α r : ℝ) (μ : Measure ℂ) :
    weightedGmcBallMass γ μ α 0 r =
      ∫⁻ x, (Metric.ball 0 r).indicator (weightedScale_weight (-γ * α)) x ∂μ := by
  simp [lintegral_indicator Metric.isOpen_ball.measurableSet, weightedGmcBallMass,
    weightedScale_weight]

/-- The integrals of the cutoff tests increase to the weighted ball mass of a finite measure. -/
theorem weightedScale_iSup_test_integral (γ α r : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    ⨆ n, ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) r n x ∂μ) =
      weightedGmcBallMass γ μ α 0 r := by
  rw [weightedScale_mass_eq_lintegral]
  exact weightedScale_iSup_integral (fun n => weightedScale_test (-γ * α) r n)
    (fun n x => weightedScale_fun_nonneg _ r n x)
    (fun x _ _ hmn => weightedScale_fun_mono _ r x hmn)
    (fun x => weightedScale_fun_tendsto _ r x)

/-! ### Dilated tests -/

/-- Scaling the weight by a dilation: `c ^ β * |c⁻¹ x| ^ β = |x| ^ β`. -/
theorem weightedScale_weight_smul {c : ℝ} (hc : 0 < c) (β : ℝ) (x : ℂ) :
    ENNReal.ofReal (c ^ β) * weightedScale_weight β (c⁻¹ • x) = weightedScale_weight β x := by
  have hc' := inv_nonneg.2 hc.le
  unfold weightedScale_weight
  rw [norm_smul, Real.norm_of_nonneg hc', ENNReal.ofReal_mul hc',
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.ofReal_rpow_of_pos (inv_pos.2 hc), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le β), ← Real.mul_rpow hc.le hc',
    mul_inv_cancel₀ hc.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- A dilated point lies in the ball of radius `R` exactly when the original point lies in the ball
of radius `c * R`. -/
theorem weightedScale_smul_mem_ball_iff {c : ℝ} (hc : 0 < c) (R : ℝ) (x : ℂ) :
    c⁻¹ • x ∈ Metric.ball 0 R ↔ x ∈ Metric.ball 0 (c * R) := by
  simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  exact inv_mul_lt_iff₀ hc

/-- The target tests `x ↦ c ^ β * g_n (c⁻¹ • x)`. -/
def weightedScale_scaled (β c R : ℝ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  (c ^ β) • (weightedScale_test β R n).compContinuous ⟨fun x : ℂ => c⁻¹ • x, by fun_prop⟩

/-- The dilated test evaluates as the scaled composition. -/
theorem weightedScale_scaled_apply (β c R : ℝ) (n : ℕ) (x : ℂ) :
    weightedScale_scaled β c R n x = c ^ β * weightedScale_fun β R n (c⁻¹ • x) := rfl

/-- The dilated tests are nonnegative. -/
theorem weightedScale_scaled_nonneg {c : ℝ} (hc : 0 < c) (β R : ℝ) (n : ℕ) (x : ℂ) :
    0 ≤ weightedScale_scaled β c R n x :=
  mul_nonneg (Real.rpow_nonneg hc.le β) (weightedScale_fun_nonneg β R n _)

/-- The dilated tests increase with the index. -/
theorem weightedScale_scaled_mono {c : ℝ} (hc : 0 < c) (β R : ℝ) (x : ℂ) {m n : ℕ} (h : m ≤ n) :
    weightedScale_scaled β c R m x ≤ weightedScale_scaled β c R n x :=
  mul_le_mul_of_nonneg_left (weightedScale_fun_mono β R _ h) (Real.rpow_nonneg hc.le β)

/-- The dilated tests are supported in the dilated closed ball. -/
theorem weightedScale_scaled_tsupport_subset {c : ℝ} (hc : 0 < c) (β R : ℝ) (n : ℕ) :
    tsupport (weightedScale_scaled β c R n) ⊆ Metric.closedBall 0 (c * R) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra hxc
  apply hx
  rw [weightedScale_scaled_apply, weightedScale_fun_eq_zero_of_notMem (fun hmem =>
    hxc (Metric.ball_subset_closedBall ((weightedScale_smul_mem_ball_iff hc R x).1 hmem))), mul_zero]

/-- Composing the dilated test with the dilation recovers the source test, up to the factor
`c ^ β`. -/
theorem weightedScale_scaled_comp {c : ℝ} (hc : 0 < c) (β R : ℝ) (n : ℕ) (y : ℂ) :
    weightedScale_scaled β c R n (0 + c • y) = c ^ β * weightedScale_test β R n y := by
  simp [weightedScale_scaled_apply, hc.ne', weightedScale_test_apply]

/-- The dilated tests increase pointwise to the indicator of the smaller ball times the weight. -/
theorem weightedScale_scaled_tendsto {c : ℝ} (hc : 0 < c) (β R : ℝ) (x : ℂ) :
    Tendsto (fun n => ENNReal.ofReal (weightedScale_scaled β c R n x)) atTop
      (𝓝 ((Metric.ball 0 (c * R)).indicator (weightedScale_weight β) x)) := by
  conv => arg 1; ext n; rw [weightedScale_scaled_apply, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le β)]
  convert ENNReal.Tendsto.const_mul (weightedScale_fun_tendsto β R _)
    (Or.inr ENNReal.ofReal_ne_top) using 2
  by_cases hx : x ∈ Metric.ball 0 (c * R)
  · rw [Set.indicator_of_mem hx,
      Set.indicator_of_mem ((weightedScale_smul_mem_ball_iff hc R x).2 hx),
      weightedScale_weight_smul hc]
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (mt (weightedScale_smul_mem_ball_iff hc R x).1 hx), mul_zero]

/-! ### Measurability of the test integrals and weighted masses -/

/-- Test integrals of bounded continuous functions supported in a closed ball inside the unit disk
are a.e. measurable. -/
theorem weightedScale_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {r : ℝ} (hr : r ≤ 1)
    (f : BoundedContinuousFunction ℂ ℝ)
    (hf : tsupport f ⊆ Metric.closedBall 0 r) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P :=
  openSetScale_test_integral_aemeasurable P X hX γ M hM (Metric.closedBall 0 r)
    Metric.isClosed_closedBall.measurableSet
    (fun x hx => (by simpa using hx : ‖x‖ ≤ r).trans hr) f
    (boundedContinuousFunction_eq_zero_off_tsupport_subset f _ hf)

/-- The weighted mass of a ball inside the unit disk is a.e. measurable, as a supremum of
a.e. measurable test integrals. -/
theorem weightedScale_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α : ℝ) {r : ℝ} (hr : r ≤ 1) :
    AEMeasurable (fun ω => weightedGmcBallMass γ (M ω) α 0 r) P := by
  have h : (fun ω => weightedGmcBallMass γ (M ω) α 0 r) = fun ω =>
      ⨆ n, ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) r n x ∂M ω) := by
    funext ω
    have := hM.1 ω
    exact (weightedScale_iSup_test_integral γ α r _).symm
  exact h ▸ AEMeasurable.iSup fun n => ENNReal.measurable_ofReal.comp_aemeasurable
    (weightedScale_integral_aemeasurable P X hX γ M hM hr _
      (weightedScale_test_tsupport_subset _ r n))

/-! ### From laws of one-coordinate vectors to laws of extended values -/

/-- Equal laws of one-coordinate real vectors give equal laws of the corresponding extended values
`ENNReal.ofReal`. -/
theorem weightedScale_map_ofReal_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {x : Ω → ℝ} {y : Ω' → ℝ} (hx : AEMeasurable x P) (hy : AEMeasurable y Q)
    (h : Measure.map (fun ω (_ : Fin 1) => x ω) P = Measure.map (fun q (_ : Fin 1) => y q) Q) :
    Measure.map (fun ω => ENNReal.ofReal (x ω)) P =
      Measure.map (fun q => ENNReal.ofReal (y q)) Q := by
  have hΦ : Measurable (fun v : Fin 1 → ℝ => ENNReal.ofReal (v 0)) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply 0)
  refine Eq.trans (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hx)).symm ?_
  exact h ▸ AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hy)

/-! ### The law of the weighted mass -/

/-- The integral of a nonnegative bounded continuous test against a finite measure is monotone in
the test. -/
theorem weightedScale_ofReal_integral_mono {μ : Measure ℂ} [IsFiniteMeasure μ]
    {h h' : BoundedContinuousFunction ℂ ℝ} (hle : ∀ x, h x ≤ h' x) :
    ENNReal.ofReal (∫ x, h x ∂μ) ≤ ENNReal.ofReal (∫ x, h' x ∂μ) :=
  ENNReal.ofReal_le_ofReal (integral_mono (h.integrable μ) (h'.integrable μ) hle)

/-- Integrating the dilated test composed with the dilation recovers the source test integral up
to the constant `c ^ β`. -/
theorem weightedScale_integral_scaled_comp {c : ℝ} (hc : 0 < c) (β R : ℝ) (n : ℕ)
    (μ : Measure ℂ) :
    ∫ x, weightedScale_scaled β c R n (0 + c • x) ∂μ =
      c ^ β * ∫ x, weightedScale_test β R n x ∂μ := by
  simp_rw [weightedScale_scaled_comp hc]
  exact integral_const_mul _ _

/-- Passing the exact test laws to the monotone limit gives the law of the weighted mass. -/
theorem weightedScale_mass_law_of_test_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α : ℝ)
    {c R : ℝ} (hc : 0 < c) (hR1 : R ≤ 1) (hcR1 : c * R ≤ 1)
    {G : Measure ℝ} [IsProbabilityMeasure G] {s : ℝ → ℝ} (hs : Measurable s)
    (hs0 : ∀ w, 0 ≤ s w)
    (hvec : ∀ n : ℕ, Measure.map (fun ω (_ : Fin 1) =>
        ∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω) P =
      Measure.map (fun q => fun _ =>
        s q.2 * ∫ x, weightedScale_scaled (-γ * α) c R n (0 + c • x) ∂M q.1) (P.prod G)) :
    Measure.map (fun ω => weightedGmcBallMass γ (M ω) α 0 (c * R)) P =
      Measure.map (fun q => ENNReal.ofReal (s q.2) *
        (ENNReal.ofReal (c ^ (-γ * α)) * weightedGmcBallMass γ (M q.1) α 0 R)) (P.prod G) := by
  have : IsProbabilityMeasure P := hX.1
  have hκ : 0 ≤ c ^ (-γ * α) := Real.rpow_nonneg hc.le _
  have hfint (n : ℕ) : AEMeasurable (fun ω => ∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω) P :=
    weightedScale_integral_aemeasurable P X hX γ M hM hcR1 _
      (weightedScale_scaled_tsupport_subset hc _ R n)
  have hgint (n : ℕ) : AEMeasurable (fun ω => ∫ x, weightedScale_test (-γ * α) R n x ∂M ω) P :=
    weightedScale_integral_aemeasurable P X hX γ M hM hR1 _
      (weightedScale_test_tsupport_subset _ R n)
  have hgintQ (n : ℕ) : AEMeasurable
      (fun q : Ω × ℝ => ∫ x, weightedScale_test (-γ * α) R n x ∂M q.1) (P.prod G) :=
    (hgint n).comp_fst
  have hlaw (n : ℕ) : Measure.map (fun ω => ENNReal.ofReal
        (∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω)) P =
      Measure.map (fun q => ENNReal.ofReal (s q.2) * (ENNReal.ofReal (c ^ (-γ * α)) *
        ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) R n x ∂M q.1))) (P.prod G) := by
    have hy : AEMeasurable (fun q => s q.2 * (c ^ (-γ * α) *
        ∫ x, weightedScale_test (-γ * α) R n x ∂M q.1)) (P.prod G) :=
      (hs.comp measurable_snd).aemeasurable.mul (aemeasurable_const.mul (hgintQ n))
    rw [weightedScale_map_ofReal_eq (hfint n) hy (by
      rw [hvec n]
      refine congrArg (Measure.map · (P.prod G)) ?_
      funext q j
      rw [weightedScale_integral_scaled_comp hc])]
    refine congrArg (Measure.map · (P.prod G)) ?_
    funext q
    rw [ENNReal.ofReal_mul (hs0 _), ENNReal.ofReal_mul hκ]
  have key := weightedScale_map_iSup_eq
    (fun n ω => ENNReal.ofReal (∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω))
    (fun n (q : Ω × ℝ) => ENNReal.ofReal (s q.2) * (ENNReal.ofReal (c ^ (-γ * α)) *
      ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) R n x ∂M q.1)))
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hfint n))
    (fun n => (ENNReal.measurable_ofReal.comp (hs.comp measurable_snd)).aemeasurable.mul
      (aemeasurable_const.mul (ENNReal.measurable_ofReal.comp_aemeasurable (hgintQ n))))
    (fun ω m n hmn => by
      have := hM.1 ω
      exact weightedScale_ofReal_integral_mono fun x => weightedScale_scaled_mono hc _ R x hmn)
    (fun q m n hmn => by
      have := hM.1 q.1
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (weightedScale_ofReal_integral_mono
        (weightedScale_fun_mono _ R · hmn))))
    hlaw
  have hA : (fun ω => ⨆ n, ENNReal.ofReal
      (∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω)) =
      fun ω => weightedGmcBallMass γ (M ω) α 0 (c * R) := by
    funext ω
    have := hM.1 ω
    /- The integrals of the dilated tests increase to the weighted mass of the smaller ball. -/
    rw [weightedScale_mass_eq_lintegral]
    exact weightedScale_iSup_integral (fun n => weightedScale_scaled (-γ * α) c R n)
      (fun n x => weightedScale_scaled_nonneg hc _ R n x)
      (fun x _ _ hmn => weightedScale_scaled_mono hc _ R x hmn)
      (fun x => weightedScale_scaled_tendsto hc _ R x)
  rw [hA] at key
  conv at key => rhs; lhs; equals fun q => ENNReal.ofReal (s q.2) * (ENNReal.ofReal (c ^ (-γ * α)) *
    weightedGmcBallMass γ (M q.1) α 0 R) =>
    funext q
    have := hM.1 q.1
    rw [← weightedScale_iSup_test_integral, ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact key

/-! ### Moment scaling -/

/-- A finite nonzero factor splits off a real power from a product. -/
theorem weightedScale_mul_rpow {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (y : ℝ≥0∞) (p : ℝ) :
    (x * y) ^ p = x ^ p * y ^ p := by
  simp [ENNReal.mul_rpow_eq_ite, hx0, hxt]

/-- Transfer of `p`th moments through a law identity of extended masses with an independent
positive finite scale factor. -/
theorem weightedScale_moment_transfer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Measure ℝ} [IsProbabilityMeasure G] {A : ℝ → ℝ≥0∞} (hA : Measurable A)
    (hA0 : ∀ w, A w ≠ 0) (hAt : ∀ w, A w ≠ ⊤) {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤)
    {Wt WR : Ω → ℝ≥0∞} (hWt : AEMeasurable Wt P) (hWR : AEMeasurable WR P)
    (hlaw : Measure.map Wt P =
      Measure.map (fun q : Ω × ℝ => A q.2 * (K * WR q.1)) (P.prod G)) (p : ℝ) :
    ∫⁻ ω, Wt ω ^ p ∂P = (K ^ p * ∫⁻ ω, WR ω ^ p ∂P) * ∫⁻ w, A w ^ p ∂G := by
  have hψ : Measurable (fun x : ℝ≥0∞ => x ^ p) := ENNReal.continuous_rpow_const.measurable
  have hWs : AEMeasurable (fun q : Ω × ℝ => A q.2 * (K * WR q.1)) (P.prod G) :=
    (hA.comp measurable_snd).aemeasurable.mul (aemeasurable_const.mul hWR.comp_fst)
  have hpow : AEMeasurable (WR · ^ p) P := hψ.comp_aemeasurable hWR
  trans ∫⁻ q, (K ^ p * WR q.1 ^ p) * A q.2 ^ p ∂P.prod G
  · refine Eq.trans (lintegral_map' hψ.aemeasurable hWt).symm ?_
    rw [hlaw]
    refine Eq.trans (lintegral_map' hψ.aemeasurable hWs) ?_
    refine lintegral_congr fun q => ?_
    rw [weightedScale_mul_rpow (hA0 _) (hAt _), weightedScale_mul_rpow hK0 hKt, mul_comm]
  refine Eq.trans (lintegral_prod_mul (f := fun ω => K ^ p * WR ω ^ p) (g := fun w => A w ^ p)
    (aemeasurable_const.mul hpow) ((hψ.comp hA).aemeasurable)) ?_
  rw [lintegral_const_mul'' _ hpow]

/-- The weight factor `c ^ β` raised to the order `p` combines with a further power of `c` into one
power of `c`. -/
theorem weightedScale_factor_pow {c : ℝ} (hc : 0 < c) (β p ξ : ℝ) :
    ENNReal.ofReal (c ^ β) ^ p * ENNReal.ofReal (c ^ ξ) = ENNReal.ofReal (c ^ (β * p + ξ)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc β), ← Real.rpow_mul hc.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← Real.rpow_add hc]

/-- Exact scaling of the `p`th moment of the singular weighted mass about the center `0` of the
logarithmic chart, for every `IsGMCOf` version and every real order. The weighted mass may be
infinite, and the extended-power conventions are retained. -/
theorem gmc_weighted_ball_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α : ℝ)
    {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R) (hRsmall : R < 1) (p : ℝ) :
    weightedGmcBallMoment P M γ α 0 (c * R) p =
      ENNReal.ofReal (c ^ ((2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        weightedGmcBallMoment P M γ α 0 R p := by
  /- Exact affine law of the singular weighted mass: the weighted mass of `B(0, c R)` has the law of
the weighted mass of `B(0, R)` multiplied by `c ^ (-γ α)` and by the independent Gaussian factor
`c ^ 2 * exp (γ w - γ ^ 2 / 2 * (-log c))`. -/
  have weightedScale_mass_law :
      Measure.map (fun ω => weightedGmcBallMass γ (M ω) α 0 (c * R)) P =
        Measure.map (fun q => ENNReal.ofReal
            (c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c))) *
          (ENNReal.ofReal (c ^ (-γ * α)) * weightedGmcBallMass γ (M q.1) α 0 R))
          (P.prod (gaussianReal 0 ⟨-Real.log c,
            neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
    have : IsProbabilityMeasure (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
      instIsProbabilityMeasureGaussianReal 0 _
    have hcR := mul_le_of_le_one_left hR.le hc1
    refine weightedScale_mass_law_of_test_law P X hX γ M hM α hc hRsmall.le
      (hcR.trans hRsmall.le)
      (s := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))) (by fun_prop)
      (fun w => by positivity) fun n => ?_
    exact gmc_affine_test_vector_law P X hX γ M hM (a := 0) hc hc1 hR hRsmall (by
      simpa using lt_of_le_of_lt hcR hRsmall)
      (fun _ : Fin 1 => weightedScale_scaled (-γ * α) c R n)
      (fun _ x => weightedScale_scaled_nonneg hc _ R n x)
      (fun _ => weightedScale_scaled_tsupport_subset hc _ R n)
  have : IsProbabilityMeasure P := hX.1
  have : IsProbabilityMeasure (gaussianReal 0 ⟨-Real.log c,
      neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
    instIsProbabilityMeasureGaussianReal 0 _
  have hmom := weightedScale_moment_transfer
    (A := fun w => ENNReal.ofReal (c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))))
    (by fun_prop) (fun w => (ENNReal.ofReal_pos.2 (by positivity)).ne')
    (fun w => ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc _)).ne' ENNReal.ofReal_ne_top
    (weightedScale_mass_aemeasurable P X hX γ M hM α ((mul_le_of_le_one_left hR.le hc1).trans hRsmall.le))
    (weightedScale_mass_aemeasurable P X hX γ M hM α hRsmall.le)
    (weightedScale_mass_law) p
  have hgauss := gaussianScaleFactor_rpow_integral γ c p hc hc1
  unfold weightedGmcBallMoment
  simp only [ENNReal.rpow_eq_pow] at hgauss ⊢
  rw [hmom, hgauss, mul_right_comm, weightedScale_factor_pow hc]
  ring

end DOZZ.Proofs
