module

public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.Moments.ExactScaleLimit
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.Construction.GMCGeneralTiltRawCutoff
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Moments.CircleScale
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.FieldChaosConvexPower
public import DOZZ.GMC.FieldChaosConvexPower
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- A continuous cutoff increasing to the indicator of an open set `U`. It vanishes off `U` and
saturates at `1` once the distance to `Uᶜ` exceeds `1 / n`. -/
def openSetApproxFun (U : Set ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  min 1 ((n : ℝ) * Metric.infDist x Uᶜ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {c : ℝ} {G : Measure ℝ}
  (γ : ℝ) (hγ : 0 < γ) {x : ℂ} (hX : IsEquatorGFF P X) (hγ2 : γ < 2) [IsProbabilityMeasure G]
  {U : Set ℂ} (hne : Uᶜ.Nonempty) {s : ℝ → ℝ} {Xc : Ω → ℂ → ℝ → ℝ} {R : ℝ} {a : ℂ} (hc : 0 < c)
  (hs : Measurable s) {M : Ω → Measure ℂ} (hXc : IsCircleAverage P X Xc) (hM : IsGMCOf P X γ M)
  {r : ℝ} (hr : 0 ≤ r) (z₀ : ℂ) (hU : IsOpen U) {f : ℕ → BoundedContinuousFunction ℂ ℝ} (z : ℂ)
  {A : Set ℂ} (hA : MeasurableSet A) (n : ℕ) (hc1 : c ≤ 1) {w : ℂ → ℝ≥0} (hR : 0 ≤ R) (ρ : ℝ)
  (hRsmall : R < 1) {y : ℂ} {B : Set ℂ} (hTsmall : ‖a‖ + c * R < 1) (μ : Measure ℂ)
  (hUR : U ⊆ Metric.closedBall 0 R) (hw : Measurable w) [IsFiniteMeasure μ] (p : ℝ) {ω : Ω}

theorem openSetApproxFun_continuous :
    Continuous (openSetApproxFun U n) := by
  unfold openSetApproxFun
  fun_prop

theorem openSetApproxFun_bounds (U : Set ℂ) (n : ℕ) (x : ℂ) :
    0 ≤ openSetApproxFun U n x ∧ openSetApproxFun U n x ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg), min_le_left _ _⟩

theorem openSetApproxFun_eq_zero_of_notMem (hx : x ∉ U) :
    openSetApproxFun U n x = 0 := by
  have h : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem (by assumption)
  simp [openSetApproxFun, h]

/-- The open-set approximants as bounded continuous functions. -/
def openSetApprox (U : Set ℂ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (openSetApproxFun U n)
    (openSetApproxFun_continuous (U := U) n) 1 (fun x => by
      have h := openSetApproxFun_bounds U n x
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)

theorem openSetApprox_apply :
    openSetApprox U n x = openSetApproxFun U n x := rfl

/-- Off the open set the cutoffs vanish, so their topological support stays in any closed set
containing it. -/
theorem openSetApprox_tsupport_subset {U K : Set ℂ} (hK : IsClosed K) (hUK : U ⊆ K) (n : ℕ) :
    tsupport (openSetApprox U n) ⊆ K := by
  refine closure_minimal (fun x hx => hUK ?_) hK
  by_contra hxU
  exact hx (openSetApproxFun_eq_zero_of_notMem n hxU)

/-- The cutoffs converge pointwise to the indicator of an open set with nonempty complement. -/
theorem openSetApproxFun_tendsto {U : Set ℂ} (hU : IsOpen U) (hne : Uᶜ.Nonempty) (x : ℂ) :
    Tendsto (fun n : ℕ => openSetApproxFun U n x) atTop
      (𝓝 (U.indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ U
  · simpa [hx] using  tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop.atTop_mul_const ((hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (by grind) : 0 < Metric.infDist x Uᶜ)).eventually_ge_atTop 1).mono fun n hn => by simp [openSetApproxFun, hn]) 
  · simpa [hx] using  by simp [ fun n => openSetApproxFun_eq_zero_of_notMem n hx ] 

include hA in
/-- Dominated convergence for cutoffs with values in `[0, 1]` converging pointwise to the indicator
of a measurable set. -/
theorem openSetScale_integral_tendsto_of_pointwise (hbd : ∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (A.indicator (fun _ => 1) x))) :
    Tendsto (fun n  => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real A)) := by
  have hdom : ∀ n, ∀ᵐ x ∂μ, ‖_‖ ≤ (1 : ℝ) := fun n =>
    ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbd n x).1]
      grind
  have hconv := tendsto_integral_of_dominated_convergence _
    (fun n => (f n).continuous.measurable.aestronglyMeasurable)
    (integrable_const 1) hdom (ae_of_all _ hlim)
  simp_all

include hne hU in
/-- Integrals of the open-set cutoffs converge to the mass of the open set. -/
theorem openSetApprox_integral_tendsto :
    Tendsto (fun n  => ∫ x, openSetApprox U n x ∂μ) atTop (𝓝 (μ.real U)) :=
  openSetScale_integral_tendsto_of_pointwise hU.measurableSet μ (openSetApproxFun_bounds U) (openSetApproxFun_tendsto hU hne)

/-- The affine image of a set under `y ↦ a + c • y` is the preimage under the inverse map. -/
theorem openSetScale_image_eq_preimage (hc : c ≠ 0) :
    (fun y  => a + c • y) '' U = (fun y  => c⁻¹ • (y - a)) ⁻¹' U :=
  congrFun (Set.image_eq_preimage_of_inverse
     fun x => by simp [hc]  fun y => by simp [hc]) U

include hU in
/-- The affine image of an open set is open. -/
theorem openSetScale_image_isOpen (hc : c ≠ 0) :
    IsOpen ((fun y  => a + c • y) '' U) := by
  rw [openSetScale_image_eq_preimage   hc]
  exact hU.preimage (by fun_prop)

include hUR

include hc in
/-- The affine image of a subset of `closedBall 0 R` lies in `closedBall a (c * R)`. -/
theorem openSetScale_image_subset_closedBall :
    (fun y  => a + c • y) '' U ⊆ Metric.closedBall a (c * R) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa using hUR hx
  simp_all [Real.norm_of_nonneg hc.le]

/-- A subset of a closed ball has nonempty complement. -/
theorem openSetScale_compl_nonempty :
    Uᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℂ R
  exact ⟨x, fun hxU => absurd (by simpa using hUR hxU) (not_le_of_gt hx)⟩

omit hUR

/-- Pulling back the centered cutoff of `U` by the inverse affine map `y ↦ c⁻¹ • (y - a)`. -/
def openSetAffineApprox (U : Set ℂ) (a : ℂ) (c : ℝ) (n : ℕ) :
    BoundedContinuousFunction ℂ ℝ :=
  (openSetApprox U n).compContinuous ⟨fun y => c⁻¹ • (y - a), by fun_prop⟩

theorem openSetAffineApprox_apply :
    openSetAffineApprox U a c n y = openSetApproxFun U n (c⁻¹ • (y - a)) := rfl

/-- Applying the affine map to the pulled-back cutoff recovers the source cutoff. -/
theorem openSetAffineApprox_comp_affine (U : Set ℂ) (a : ℂ) {c : ℝ} (hc : c ≠ 0) (n : ℕ)
    (x : ℂ) : openSetAffineApprox U a c n (a + c • x) = openSetApprox U n x := by
  simp_all [openSetAffineApprox_apply, openSetApprox_apply]

/-- The affine pullback cutoff has support inside any closed set containing the affine image. -/
theorem openSetAffineApprox_tsupport_subset {U : Set ℂ} {a : ℂ} {c : ℝ} (hc : c ≠ 0)
    {K : Set ℂ} (hK : IsClosed K) (hUK : (fun y  => a + c • y) '' U ⊆ K) (n : ℕ) :
    tsupport (openSetAffineApprox U a c n) ⊆ K := by
  refine closure_minimal (fun y hy => hUK ?_) hK
  rw [openSetScale_image_eq_preimage   hc, Set.mem_preimage]
  by_contra hyU
  exact hy (openSetApproxFun_eq_zero_of_notMem n hyU)

include hne hU in
/-- Integrals of the affine pullback cutoffs converge to the mass of the affine image. -/
theorem openSetAffineApprox_integral_tendsto (hc : c ≠ 0) :
    Tendsto (fun n  => ∫ y, openSetAffineApprox U a c n y ∂μ) atTop
      (𝓝 (μ.real ((fun y  => a + c • y) '' U))) := by
  refine openSetScale_integral_tendsto_of_pointwise (openSetScale_image_isOpen  hU hc).measurableSet μ (fun n y => openSetApproxFun_bounds ..) fun y => ?_
  have h := openSetApproxFun_tendsto hU hne (c⁻¹ • (y - a))
  have hind : ((fun y : ℂ => c⁻¹ • (y - a)) ⁻¹' U).indicator (fun _ => (1 : ℝ)) y =
      _ :=
    Set.indicator_comp_right (s := U) (g := fun _ => (1 : ℝ)) _
  rw [openSetScale_image_eq_preimage   hc, hind]
  assumption

include hX hM in
/-- Cutoffs supported in a closed ball inside the unit disk have a.e. measurable test integrals,
and these converge in measure to the real mass of the limit set. -/
theorem openSetScale_cutoff_tendstoInMeasure (hzr : ‖z‖ + r ≤ 1) (hsupp : ∀ n, tsupport (f n : ℂ → ℝ) ⊆ Metric.closedBall z r) (hlim : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real A))) :
    (∀ n, AEMeasurable (fun ω => ∫ x, f n x ∂M ω) P) ∧
      TendstoInMeasure P (fun n ω => ∫ x, f n x ∂M ω) atTop (fun ω => (M ω A).toReal) := by
  have  := hX.1
  have hmeas n  :=
    gmc_test_integral_aemeasurable_of_support hX hM Metric.isClosed_closedBall.measurableSet (by
      intro x hx
      have hx' : ‖x - z‖ ≤ r := by simpa [dist_eq_norm] using hx
      calc _ = ‖ x - z  + z‖ := by simp
        _ ≤ 1 := (norm_add_le _ _).trans (by linarith)) (boundedContinuousFunction_eq_zero_off_tsupport_subset (hsupp n))
  refine ⟨hmeas, tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable)
    (ae_of_all P fun ω => ?_)⟩
  have := hM.1 ω
  exact hlim _

include hs in
/-- If the cutoff vectors have equal laws for every `n` and the cutoff integrals converge in measure
to the masses, then the limiting mass vectors have equal laws. The target side lives on `Ω` and the
source side on the product with an independent factor `G`, scaled by a measurable function `s`. -/
theorem openSetScale_limit_law [IsProbabilityMeasure P] (If Ig : ℕ → Ω → ℝ) (mA mB : Ω → ℝ) (hIf : ∀ n, AEMeasurable (If n) P) (hIg : ∀ n, AEMeasurable (Ig n) P) (hmA : AEMeasurable mA P) (hmB : AEMeasurable mB P) (hfconv : TendstoInMeasure P If atTop mA) (hgconv : TendstoInMeasure P Ig atTop mB) (hlaw : ∀ n, Measure.map (fun ω (_ : Fin 1) => If n ω) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * Ig n q.1) (P.prod G)) :
    Measure.map (fun ω (_ : Fin 1) => mA ω) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * mB q.1) (P.prod G) := gmc_limit_test_vector_law _ _ (fun n => aemeasurable_pi_iff.2 fun _ => hIf n) (fun n => aemeasurable_pi_iff.2 fun _ => (hs.comp measurable_snd).aemeasurable.mul (by fun_prop)) (by fun_prop) (by fun_prop) hlaw (fun _ => hfconv) fun _ => tendstoInMeasure_mul_snd_of_tendstoInMeasure Ig mB s hs hgconv

include hA hX hM hγ hγ2 hRsmall hTsmall in
/-- The exact affine mass law for any pair of measurable sets with cutoff approximants: the
cutoffs `f n` on the target and `g n` on the source are nonnegative, supported in the target and
source closed balls, related by `f n (a + c • x) = g n x`, and their integrals converge to the
masses of the two sets. -/
theorem openSetScale_mass_law_of_approx (hR : 0 < R) (hB : MeasurableSet B) {g : ℕ → BoundedContinuousFunction ℂ ℝ} (hfNonneg : ∀ n x, 0 ≤ f n x) (hfSupport : ∀ n, tsupport (f n : ℂ → ℝ) ⊆ Metric.closedBall a (c * R)) (hgSupport : ∀ n, tsupport (g n : ℂ → ℝ) ⊆ Metric.closedBall 0 R) (hfg : ∀ n x, f n (a + c • x) = g n x) (hfLim : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (μ.real A))) (hgLim : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (μ.real B))) :
    Measure.map (fun ω : Ω => fun _ : Fin 1 => (M ω A).toReal) P =
    Measure.map (fun p : Ω × ℝ => fun _ : Fin 1 =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 *  -Real.log c ) * (M p.1 B).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsProbabilityMeasure (gaussianReal 0 ⟨-_,
      neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
    instIsProbabilityMeasureGaussianReal ..
  obtain ⟨hfmeas, hfconv⟩ := openSetScale_cutoff_tendstoInMeasure (z := a) (r := c * R) γ hX hM hTsmall.le hfSupport hfLim
  obtain ⟨hgmeas, hgconv⟩ := openSetScale_cutoff_tendstoInMeasure (z := 0) (r := R) γ hX hM (by simpa using hRsmall.le) hgSupport hgLim
  refine openSetScale_limit_law (s := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))) (by fun_prop) _ _ _ _ hfmeas hgmeas (ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA)) (ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B hB)) hfconv hgconv fun n => ?_
  have h := gmc_affine_test_vector_law (a := a) (c := c) (R := R) hX hM hc hc1 hR hRsmall hTsmall (fun _ : Fin 1 => f n) (fun _ => hfNonneg n) fun _ => hfSupport n
  simp_all

/-- Integrating an extended power against the one-coordinate pushforward of a real function. -/
theorem openSetScale_lintegral_map_fin_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ} (hφ : AEMeasurable φ μ) :
    ∫⁻ v, ENNReal.rpow (ENNReal.ofReal (v 0)) p ∂Measure.map (fun x (_ : Fin 1) => φ x) μ =
      ∫⁻ x, ENNReal.rpow (ENNReal.ofReal (φ x)) p ∂μ := by
  have hψ : Measurable  fun v : Fin 1 → ℝ => ENNReal.rpow (ENNReal.ofReal _) p  :=
    ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply 0))
  rw [lintegral_map' hψ.aemeasurable (by fun_prop)]

include hs in
/-- Moment transfer through an equality of mass laws: if the mass vector of `A` has the law of the
mass of `B` scaled by an independent factor `s w`, then the `p`th moments are related by the `p`th
moment of the factor. -/
theorem openSetScale_moment_transfer [IsProbabilityMeasure P] (hfin : ∀ ω, IsFiniteMeasure (M ω)) (hmassA : AEMeasurable (fun ω => M ω A) P) (hmassB : AEMeasurable (fun ω => M ω B) P) (hLaw : Measure.map (fun ω : Ω => fun _ : Fin 1 => (M ω A).toReal) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => s q.2 * (M q.1 B).toReal) (P.prod G)) :
    gmcMassMoment P M A p =
      gmcMassMoment P M B p * ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (s w)) p ∂G := by
  have hprodMeas : AEMeasurable (fun q : _ => s q.2 * (M q.1 B).toReal) (P.prod G) :=
    (hs.comp measurable_snd).aemeasurable.mul (ENNReal.measurable_toReal.comp_aemeasurable hmassB).comp_fst
  exact ((Eq.trans (by
refine lintegral_congr fun ω => ?_
simp) (openSetScale_lintegral_map_fin_one p (ENNReal.measurable_toReal.comp_aemeasurable hmassA)).symm).trans (Eq.trans (by grind) (openSetScale_lintegral_map_fin_one p hprodMeas))).trans (Eq.trans (by
     refine lintegral_congr fun q => ?_
     rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simp)]
     simpa [mul_comm] using
       ENNReal.mul_rpow_of_ne_top   ENNReal.ofReal_ne_top (measure_ne_top _ B) p) (lintegral_prod_mul (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hmassB) (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                                                                             (ENNReal.measurable_ofReal.comp_aemeasurable hs.aemeasurable))))

include hU hc hUR hX hM hγ hγ2 hRsmall hTsmall hc1 in
/-- Exact scaling of the `p`th moment of the mass of an open set `U ⊆ closedBall 0 R` under the
affine map `y ↦ a + c • y`, for every `IsGMCOf` version and every real order. At zero mass the
extended-power convention is retained, in particular zero to a negative power is infinite. -/
theorem gmc_affine_openSet_moment_scale (hR : 0 < R) :
    gmcMassMoment P M ((fun y => a + c • y) '' U) p =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        gmcMassMoment P M U p := by
  have : IsProbabilityMeasure P := hX.1
  have : IsProbabilityMeasure (gaussianReal 0 ⟨-_,
      neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
    instIsProbabilityMeasureGaussianReal ..
  rw [openSetScale_moment_transfer (s := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 *  -Real.log c )) (by fun_prop) p hM.1 (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      (openSetScale_image_isOpen (a := a) hU hc.ne').measurableSet) (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM U hU.measurableSet) (have hne := openSetScale_compl_nonempty hUR
     openSetScale_mass_law_of_approx γ hγ hX hγ2 hc hM (openSetScale_image_isOpen (a := a) hU hc.ne').measurableSet hc1 hRsmall hTsmall hR hU.measurableSet (fun n _ => (openSetApproxFun_bounds U n _).1) (openSetAffineApprox_tsupport_subset hc.ne' Metric.isClosed_closedBall
    (openSetScale_image_subset_closedBall (a := a) hc hUR)) (openSetApprox_tsupport_subset Metric.isClosed_closedBall hUR) (openSetAffineApprox_comp_affine U a hc.ne') (fun μ _ => openSetAffineApprox_integral_tendsto hne hU μ hc.ne') fun μ _ => openSetApprox_integral_tendsto hne hU μ),
    gaussianScaleFactor_rpow_integral γ hc p hc1, mul_comm]

include hX hXc in
/-- The circle field translated by `z` is a jointly measurable centered Gaussian field. -/
theorem circleAverage_translate_isCenteredGaussianField :
    IsCenteredGaussianField P  fun ω y => Xc ω (y + z) r  :=
  ⟨(hXc.1 r).comp (measurable_fst.prodMk (measurable_snd.add_const z)),
    fun _ y => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
      fun i => (y i + z, r)⟩

/-- The translated weight: the bounded weight times the reference density at the translated
point. -/
def translatedWeight (w : ℂ → ℝ≥0) (z : ℂ) (y : ℂ) : ℝ≥0 :=
  w y * (normPlus (y + z) ^ (-4 : ℝ)).toNNReal

theorem measurable_normPlus : Measurable normPlus :=
  measurable_const.max measurable_norm

theorem one_le_normPlus : 1 ≤ normPlus x := le_max_left _ _

theorem normPlus_rpow_neg_four_le_one : normPlus x ^ (-4 : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos  one_le_normPlus  (by norm_num)

include hX hXc hw in
/-- A translated weighted cutoff mass is the continuum Wick mass of the translated circle field. -/
theorem translated_cutoff_mass_eq_fieldChaosMass :
    (∫⁻ x in Metric.ball z ρ, (w (x - z)) ∂regularizedGMC P Xc γ r ω) =
      fieldChaosMass P (fun ω y => Xc ω (y + z) r) (volume.restrict (Metric.ball 0 ρ))
        (translatedWeight w z) γ ω := by
  let _ := hX.1
  set E : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))
    with hE
  have hEm : Measurable E := by
    rw [hE]
    exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((((hXc.1 r).comp (measurable_const.prodMk measurable_id)).const_mul γ).sub ((((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable.const_mul _))).mul (measurable_normPlus.pow_const _))
  have hwz : Measurable (fun x : ℂ => (w (x - z) : ℝ≥0∞)) :=
    (hw.comp (measurable_id.sub_const z)).coe_nnreal_ennreal
  -- unfold the cutoff measure as a density against Lebesgue measure
  rw [show (∫⁻ x in Metric.ball z ρ, (w _) ∂regularizedGMC ..) =
      ∫⁻ x, (Metric.ball z ρ).indicator (fun x => (w (x - z) : ℝ≥0∞) * E x) x by
      rw [regularizedGMC, restrict_withDensity Metric.isOpen_ball.measurableSet, lintegral_withDensity_eq_lintegral_mul _ hEm hwz,
        ← lintegral_indicator Metric.isOpen_ball.measurableSet]
      have hfun : (E * fun x => (w (x - z) : ℝ≥0∞)) = fun x => (w (x - z) : ℝ≥0∞) * E x := by
        funext x
        exact mul_comm _ (w (x - z) : ℝ≥0∞)
      grind, ← lintegral_add_right_eq_self _ z, fieldChaosMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Metric.ball (0 : ℂ) ρ
  · rw [Set.indicator_of_mem ((show y + z ∈ Metric.ball z ρ ↔ y ∈ Metric.ball _ ρ by simp).mpr hy), Set.indicator_of_mem hy]
    simp only [hE, add_sub_cancel_right, translatedWeight, ENNReal.coe_mul]
    rw [ENNReal.ofReal_mul (by positivity),
      show (normPlus _ ^ (-4 : ℝ)).toNNReal =
        ENNReal.ofReal _ from rfl]
    ring
  simp_all

/-- Multiplying by a positive finite constant commutes with every real power. -/
theorem ennreal_mul_rpow_of_ne_zero_ne_top {a y : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (z : ℝ) :
    (a * y) ^ z = a ^ z * y ^ z := by
  rw [ENNReal.mul_rpow_eq_ite]
  grind

/-- Real powers with nonpositive exponent are antitone on `ℝ≥0∞`. -/
theorem ennreal_rpow_antitone_of_nonpos {u v : ℝ≥0∞} (huv : u ≤ v) {z : ℝ} (hz : z ≤ 0) :
    v ^ z ≤ u ^ z := by
  rw [show v ^ z = (v ^ (-z))⁻¹ by simp [← ENNReal.rpow_neg], show u ^ z = (u ^ (-z))⁻¹ by simp [← ENNReal.rpow_neg]]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow huv (by linarith))

/-- Two-sided comparison up to a factor `a ≥ 1` transfers to every real power, with factor
`a ^ |p|`. -/
theorem ennreal_rpow_le_of_two_sided {a x y : ℝ≥0∞} (ha : 1 ≤ a) (hat : a ≠ ⊤) (h1 : x ≤ a * y) (h2 : y ≤ a * x) : x ^ p ≤ a ^ |p| * y ^ p := by
  have ha0  := (lt_of_lt_of_le zero_lt_one ha).ne'
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, ← ennreal_mul_rpow_of_ne_zero_ne_top  ha0 hat p]
    gcongr
  · rw [abs_of_neg hp]
    have hax : a ^ p * x ^ p ≤ y ^ p := by
      rw [← ennreal_mul_rpow_of_ne_zero_ne_top  ha0 hat p]
      exact ennreal_rpow_antitone_of_nonpos h2 hp.le
    calc _ = a ^ (-p) * (a ^ p * x ^ p) := by rw [← mul_assoc, show a ^ (-p) * a ^ p = 1 by simp [← ENNReal.rpow_add _ _ ha0 hat], one_mul]
      _ ≤ _ := by gcongr

include hX hXc hr hR in
/-- The circle covariance at two pairs of points with the same difference differs by at most
twice the chart remainder. -/
theorem translated_covariance_abs_sub_le {y' : ℂ} (hy : ‖y + z‖ ≤ R) (hy' : ‖y' + z‖ ≤ R) (hy₀ : ‖y + z₀‖ ≤ R) (hy₀' : ‖y' + z₀‖ ≤ R) :
    |(∫ ω, Xc ω (y + z) r * Xc ω (y' + z) r ∂P) -
        (∫ ω, Xc ω (y + z₀) r * Xc ω (y' + z₀) r ∂P)| ≤
      2 * (Real.log 3 + 2 * Real.log (1 + R)) := by
  have h1 := circleField_covariance_le_log hX hXc r _ _ hy hy' hR hr
  have h2 := circleField_covariance_ge_log hX hXc r _ _ hy hy' hR hr
  have h3 := circleField_covariance_le_log hX hXc r _ _ hy₀ hy₀' hR hr
  have h4 := circleField_covariance_ge_log hX hXc r _ _ hy₀ hy₀' hR hr
  have hd :  y + z  - (y' + z) =  y + z₀  - (y' + z₀) := by ring
  grind

/-- A pointwise weight comparison passes to continuum Wick masses. -/
theorem fieldChaosMass_le_const_mul_of_weight {S : Type*} [MeasurableSpace S] {Φ : Ω → S → ℝ} {ν : Measure S} (h₁ h₂ : S → ℝ≥0) {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ∀ᵐ x ∂ν,  h₁ x  ≤ a * h₂ x) :
    fieldChaosMass P Φ ν h₁ γ ω ≤ a * fieldChaosMass P Φ ν h₂ γ ω := by
  unfold fieldChaosMass
  rw [← lintegral_const_mul' _ _ ha]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  rw [← mul_assoc]
  gcongr

include hR

/-- On a bounded chart the translated weights at two centers are comparable. -/
theorem translatedWeight_le_mul (hy : ‖y + z₀‖ ≤ R) :
     translatedWeight w z y  ≤ ENNReal.ofReal ((1 + R) ^ 4) * translatedWeight w z₀ y := by
  unfold translatedWeight
  have hnR : normPlus _ ≤ 1 + R := max_le (by linarith) (by linarith)
  have hpos : 0 < normPlus (y + z₀) := lt_of_lt_of_le zero_lt_one  one_le_normPlus 
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ← mul_assoc, mul_comm (ENNReal.ofReal _) _,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [show (normPlus _ ^ (-4 : ℝ)).toNNReal =
      ENNReal.ofReal _ from rfl,
    show (normPlus _ ^ (-4 : ℝ)).toNNReal =
      ENNReal.ofReal _ from rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((normPlus_rpow_neg_four_le_one).trans (by
      rw [Real.rpow_neg hpos.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      gcongr))

include hX hXc hw hr in
/-- Location transfer of every real moment of a weighted cutoff mass at a fixed cutoff. -/
theorem cutoff_translate_moment_le (hzR : ‖z‖ + ρ ≤ R) (hz₀R : ‖z₀‖ + ρ ≤ R) (c : ℝ≥0) (hwc : ∀ y, w y ≤ c) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ,  w (x - z)  ∂regularizedGMC P Xc γ r ω) ^ p ∂P ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, (∫⁻ x in Metric.ball z₀ ρ,  w (x - z₀) 
          ∂regularizedGMC P Xc γ r ω) ^ p ∂P := by
  set C : ℝ := 2 * (Real.log 3 + 2 * Real.log _) with hCdef
  have hC : 0 ≤ C := by
    bound
  set ν : Measure ℂ := volume.restrict (Metric.ball 0 ρ) with hνdef
  have hνfin : IsFiniteMeasure ν := by
    rw [hνdef]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set Φ : Ω → ℂ → ℝ := fun ω y => Xc ω (y + z) r with hΦdef
  set Ψ : Ω → ℂ → ℝ := fun ω y => Xc ω (y + z₀) r with hΨdef
  have hΦ  :=
    circleAverage_translate_isCenteredGaussianField (r := r) hX hXc z
  have hΨ  :=
    circleAverage_translate_isCenteredGaussianField (r := r) hX hXc z₀
  simp only [ translated_cutoff_mass_eq_fieldChaosMass (r := r) γ hX hXc z ρ hw ,  translated_cutoff_mass_eq_fieldChaosMass (r := r) γ hX hXc z₀ ρ hw ]
  have hh : Measurable (translatedWeight w z) := by
      unfold translatedWeight
      fun_prop [normPlus]
  have hhb : ∃ c' , ∀ y, translatedWeight w z y ≤ c' :=
    ⟨c,  by
      intro y
      unfold translatedWeight
      exact LE.le.trans_eq (by
              gcongr
              · grind
              · exact Real.toNNReal_le_one.mpr  normPlus_rpow_neg_four_le_one ) (mul_one c) ⟩
  -- points of the reference ball stay in the chart after either translation
  have hin y : ‖y‖ < ρ → ‖y + z‖ ≤ R ∧ ‖y + z₀‖ ≤ R := by
    intro hy
    exact ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  have hball : ∀ᵐ y ∂ν, ‖y‖ < ρ := by
    rw [hνdef]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    simpa using hy
  have hcov : ∀ᵐ q ∂ν.prod ν,
      |(∫ ω, Φ ω q.1 * Φ ω q.2 ∂P) - (∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂P)| ≤ C := by
    rw [show ν.prod ν = (volume.prod volume).restrict
        _ by rw [hνdef, Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet)] with q hq
    have h1 := hin q.1 (by simpa using hq.1)
    have h2 := hin q.2 (by simpa using hq.2)
    grind [translated_covariance_abs_sub_le]
  have hdiag : ∀ᵐ y ∂ν, |(∫ ω, Φ ω y ^ 2 ∂P) - (∫ ω, Ψ ω y ^ 2 ∂P)| ≤ C := by
    filter_upwards [hball] with y hy
    have h1 := hin y hy
    simpa [pow_two] using  translated_covariance_abs_sub_le hX hXc hr z₀ z hR h1.1 h1.1 h1.2 h1.2 
  -- Kahane constant trick with the common weight `translatedWeight w z`
  have hstep2 :  ∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z) γ ω ^ p ∂P  ≤
      ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω ^ p ∂P := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono
    intro ω
    exact ennreal_rpow_le_of_two_sided p (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))) ENNReal.ofReal_ne_top ((show ∀ ω, fieldChaosMass P Ψ ν _ γ ω ≤
      ENNReal.ofReal _ * fieldChaosMass P Ψ ν _ γ ω by
        intro ω
        refine fieldChaosMass_le_const_mul_of_weight γ _ _ ENNReal.ofReal_ne_top ?_
        filter_upwards [hball] with y hy
        exact translatedWeight_le_mul z₀ z hR (hin y hy).2) ω) ((show ∀ ω, fieldChaosMass P Ψ ν _ γ ω ≤
      ENNReal.ofReal _ * fieldChaosMass P Ψ ν _ γ ω by
        intro ω
        refine fieldChaosMass_le_const_mul_of_weight γ _ _ ENNReal.ofReal_ne_top ?_
        filter_upwards [hball] with y hy
        exact translatedWeight_le_mul z z₀ hR (hin y hy).1) ω)
  calc _ ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * |p ^ 2 - p|)) *
        (ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
          ∫⁻ ω, fieldChaosMass P Ψ ν (translatedWeight w z₀) γ ω ^ p ∂P) := (kahane_field_constant_trick hΦ hΨ hh hhb γ hC p hcov hdiag).trans (by gcongr)
    _ = _ := by rw [mul_assoc]

omit hR

/-- The reference integrand for the error between a rational lower-box indicator and its ramp,
weighted by a nonnegative bounded continuous function. -/
def gmcWeightedLowerBoxRampGapIntegrand
    (i : ℚ × ℚ) (n : ℕ) (w : BoundedContinuousFunction ℂ ℝ)
    (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (|(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z - gmcLowerBoxApprox i n z| * w z)

include hX hM hXc in
/-- For each fixed nonnegative bounded continuous weight, the weighted cutoff box mass converges
in measure to the weighted mass of any `IsGMCOf` limit. -/
theorem regularizedGMC_withDensity_box_mass_tendstoInMeasure {w : BoundedContinuousFunction ℂ ℝ} (hw : ∀ z, 0 ≤ w z) (i : ℚ × ℚ) :
    TendstoInMeasure P
      (fun r ω => ((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (w z)) (gmcLowerBox i)).toReal) atTop
      (fun ω => ((M ω).withDensity
        (fun z => ENNReal.ofReal (w z)) (gmcLowerBox i)).toReal) := by
  let _ := hX.1
  let B := gmcLowerBox i
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  let νr : ℝ → Ω → Measure ℂ := fun r ω => ((fun r ω => regularizedGMC P Xc γ r ω) r ω).withDensity W
  let ν : Ω → Measure ℂ := fun ω => (M ω).withDensity W
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWlt (μ : Measure ℂ) : ∀ᵐ z ∂μ, W z < ∞ := by
    filter_upwards [] with z
    exact ENNReal.ofReal_lt_top
  have hWint (μ : Measure ℂ) (hμ : IsFiniteMeasure μ) :
      ∫⁻ z, W z ∂μ ≠ ∞ := by
    apply ne_of_lt
    exact (lintegral_mono (by
        intro z
        apply ENNReal.ofReal_le_ofReal
        exact ((abs_of_nonneg (hw z)).symm.trans (by rfl)).trans_le (w.norm_coe_le_norm z))).trans_lt (by
            rw [lintegral_const]
            apply ENNReal.mul_lt_top <;> simp_all)
  have hWfinite (μ : Measure ℂ) (hμ : IsFiniteMeasure μ)  :=
    isFiniteMeasure_withDensity (hWint μ hμ)
  have hIntEq (μ : Measure ℂ) (f : BoundedContinuousFunction ℂ ℝ) :
      ∫ z, f z ∂μ.withDensity W = ∫ z, (w * f) z ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hW (hWlt μ) f]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [W, ENNReal.toReal_ofReal (hw z)]
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  have hConvTest (f : BoundedContinuousFunction ℂ ℝ) :
      TendstoInMeasure P
        (fun r ω => ∫ z, f z ∂νr r ω) atTop
        (fun ω => ∫ z, f z ∂ν ω) := by
    have hcut (r : ℝ) :
        (fun ω => νr r ω) =ᵐ[P]
          fun ω => (regularizedGMC P Yc γ r ω).withDensity W := by
      filter_upwards [regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc hYc] with ω hω
      grind
    have hseqEq (r : ℝ) :
        (fun ω => ∫ z, f z ∂νr r ω) =ᵐ[P]
          fun ω => ∫ z, (w * f) z ∂regularizedGMC P Yc γ r ω := by
      filter_upwards [hcut r] with ω hω
      grind
    have hlimEq : (fun ω => ∫ z, f z ∂ν ω) =ᵐ[P]
        fun ω => ∫ z, (w * f) z ∂M ω := ae_of_all P fun ω => hIntEq (M ω) f
    exact TendstoInMeasure.congr (fun r => (hseqEq r).symm)
      hlimEq.symm (hYlim (w * f))
  have hεevent (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun r => P {ω | ε ≤ |(νr r ω B).toReal - (ν ω B).toReal|})
        atTop (𝓝 0) := by
    let ε₃  := ε / 3
    have hε₃ : 0 < ε₃ := by positivity
    let den  := ENNReal.ofReal ε₃
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let η  := min δ (1 : ℝ≥0∞)
    let large  := η / 2
    let small  := large / 2
    have hlargepos : 0 < large := ENNReal.div_pos (by positivity) (by norm_num)
    have hsmallpos : 0 < small := ENNReal.div_pos hlargepos.ne' (by norm_num)
    have hhalf (a : ℝ≥0∞) : a / 2 + a / 2 = a := by
      simp
    have hsmallAdd : small + small = large := by
      grind
    have hlargeAdd : large + large = η := hhalf η
    have hRefEventual  :=
      ENNReal.tendsto_nhds_zero.mp
        (by
        have hfinite : ∫⁻ z , ENNReal.ofReal ‖w‖ ∂gmcReferenceMeasure ≠ ∞ := by
          rw [lintegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top gmcReferenceMeasure_univ_ne_top
        have hlim : ∀ᵐ z ∂gmcReferenceMeasure,
            Tendsto (fun n => gmcWeightedLowerBoxRampGapIntegrand i n w z) atTop (𝓝 0) := by
          apply ae_of_all
          intro z
          have hfn := gmcLowerBoxApprox_tendsto i z
          let b  := (gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z
          have hdiff : Tendsto (fun n => b - gmcLowerBoxApprox i n z) atTop (𝓝 0) := by
            have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
            have h := hb.sub hfn
            grind
          have hgap : Tendsto (fun n => |b - gmcLowerBoxApprox i n z|) atTop (𝓝 0) := by
            simpa using hdiff.abs
          have h := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hgap.mul_const (w z))
          convert h using 1
          · rfl
          simp
        simpa using tendsto_lintegral_of_dominated_convergence
          (fun _  => ENNReal.ofReal ‖w‖) (by
            intro n
            apply ENNReal.measurable_ofReal.comp
            have hs  := gmcLowerBox_measurableSet i
            fun_prop) (by
            intro n
            filter_upwards [] with z
            have h := gmcLowerBoxApprox_bounds i n z
            have hpos : 0 ≤ gmcLowerBoxApprox i n z := by
              exact h.1
            have hle : gmcLowerBoxApprox i n z ≤ 1 := by
              exact h.2
            have hgap : |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z -
                gmcLowerBoxApprox i n z| ≤ 1 := by
              rw [abs_le]
              by_cases hz : z ∈ gmcLowerBox i
              · simp [hz]
                grind
              · simp [hz]
                grind
            have hwle  := ((abs_of_nonneg (hw z)).symm.trans (by rfl)).trans_le (w.norm_coe_le_norm z)
            rw [gmcWeightedLowerBoxRampGapIntegrand, ENNReal.ofReal_mul (abs_nonneg _)]
            exact (mul_le_mul (ENNReal.ofReal_le_ofReal hgap) (ENNReal.ofReal_le_ofReal hwle)
                    (by positivity) (by positivity)).trans_eq (by simp)) hfinite hlim)
        (small * den) (by positivity)
    have hBaseEventual  :=
      ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp (by
        choose g hgmeas hgae using (fun n => equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf hX γ (w * gmcLowerBoxApprox i n) hM)
        have hFmeas (n : ℕ) : AEMeasurable
            (fun ω => ∫ z, gmcLowerBoxApprox i n z ∂ν ω) P := by
          have hq'  := (hgmeas n).mono ((measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le) le_rfl
          exact hq'.aemeasurable.congr (show (fun ω => ∫ z, gmcLowerBoxApprox i n z ∂ν ω) =ᵐ[P] g n by grind).symm
        exact tendstoInMeasure_of_tendsto_ae
          (fun n => (hFmeas n).aestronglyMeasurable) (by
            apply ae_of_all
            intro ω
            simpa [Measure.real] using @gmcLowerBoxApprox_integral_tendsto i (ν ω) (hWfinite (M ω) (hM.1 ω))))) ε₃ hε₃) small hsmallpos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hRefEventual.and hBaseEventual)
    let n := N
    have htri r :
        {ω | ε ≤ ‖(νr r ω B).toReal - (ν ω B).toReal‖} ⊆
        {ω | ε₃ ≤ ‖(νr r ω B).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂νr r ω‖} ∪
        ({ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂νr r ω) -
          (∫ z, gmcLowerBoxApprox i n z ∂ν ω)‖} ∪
         {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂ν ω) - (ν ω B).toReal‖}) := by
      intro ω hω
      by_contra hnot
      have h₃ : ¬ ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂ν ω) - (ν ω B).toReal‖ := fun h => hnot (Or.inr (Or.inr h))
      have hfinal : ‖(νr r ω B).toReal - (ν ω B).toReal‖ < ε := by
        rw [← show ε₃ + (ε₃ + ε₃) = ε by ring]
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using (abs_sub_le ((νr r ω B).toReal)
                                                     (∫ z, gmcLowerBoxApprox i n z ∂νr r ω) ((ν ω B).toReal)).trans (add_le_add_right (abs_sub_le
                                                                                   (∫ z, gmcLowerBoxApprox i n z ∂νr r ω)
                                                                                   (∫ z, gmcLowerBoxApprox i n z ∂ν ω) ((ν ω B).toReal)) _)) (add_lt_add (lt_of_not_ge (fun h => hnot (Or.inl h) : ¬ ε₃ ≤ ‖(νr r ω B).toReal -
                                                                                                        ∫ z, gmcLowerBoxApprox i n z ∂νr r ω‖)) (add_lt_add (lt_of_not_ge (fun h => hnot (Or.inr (Or.inl h)) : ¬ ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂νr r ω) -
                                                                                                                            (∫ z, gmcLowerBoxApprox i n z ∂ν ω)‖)) (lt_of_not_ge h₃)))
      grind
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp (hConvTest (gmcLowerBoxApprox i n))) ε₃ hε₃) large hlargepos)] with r hr
    exact (((measure_mono (htri r)).trans (((measure_union_le _ _).trans
(add_le_add_right (measure_union_le _ _) _)).trans (add_le_add ((show ∀ r : ℝ,
        P {ω | ε₃ ≤ ‖(νr r ω B).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂νr r ω‖} ≤ small by
          intro r
          simpa [den, Real.norm_eq_abs] using (show P {ω | ε₃ ≤ |((regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (w z)) (gmcLowerBox i)).toReal - ∫ z, gmcLowerBoxApprox i n z ∂(regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (w z))|} ≤ (∫⁻ z, gmcWeightedLowerBoxRampGapIntegrand i n w z ∂gmcReferenceMeasure) / ENNReal.ofReal ε₃ by
              let B := gmcLowerBox i
              let f  := gmcLowerBoxApprox i n
              let ib  := B.indicator fun _ => (1 : ℝ)
              let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
              let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal |ib z - f z|
              let μ  :=  regularizedGMC P Xc γ r 
              let ν : Ω → Measure ℂ := fun ω => (μ ω).withDensity W
              let gap : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, φ z ∂ν ω
              have hB : MeasurableSet B := by exact gmcLowerBox_measurableSet i
              have hφ : Measurable φ := by
                fun_prop
              have hμ  := regularizedGMC_measurable γ r hX hXc
              have hν : Measurable ν := by
                apply Measure.measurable_of_measurable_coe
                intro A hA
                rw [show (fun ω => ν ω A) =
                    fun ω => ∫⁻ z, A.indicator W z ∂μ ω by
                    simp_all [ν]]
                fun_prop
              have hWtotal : ∫⁻ z, W z ∂gmcReferenceMeasure ≠ ∞ := by
                apply ne_of_lt
                exact (lintegral_mono (by
                    intro z
                    apply ENNReal.ofReal_le_ofReal
                    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (w.norm_coe_le_norm z)))).trans_lt (by
                        rw [lintegral_const]
                        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                          (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top))
              have htotal : ∫⁻ ω, ν ω Set.univ ∂P = ∫⁻ z, W z ∂gmcReferenceMeasure := by
                calc
                  ∫⁻ ω, ν ω Set.univ ∂P = ∫⁻ ω, ∫⁻ z, W z ∂μ ω ∂P := by
                    simp [ν]
                  _ = ∫⁻ z, W z ∂gmcReferenceMeasure := by
                    simpa using regularizedGMC_lintegral_test_eq_reference γ r hX hXc (ENNReal.measurable_ofReal.comp w.continuous.measurable)
              have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (ν ω) := by
                filter_upwards [ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hν) (by grind)] with ω hω
                exact ⟨hω⟩
              have hφBound : ∀ z, φ z ≤ 1 := by
                intro z
                have h := gmcLowerBoxApprox_bounds i n z
                have hpos : 0 ≤ f z := by exact h.1
                have hle : f z ≤ 1 := by exact h.2
                rw [ENNReal.ofReal_le_one, abs_le]
                by_cases hz : z ∈ B
                · simp [ib, hz]
                  grind
                · simp [ib, hz]
                  grind
              have hgapExp : ∫⁻ ω, gap ω ∂P =
                  ∫⁻ z, gmcWeightedLowerBoxRampGapIntegrand i n w z ∂gmcReferenceMeasure := by
                let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
                let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
                  |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z - gmcLowerBoxApprox i n z|
                have hW  := ENNReal.measurable_ofReal.comp w.continuous.measurable
                have hφ : Measurable φ := by
                  apply ENNReal.measurable_ofReal.comp
                  have hs  := gmcLowerBox_measurableSet i
                  fun_prop
                let ψ : ℂ → ℝ≥0∞ := fun z => W z * φ z
                exact (Eq.trans (by
              apply lintegral_congr
              intro ω
              apply lintegral_withDensity_eq_lintegral_mul <;> assumption) (regularizedGMC_lintegral_test_eq_reference γ r hX hXc (hW.mul hφ))).trans (by
                        apply lintegral_congr
                        intro z
                        dsimp [ψ, W, φ, gmcWeightedLowerBoxRampGapIntegrand]
                        grind [ENNReal.ofReal_mul])
              exact (measure_mono_ae (by
                  filter_upwards [hfinite] with ω hfin hω
                  let κ  := ν ω
                  have hIbInt : ∫ z, ib z ∂κ = (κ B).toReal := integral_indicator_one hB
                  have hdist : dist  (κ B).toReal  (∫ z, f z ∂κ) ≤ (gap ω).toReal := by
                    rw [← hIbInt, ← show ∫⁻ z, edist (ib z) (f z) ∂κ = gap ω by
                        apply lintegral_congr
                        intro z
                        simp [φ, edist_dist, Real.dist_eq]]
                    exact dist_integral_le_lintegral_edist
                      (by fun_prop)
                      ((@MemLp.of_bound ℂ ℝ _ 1 κ _ hfin f
                    (by fun_prop) 1 (by
                      filter_upwards [] with z
                      have h := gmcLowerBoxApprox_bounds i n z
                      rw [Real.norm_eq_abs, abs_le]
                      constructor
                      · have h0 : 0 ≤ f z := by exact h.1
                        linarith
                      bound)).integrable (by simp))
                  exact (ENNReal.ofReal_le_iff_le_toReal (by
                      apply ne_of_lt
                      calc
                        gap ω ≤ ∫⁻ z, (1 : ℝ≥0∞) ∂κ := by
                          apply lintegral_mono
                          assumption
                        _ = κ Set.univ := by simp
                        _ < ∞ := lt_top_iff_ne_top.mpr (by simp))).2 (hω.trans (by assumption)))).trans ((show P {ω | ENNReal.ofReal ε₃ ≤ gap ω} ≤
                  (∫⁻ ω, gap ω ∂P) / ENNReal.ofReal ε₃ by
                  apply meas_ge_le_lintegral_div (by fun_prop)
                  · positivity
                  simp).trans_eq (by grind))).trans ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).2 (hN N le_rfl).1)) r) (add_le_add hr (hN N le_rfl).2)))).trans_eq (by
calc
small + (large + small) = (small + small) + large := by ac_rfl
_ = large + large := by rw [hsmallAdd]
_ = η := hlargeAdd)).trans (min_le_left δ 1)
  rw [tendstoInMeasure_iff_norm]
  assumption

/-- Outside the unit disk the regular part of the circle potential gains `log c` under a
dilation by `c ≥ 1`. -/
theorem circleLogPotential_pin_scale_of_outside (hc : 1 ≤ c) (hout : 1 + Real.exp (-r) ≤ ‖x‖) :
    circleLogPotential ‖c * x‖₊ ⟨Real.exp (-(r - Real.log c)), Real.exp_pos _⟩
        ⟨1, by norm_num⟩ =
      Real.log c + circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  rw [← integral_log_normPlus_circleMeasure_eq_closed, ← integral_log_normPlus_circleMeasure_eq_closed,
    circleMeasure_scale  r (by linarith),
    integral_map (by fun_prop)
      continuous_log_normPlus.measurable.aestronglyMeasurable]
  have hae : (fun z => Real.log (normPlus (c * z))) =ᵐ[circleMeasure x r]
      fun z => Real.log c + Real.log (normPlus z) := by
    filter_upwards [ae_mem_sphere_circleMeasure ..] with z hz
    rw [mem_sphere_iff_norm] at hz
    have hz1 : 1 ≤ ‖z‖ := by
      grind [norm_sub_norm_le, norm_sub_rev]
    have hnz : normPlus z = _ := max_eq_right hz1
    have hncz : normPlus (c * z) = c * ‖z‖ := by
      rw [normPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact max_eq_right (by nlinarith)
    grind [Real.log_mul]
  have hint  :=
    integrable_circleMeasure_of_circleIntegrable x r continuous_log_normPlus.measurable
      continuous_log_normPlus.continuousOn.circleIntegrable'
  have := circleMeasure_isProbability x r
  simp [integral_congr_ae hae, integral_add (integrable_const _) hint]

include hX hXc in
/-- Circle averages at dilated points form a centered Gaussian field. -/
theorem circleAverage_scale_isCenteredGaussianField (c : ℂ) :
    IsCenteredGaussianField P  fun ω y => Xc ω (c * y) r  :=
  ⟨(hXc.1 r).comp (measurable_fst.prodMk (measurable_snd.const_mul c)),
    fun _ y => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
      fun i => (c * y i, r)⟩

include hc in
/-- Integrals over a planar dilation: `∫ f = c² ∫ f (c ·)`. -/
theorem lintegral_eq_sq_mul_lintegral_comp_dilation {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y = ENNReal.ofReal (c ^ 2) * ∫⁻ x, f (c * x) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hc.ne'
  rw [Complex.finrank_real_complex] at hmap
  rw [show ∫⁻ x, f (c * x) = ENNReal.ofReal _ * ∫⁻ y, f y by
      rw [show (fun x  => f _) = fun x => f (c • x) by rfl, ← lintegral_map hf (measurable_const_smul c), hmap, lintegral_smul_measure,
        smul_eq_mul], ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

include hA hX hXc hw hr

/-- Exact scaling of exterior cutoff moments: dilating a set outside the disk of radius two by
`c ≥ 1` multiplies every moment by `c ^ (-2p) e^{γ² log c (p² - p) / 2}` and shifts the cutoff
by `log c`. -/
theorem cutoff_exterior_scale_moment_eq (hc : 1 ≤ c) (hA2 : ∀ x ∈ A, 2 ≤ ‖x‖) (hwb : ∃ b , ∀ x, w x ≤ b) :
    ∫⁻ ω, (∫⁻ y in {y  | (c : ℂ)⁻¹ * y ∈ A},  w ((c : ℂ)⁻¹ * y) 
        ∂regularizedGMC P Xc γ r ω) ^ p ∂P =
      ENNReal.ofReal (c ^ (-2 * p) * Real.exp (γ ^ 2 * Real.log c / 2 * (p ^ 2 - p))) *
        ∫⁻ ω, (∫⁻ x in A,  w x  ∂regularizedGMC P Xc γ (r + Real.log c) ω) ^ p ∂P := by
  have hc0 : 0 < c := by linarith
  have hlogc  := Real.log_nonneg hc
  have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  set ν : Measure ℂ := gmcReferenceMeasure.restrict A with hν
  set G : Measure ℝ := gaussianReal 0 1 with hG
  set Φ : Ω → ℂ → ℝ := fun ω x => Xc ω ((c : ℂ) * x) r with hΦ
  set Ψ : Ω → ℂ → ℝ := fun ω x => Xc ω x (r + Real.log c) with hΨ
  set Ψ' : Ω × ℝ → ℂ → ℝ := fun ω x => Ψ ω.1 x + Real.sqrt (Real.log c) * ω.2 with hΨ'
  have hΦg : IsCenteredGaussianField P Φ :=
    circleAverage_scale_isCenteredGaussianField (r := r) hX hXc c
  have hΨg : IsCenteredGaussianField P Ψ :=
    circleAverage_isCenteredGaussianField hX hXc _
  have hΨ'g : IsCenteredGaussianField (P.prod G) Ψ' :=
    independent_common_scalar_add_isCenteredGaussianField hΨg _
  -- the two covariances agree on `A`
  have hcovpt : ∀ x ∈ A, ∀ y ∈ A,
      ∫ ω, Φ ω x * Φ ω y ∂P = ∫ ω, Ψ' ω x * Ψ' ω y ∂(P.prod G) := by
    intro x hx y hy
    have hexp : Real.exp (-(r + _)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h : ∫ ω, Xc ω (c * x) ((r + Real.log c) - Real.log c) * Xc ω (c * y) ((r + Real.log c) - Real.log c) ∂P = ∫ ω, Xc ω x (r + Real.log c) * Xc ω y (r + Real.log c) ∂P + Real.log c := by
        change gaussianCovariance .. = gaussianCovariance .. + _
        rw [isCircleAverage_covariance hX _ hXc .., isCircleAverage_covariance hX x hXc .., ← circleAverage_covariance_integral _ _ hX _ hXc _, ← circleAverage_covariance_integral x y hX _ hXc _, circleAverage_covariance _ _ hX _ hXc _, circleAverage_covariance x y hX _ hXc _, circleLogPotential_scale (x := x) (r := r + Real.log c) y _ (by linarith),
          circleLogPotential_pin_scale_of_outside hc (by grind), circleLogPotential_pin_scale_of_outside hc (by grind)]
        ring
    rw [show r + Real.log c - Real.log c = r by ring] at h
    have h2 := gaussianCovariance_field_independent_common_scalar_add hΨg (Real.sqrt (Real.log c)) x y
    rw [Real.sq_sqrt hlogc] at h2
    change _ = gaussianCovariance ..
    rw [h2]
    assumption
  have hAA : ∀ᵐ q ∂ν.prod ν, q.1 ∈ A ∧ q.2 ∈ A := by
    rw [hν, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hA.prod hA)] with q hq
    assumption
  have hAν : ∀ᵐ x ∂ν, _ := ae_restrict_mem hA
  -- Kahane in both directions
  have hfac := fieldChaosMoment_independent_common_scalar_factor (p := p) γ ν hΨg w (Real.sqrt (Real.log c)) hw hwb
  rw [Real.sq_sqrt hlogc] at hfac
  -- the cutoff masses as chaos masses
  have hc2 : ENNReal.ofReal (c ^ (-2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  simp only [(show ∀ (ω : Ω), (∫⁻ y in {y  | (c : ℂ)⁻¹ * y ∈ A}, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) = ENNReal.ofReal (c ^ (-2 : ℝ)) * fieldChaosMass P (fun ω x => Xc ω ((c : ℂ) * x) r) (gmcReferenceMeasure.restrict A) w γ ω by
      intro ω
      let _ := hX.1
      have hc0 : 0 < c := by linarith
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      set E : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) * normPlus x ^ (-4 : ℝ))
        with hE
      have hV : Measurable (fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P) := (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
      have hX1 : Measurable (fun x : ℂ => Xc ω x r) :=
        (hXc.1 r).comp (measurable_const.prodMk measurable_id)
      have hEm : Measurable E := by
        rw [hE]
        exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
          (by fun_prop)).mul (measurable_normPlus.pow_const _))
      set S : Set ℂ := {y  | (c : ℂ)⁻¹ * y ∈ A} with hS
      have hSm : MeasurableSet S := (measurable_const_mul _) hA
      have hwS : Measurable (fun y : ℂ => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)) :=
        (hw.comp (measurable_const_mul _)).coe_nnreal_ennreal
      have hlhs : (∫⁻ y in S, (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) =
          ∫⁻ y, S.indicator (fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y) y := by
        rw [regularizedGMC, restrict_withDensity hSm, lintegral_withDensity_eq_lintegral_mul _ hEm hwS,
          ← lintegral_indicator hSm]
        have hfun : (E * fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)) =
            fun y => (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞) * E y := by
          funext y
          exact mul_comm _ (w ((c : ℂ)⁻¹ * y) : ℝ≥0∞)
        grind
      have hdens : Measurable fun x : ℂ => ENNReal.ofReal (_ ^ (-4 : ℝ)) :=
        ENNReal.measurable_ofReal.comp (measurable_normPlus.pow_const _)
      set W : ℂ → ℝ≥0∞ := fun x => (w x) * ENNReal.ofReal (Real.exp (γ * Xc ω ((c : ℂ) * x) r -
        γ ^ 2 / 2 * ∫ ω', Xc ω' ((c : ℂ) * x) r ^ 2 ∂P)) with hW
      have hVc : Measurable (fun x : ℂ => ∫ ω', Xc ω' ((c : ℂ) * x) r ^ 2 ∂P) :=
        hV.comp (measurable_const_mul _)
      have hWm : Measurable W := by
        fun_prop
      have hpt x : S.indicator (fun y => (w ((c : ℂ)⁻¹ * y)) * E y) (c * x) =
          ENNReal.ofReal (c ^ (-4 : ℝ)) *
            A.indicator (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) * W x) x := by
        have hcx : (c : ℂ)⁻¹ * ((c : ℂ) * x) = x := by field_simp
        by_cases hx : x ∈ A
        · have hxS : c * x ∈ S := by
            grind
          have hx1  := (fun x hx => le_trans one_le_two (hA2 x hx)) x hx
          have hn : normPlus (c * x) = c * normPlus x := by
            rw [normPlus, normPlus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
              max_eq_right hx1, max_eq_right (by nlinarith)]
          have hnx : 0 ≤ normPlus x := le_trans zero_le_one (le_max_left ..)
          rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hx, hcx, hE]
          simp only []
          rw [hn, Real.mul_rpow hc0.le hnx, hW, show Real.exp _ *
                (c ^ (-4 : ℝ) * normPlus x ^ (-4 : ℝ)) =
              c ^ (-4 : ℝ) * (normPlus x ^ (-4 : ℝ) * Real.exp _) by ring,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          ring
        simp_all
      have hprod : Measurable (fun y => _ * E y) := hwS.mul hEm
      have hprodA : Measurable (fun x => _ * W x) :=
        hdens.mul hWm
      rw [hlhs, lintegral_eq_sq_mul_lintegral_comp_dilation hc0 (hprod.indicator hSm),
        lintegral_congr hpt, lintegral_const_mul _ (hprodA.indicator hA), show fieldChaosMass P _ _
          w γ ω = ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) * W x) x by
          rw [fieldChaosMass, gmcReferenceMeasure, restrict_withDensity hA,
            lintegral_withDensity_eq_lintegral_mul _ hdens hWm, lintegral_indicator hA]
          rfl, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show c ^ 2 = c ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hc0]
      norm_num), (regularizedGMC_weighted_eq_fieldChaosMass hX γ hXc (r + Real.log c) hA hw)]
  rw [lintegral_congr fun ω => ennreal_mul_rpow_of_ne_zero_ne_top hc2 ENNReal.ofReal_ne_top p,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc2 ENNReal.ofReal_ne_top), show ∫⁻ ω, fieldChaosMass P Φ ν w γ ω ^ p ∂P =
      ∫⁻ ω, fieldChaosMass _ Ψ' ν w γ ω ^ p ∂(P.prod G) by
      exact le_antisymm (by simpa using kahane_field_constant_trick hΦg hΨ'g hw hwb γ le_rfl p (hAA.mono fun q hq => by simp [hcovpt _ hq.1 _ hq.2]) (hAν.mono fun x hx => by simp [pow_two, hcovpt x hx x hx]))
        (by simpa using kahane_field_constant_trick hΨ'g hΦg hw hwb γ le_rfl p (hAA.mono fun q hq => by simp [hcovpt _ hq.1 _ hq.2]) (hAν.mono fun x hx => by simp [pow_two, hcovpt x hx x hx])),
    hfac, ← mul_assoc, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul hc0.le, ← ENNReal.ofReal_mul (by positivity)]

end DOZZ.Proofs
