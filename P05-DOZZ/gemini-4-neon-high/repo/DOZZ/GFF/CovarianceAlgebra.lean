/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.Potential
public import DOZZ.GFF.ComplexBridge
public import GaussianFields

/-! # Deterministic test-function transport and covariance identities -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Distributions ENNReal ProbabilityTheory Topology

namespace DOZZ

/-- A DOZZ test function viewed as a compactly supported function on `Vec 2`. -/
noncomputable def testFnVec (f : TestFn) : GaussianFields.Vec 2 → ℝ :=
  fun x => f (complexLinearEquivVecTwo.symm x)

theorem continuous_testFnVec (f : TestFn) : Continuous (testFnVec f) :=
  f.continuous.comp complexLinearEquivVecTwo.symm.continuous

theorem hasCompactSupport_testFnVec (f : TestFn) : HasCompactSupport (testFnVec f) :=
  f.hasCompactSupport.comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph

theorem integrable_testFnVec (f : TestFn) :
    Integrable (testFnVec f) (volume : Measure (GaussianFields.Vec 2)) :=
  (continuous_testFnVec f).integrable_of_hasCompactSupport (hasCompactSupport_testFnVec f)

/-- The total mass of the Lebesgue density defined by a DOZZ test function. -/
noncomputable def testMass (f : TestFn) : ℝ := ∫ z : ℂ, f z

/-- The coordinate transport preserves the integral of every DOZZ test function. -/
theorem integral_testFnVec (f : TestFn) :
    ∫ x : GaussianFields.Vec 2, testFnVec f x = testMass f := by
  rw [← volume_preserving_complexToVecTwo.integral_comp' (f := complexToVecTwo) (g := testFnVec f), testMass]
  congr 1; funext z; simp [testFnVec, complexLinearEquivVecTwo, complexToVecTwo]

/-- Translate the fixed probability bump to a chosen point. -/
noncomputable def abkUnitMassBumpAt (a : GaussianFields.Vec 2) : GaussianFields.Vec 2 → ℝ := fun x =>
  (∫ y : GaussianFields.Vec 2, GaussianFields.abkStandardCutoff 2 y)⁻¹ *
    GaussianFields.abkStandardCutoff 2 (x - a)

theorem continuous_abkUnitMassBumpAt (a : GaussianFields.Vec 2) : Continuous (abkUnitMassBumpAt a) :=
  continuous_const.mul ((GaussianFields.abkStandardCutoff 2).continuous.comp (continuous_id.sub continuous_const))

theorem hasCompactSupport_abkUnitMassBumpAt (a : GaussianFields.Vec 2) : HasCompactSupport (abkUnitMassBumpAt a) :=
  ((GaussianFields.abkStandardCutoff 2).hasCompactSupport.comp_homeomorph (Homeomorph.subRight a)).mul_left

theorem integrable_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    Integrable (abkUnitMassBumpAt a) (volume : Measure (GaussianFields.Vec 2)) :=
  (continuous_abkUnitMassBumpAt a).integrable_of_hasCompactSupport (hasCompactSupport_abkUnitMassBumpAt a)

theorem memLp_two_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    MemLp (abkUnitMassBumpAt a) 2 (volume : Measure (GaussianFields.Vec 2)) :=
  (continuous_abkUnitMassBumpAt a).memLp_of_hasCompactSupport (hasCompactSupport_abkUnitMassBumpAt a)

theorem integral_abkUnitMassBumpAt (a : GaussianFields.Vec 2) :
    ∫ x : GaussianFields.Vec 2, abkUnitMassBumpAt a x = 1 := by
  let ζ := GaussianFields.abkStandardCutoff 2
  have hpos : 0 < ∫ x : GaussianFields.Vec 2, ζ x :=
    integral_pos_of_integrable_nonneg_nonzero ζ.continuous
      (ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport) ζ.nonneg
      (by rw [ζ.eq_one_of_norm_le_half 0 (by simp [GaussianFields.euclideanNorm, GaussianFields.euclideanNormSq,
        GaussianFields.euclideanDot])]; norm_num)
  change (∫ x : GaussianFields.Vec 2, (∫ y : GaussianFields.Vec 2, ζ y)⁻¹ * ζ (x - a)) = 1
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => ζ x) a, inv_mul_cancel₀ hpos.ne']

theorem abkUnitMassBumpAt_eq_zero_of_norm_le
    {R : ℝ} (x a : GaussianFields.Vec 2)
    (hx : GaussianFields.euclideanNorm x ≤ R)
    (ha : R + 1 < GaussianFields.euclideanNorm a) :
    abkUnitMassBumpAt a x = 0 := by
  by_contra hne
  have hshift : GaussianFields.euclideanNorm (x - a) ≤ 1 :=
    (GaussianFields.abkStandardCutoff 2).support_subset_unitBall fun h0 => hne (by simp [abkUnitMassBumpAt, h0])
  have hrev := (abs_le.mp (GaussianFields.abs_euclideanNorm_sub_euclideanNorm_le a x)).2
  rw [GaussianFields.euclideanNorm_sub_comm a x] at hrev
  linarith

/-- The logarithmic ABK pairing integrand is integrable for compact mean-zero tests. -/
theorem integrable_abkLogCovarianceKernel_integrand
    (ψ φ : GaussianFields.MeanZeroTestFunction 2) :
    Integrable
      (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
        ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2)
      ((volume : Measure (GaussianFields.Vec 2)).prod (volume : Measure (GaussianFields.Vec 2))) := by
  let μ : Measure (GaussianFields.Vec 2 × GaussianFields.Vec 2) := volume.prod volume
  let α : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  let slope : ℕ → GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun n p =>
    ψ p.1 * φ p.2 * GaussianFields.abkCenteredRieszSlopeKernel (α n) p.1 p.2
  have hα : Tendsto α atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun n => Set.mem_Ioi.mpr (inv_pos.mpr (by positivity))⟩
  have hconv : ∀ᵐ p ∂μ, Tendsto (fun n => slope n p) atTop
      (𝓝 (ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2)) :=
    (GaussianFields.ae_tendsto_abkCenteredRieszSlopeKernel_integrand (by norm_num : 0 < 2) ψ φ).mono fun _ hp => hp.comp hα
  have hαpos (n : ℕ) : 0 < α n := inv_pos.mpr (by positivity)
  have hαle (n : ℕ) : α n ≤ 1 / 2 := by
    simpa [α, one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)
  have hterms (n : ℕ) : Integrable (slope n) μ :=
    GaussianFields.integrable_abkCenteredRieszSlopeKernel_integrand_of_pos_le_half (by norm_num : 0 < 2) ψ φ (hαpos n) (hαle n)
  obtain ⟨bound, hbound_int, hbound⟩ :=
    GaussianFields.exists_integrable_bound_abkCenteredRieszSlopeKernel_integrand (by norm_num : 0 < 2) ψ φ
  have hlint : ∀ᶠ n in atTop, (∫⁻ p, ‖slope n p‖ₑ ∂μ) ≤ ∫⁻ p, ‖bound p‖ₑ ∂μ :=
    (hα.eventually hbound).mono fun _ hn => lintegral_mono_ae <| hn.mono fun _ hp => by
      simpa only [Real.enorm_eq_ofReal ((norm_nonneg _).trans hp), ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  have hfatou : (∫⁻ p, ‖ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2‖ₑ ∂μ) < ⊤ :=
    ((lintegral_congr_ae (hconv.mono fun _ hp => hp.enorm.liminf_eq.symm)).le.trans
      (lintegral_liminf_le' fun n => (hterms n).aemeasurable.enorm)).trans_lt <|
      ((liminf_le_limsup : liminf _ _ ≤ limsup _ _).trans (limsup_le_of_le (h := hlint))).trans_lt
        (hasFiniteIntegral_iff_enorm.1 hbound_int.hasFiniteIntegral)
  exact ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hterms n).aestronglyMeasurable) hconv,
    hasFiniteIntegral_iff_enorm.2 hfatou⟩

/-- The smooth coordinate bridge agrees pointwise with the measurable coordinate equivalence. -/
theorem testFnVec_complexToVecTwo (f : TestFn) (z : ℂ) :
    testFnVec f (complexToVecTwo z) = f z := by
  change f (complexLinearEquivVecTwo.symm (complexToVecTwo z)) = f z
  rw [← complexLinearEquivVecTwo_apply]; simp

/-- Product coordinate equivalence from `ℂ × ℂ` to `Vec 2 × Vec 2`. -/
noncomputable def complexPairToVecTwo :
    ℂ × ℂ ≃ᵐ GaussianFields.Vec 2 × GaussianFields.Vec 2 :=
  complexToVecTwo.prodCongr complexToVecTwo

/-- The product coordinate equivalence preserves product Lebesgue measure. -/
theorem volume_preserving_complexPairToVecTwo :
    MeasurePreserving complexPairToVecTwo
      ((volume : Measure ℂ).prod (volume : Measure ℂ))
      ((volume : Measure (GaussianFields.Vec 2)).prod (volume : Measure (GaussianFields.Vec 2))) :=
  volume_preserving_complexToVecTwo.prod volume_preserving_complexToVecTwo

/-- The pinned kernel expressed in `Vec 2` coordinates. -/
noncomputable def gffKernelVec (x y : GaussianFields.Vec 2) : ℝ :=
  gffKernel (complexToVecTwo.symm x) (complexToVecTwo.symm y)

/-- The logarithmic pinning potential in `Vec 2` coordinates. -/
noncomputable def logNormPlusVec (x : GaussianFields.Vec 2) : ℝ :=
  Real.log (max 1 (GaussianFields.euclideanNorm x))

/-- The finite planar logarithmic pairing of two DOZZ test densities. -/
noncomputable def testFnLogPairing (f g : TestFn) : ℝ :=
  ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
    testFnVec f p.1 * testFnVec g p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2
    ∂((volume : Measure (GaussianFields.Vec 2)).prod (volume : Measure (GaussianFields.Vec 2)))

/-- The first logarithmic pinning moment of a test density. -/
noncomputable def testFnPotential (f : TestFn) : ℝ :=
  ∫ x : GaussianFields.Vec 2, testFnVec f x * logNormPlusVec x

private lemma gffKernelVec_eq_aux (x y : GaussianFields.Vec 2) :
    gffKernelVec x y = GaussianFields.abkLogCovarianceKernel x y + logNormPlusVec x + logNormPlusVec y := by
  have hxy : GaussianFields.euclideanNorm (x - y) = ‖complexToVecTwo.symm x - complexToVecTwo.symm y‖ := by
    rw [← euclideanNorm_complexToVecTwo, complexToVecTwo_sub]; simp
  have hx : GaussianFields.euclideanNorm x = ‖complexToVecTwo.symm x‖ := by
    rw [← euclideanNorm_complexToVecTwo]; simp
  have hy : GaussianFields.euclideanNorm y = ‖complexToVecTwo.symm y‖ := by
    rw [← euclideanNorm_complexToVecTwo]; simp
  simp [gffKernelVec, gffKernel, GaussianFields.abkLogCovarianceKernel, logNormPlusVec, normPlus, hxy, hx, hy]

private lemma integrable_testFnVec_parts (f g : TestFn) :
    Integrable (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
      testFnVec f p.1 * testFnVec g p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) (volume.prod volume) ∧
    Integrable (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
      (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2) (volume.prod volume) ∧
    Integrable (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
      testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2)) (volume.prod volume) := by
  have hball (h : TestFn) : ∃ R : ℝ, 0 ≤ R ∧
      Function.support (testFnVec h) ⊆ {x | GaussianFields.euclideanNorm x ≤ R} := by
    obtain ⟨r, hr, hv⟩ := (hasCompactSupport_testFnVec h).exists_pos_le_norm
    exact ⟨2 * r, by positivity, fun x hx =>
      (show GaussianFields.euclideanNorm x ≤ (2 : ℝ) * ‖x‖ by simpa using GaussianFields.euclideanNorm_le_card_mul_norm x).trans
        (mul_le_mul_of_nonneg_left (not_lt.mp fun hlt => hx (hv x hlt.le)) (by norm_num))⟩
  obtain ⟨Rf, hRf, hfball⟩ := hball f; obtain ⟨Rg, _, hgball⟩ := hball g
  set R := max Rf Rg
  let a : GaussianFields.Vec 2 := GaussianFields.abkRadialPoint 2 (R + 2)
  have ha : R + 1 < GaussianFields.euclideanNorm a := by
    rw [GaussianFields.euclideanNorm_abkRadialPoint (by norm_num : 0 < 2),
      abs_of_nonneg (by linarith [le_max_left Rf Rg])]; linarith
  let mkC (h : TestFn) : GaussianFields.MeanZeroTestFunction 2 :=
    { toFun := fun x => testFnVec h x - testMass h * abkUnitMassBumpAt a x
      continuous := (continuous_testFnVec h).sub ((continuous_abkUnitMassBumpAt a).const_mul _)
      hasCompactSupport := (hasCompactSupport_testFnVec h).sub ((hasCompactSupport_abkUnitMassBumpAt a).mul_left)
      integrable := (integrable_testFnVec h).sub ((integrable_abkUnitMassBumpAt a).const_mul _)
      memLp_two := ((continuous_testFnVec h).memLp_of_hasCompactSupport (hasCompactSupport_testFnVec h)).sub
        ((memLp_two_abkUnitMassBumpAt a).const_mul _)
      integral_eq_zero := by
        rw [integral_sub (integrable_testFnVec h) ((integrable_abkUnitMassBumpAt a).const_mul _),
          integral_testFnVec, integral_const_mul, integral_abkUnitMassBumpAt]; ring }
  have hlog : Integrable (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
      testFnVec f p.1 * testFnVec g p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) (volume.prod volume) := by
    have hS : MeasurableSet ({x | testFnVec f x ≠ 0} ×ˢ {x | testFnVec g x ≠ 0}) :=
      ((MeasurableSet.singleton 0).compl.preimage (continuous_testFnVec f).measurable).prod
        ((MeasurableSet.singleton 0).compl.preimage (continuous_testFnVec g).measurable)
    rw [show (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
        testFnVec f p.1 * testFnVec g p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) =
      ({x | testFnVec f x ≠ 0} ×ˢ {x | testFnVec g x ≠ 0}).indicator
        (fun p => mkC f p.1 * mkC g p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) from funext fun p => by
      by_cases hf : testFnVec f p.1 ≠ 0
      · by_cases hg : testFnVec g p.2 ≠ 0
        · have h1 := abkUnitMassBumpAt_eq_zero_of_norm_le p.1 a ((hfball hf).trans (le_max_left _ _)) ha
          have h2 := abkUnitMassBumpAt_eq_zero_of_norm_le p.2 a ((hgball hg).trans (le_max_right _ _)) ha
          simp [mkC, hf, hg, h1, h2]
        · simp [hf, not_not.mp hg]
      · simp [not_not.mp hf]]
    exact (integrable_abkLogCovarianceKernel_integrand (mkC f) (mkC g)).indicator hS
  have hcontLog : Continuous logNormPlusVec :=
    (continuous_const.max GaussianFields.continuous_euclideanNorm).log fun _ =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hmul (h : TestFn) : Integrable (fun x : GaussianFields.Vec 2 => testFnVec h x * logNormPlusVec x) volume :=
    ((continuous_testFnVec h).mul hcontLog).integrable_of_hasCompactSupport (hasCompactSupport_testFnVec h).mul_right
  exact ⟨hlog, (hmul f).mul_prod (integrable_testFnVec g), (integrable_testFnVec f).mul_prod (hmul g)⟩

/-- The `Vec 2` integral of the pinned kernel expands into its logarithmic ABK term and the two
positive potential terms, with all three product integrands integrable. -/
theorem integral_gffKernelVec_pair (f g : TestFn) :
    (∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2,
      testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2
        ∂((volume : Measure (GaussianFields.Vec 2)).prod (volume : Measure (GaussianFields.Vec 2)))) =
      testFnLogPairing f g + testFnPotential f * testMass g + testMass f * testFnPotential g := by
  obtain ⟨hlog, hpotx, hpoty⟩ := integrable_testFnVec_parts f g
  rw [show (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
      testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2) = fun p =>
      (testFnVec f p.1 * testFnVec g p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2 +
        (testFnVec f p.1 * logNormPlusVec p.1) * testFnVec g p.2) +
        testFnVec f p.1 * (testFnVec g p.2 * logNormPlusVec p.2) from funext fun p => by
      rw [gffKernelVec_eq_aux]; ring]
  have h1 := integral_add (hlog.add hpotx) hpoty; simp only [Pi.add_apply] at h1
  rw [h1, integral_add hlog hpotx,
    integral_prod_mul (fun x => testFnVec f x * logNormPlusVec x) (testFnVec g),
    integral_prod_mul (testFnVec f) (fun y => testFnVec g y * logNormPlusVec y),
    integral_testFnVec, integral_testFnVec]
  rfl

/-- The DOZZ covariance is the explicit log-energy expansion of the equator projection. -/
theorem gffCov_eq_equatorLogEnergy (f g : TestFn) :
    gffCov f g = testFnLogPairing f g + testFnPotential f * testMass g + testMass f * testFnPotential g := by
  obtain ⟨hlog, hpotx, hpoty⟩ := integrable_testFnVec_parts f g
  let Fv : GaussianFields.Vec 2 × GaussianFields.Vec 2 → ℝ := fun p =>
    testFnVec f p.1 * gffKernelVec p.1 p.2 * testFnVec g p.2
  have hFv : Integrable Fv (volume.prod volume) := ((hlog.add hpotx).add hpoty).congr
    (ae_of_all _ fun p => by simp only [Pi.add_apply, Fv, gffKernelVec_eq_aux]; ring)
  have hcomp : (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2) = Fv ∘ complexPairToVecTwo :=
    funext fun p => by
      change f p.1 * gffKernel p.1 p.2 * g p.2 = Fv (complexToVecTwo p.1, complexToVecTwo p.2)
      simp [Fv, gffKernelVec, testFnVec_complexToVecTwo]
  have hFc : Integrable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2 * g p.2) (volume.prod volume) :=
    hcomp ▸ volume_preserving_complexPairToVecTwo.integrable_comp_of_integrable hFv
  calc gffCov f g = ∫ p : ℂ × ℂ, f p.1 * gffKernel p.1 p.2 * g p.2 ∂(volume.prod volume) :=
        (integral_prod _ hFc).symm
    _ = ∫ p : ℂ × ℂ, Fv (complexPairToVecTwo p) ∂(volume.prod volume) := by rw [hcomp]; rfl
    _ = ∫ p : GaussianFields.Vec 2 × GaussianFields.Vec 2, Fv p ∂(volume.prod volume) :=
        volume_preserving_complexPairToVecTwo.integral_comp' (f := complexPairToVecTwo) (g := Fv)
    _ = _ := integral_gffKernelVec_pair f g

/-- The ABK logarithmic covariance pairing is nonnegative on its diagonal, as it is the
covariance of the canonical L² Gaussian field. -/
theorem abkLogCovariancePairing_self_nonneg (ψ : GaussianFields.MeanZeroTestFunction 2) :
    0 ≤ GaussianFields.abkLogCovariancePairing ψ ψ := by
  let P := GaussianFields.scaleSpaceWhiteNoiseMeasure 2
  let X := GaussianFields.abkLogCorrelatedFieldL2Canonical (by norm_num : 0 < 2) (GaussianFields.abkStandardCutoff 2) ψ
  have hcov : 0 ≤ cov[X, X; P] := by rw [covariance_self (Lp.aestronglyMeasurable X).aemeasurable]; exact variance_nonneg X P
  rw [GaussianFields.covariance_abkLogCorrelatedFieldL2Canonical_eq_logCovariancePairing
    (by norm_num : 0 < 2) (GaussianFields.abkStandardCutoff 2) ψ ψ] at hcov
  exact (mul_nonneg_iff_of_pos_left (by rw [abkLGFCovarianceConstant_two_eq_one_div_two_pi]; positivity)).mp hcov

end DOZZ
