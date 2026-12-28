module

public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.CompactOpen

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Real
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {x : ℂ} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (r : ℝ) (hXc : IsCircleAverage P X Xc)

include hX hXc in
/-- Restrict an arbitrary weak-limit GMC version to an open chart and express its limit using any
circle-average witness of the field. This makes the second sphere chart available without using the
GMC construction theorem. -/
theorem isGMCOf_restrict_admissible_version {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {U : Set ℂ} (hU : IsOpen U) :
    ∃ N ,
      IsAdmissibleGMCVersion P U (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ N ∧
      (∀ ω, IsFiniteMeasure (N ω)) ∧
      ∀ᵐ ω ∂P, (M ω).restrict U = N ω := by
  classical
  obtain ⟨N, hNmeas, hNfinite, hMN⟩ :=
    equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  rcases hM with ⟨_hMfinite, Xc0, hXc0, hMconv⟩
  let Y : Ω → ℝ → ℂ → ℝ := fun ω ε x => Xc ω x (Real.log (1 / ε))
  let Nc (ω : Ω) := (N ω).restrict U
  have hcutoffs (f : BoundedContinuousFunction ℂ ℝ)
      (hfcompact : HasCompactSupport (f : ℂ → ℝ))
      (hfU : tsupport (f : ℂ → ℝ) ⊆ U) (r : ℝ) :
      (fun ω => regularizedLogChaosTestMass P U (fun x => normPlus x ^ (-4 : ℝ))
          Y γ r ω f) =ᵐ[P] fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω := by
    have hfzero := boundedContinuousFunction_eq_zero_off_tsupport_subset hfU
    have hMass ω : regularizedLogChaosTestMass P U (fun x => normPlus x ^ (-4 : ℝ))
            Y γ r ω f =
          regularizedLogChaosTestMass P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
            Y γ r ω f := by
      grind [regularizedLogChaosTestMass, logRegularizationReference_restrict_of_subset, hU.measurableSet, integral_restrict_eq_integral_of_zero_on_compl]
    have hFull := circleCutoff_testMass_eq_regularizedGMC P X hX Xc hXc γ r
      (f := f)
    filter_upwards [] with ω
    grind
  have hconv (f : BoundedContinuousFunction ℂ ℝ)
      (hfcompact : HasCompactSupport (f : ℂ → ℝ))
      (hfU : tsupport (f : ℂ → ℝ) ⊆ U) :
      TendstoInMeasure P
        (fun r ω => regularizedLogChaosTestMass P U
          (fun x => normPlus x ^ (-4 : ℝ)) Y γ r ω f) atTop
        (fun ω => ∫ x, f x ∂Nc ω) := by
    have hseq (r : ℝ) := (hcutoffs f hfcompact hfU r).symm
    have htarget : (fun ω => ∫ x, f x ∂M ω) =ᵐ[P]
        fun ω => ∫ x, f x ∂Nc ω := by
      filter_upwards [hMN] with ω hω
      rw [show Nc ω = (N ω).restrict U by rfl, hω]
      exact (integral_restrict_eq_integral_of_zero_on_compl _ hU.measurableSet (boundedContinuousFunction_eq_zero_off_tsupport_subset hfU)).symm
    exact TendstoInMeasure.congr hseq htarget (by
        have hseq (r : ℝ) :
            (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
              fun ω => ∫ x, f x ∂regularizedGMC P Xc0 γ r ω := by
          filter_upwards [regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc hXc0]
            with ω hω
          grind
        exact TendstoInMeasure.congr (fun r => (hseq r).symm)
          (by simp) (hMconv f))
  refine ⟨Nc, ?_, by infer_instance, ?_⟩
  · refine ⟨by
        apply Measure.measurable_of_measurable_coe
        intro s hs
        rw [show (fun ω => Nc ω s) = fun ω => N ω _ by
            funext ω
            exact Measure.restrict_apply hs]
        exact (Measure.measurable_coe (hs.inter hU.measurableSet)).comp hNmeas, by
        intro ω
        rw [show Nc ω = (N ω).restrict U by rfl,
          Measure.restrict_apply (MeasurableSet.compl hU.measurableSet)]
        simp, by norm_num, ?_⟩
    assumption
  · filter_upwards [hMN] with ω hω
    grind

/-- Multiplying the clipping radius changes the logarithm by at most the absolute logarithm
of the multiplier, including zero distance. -/
theorem inversion_logmax_mul_scale_bound {q t c : ℝ}
    (hq : 0 ≤ q) (ht : 0 < t) (hc : 0 < c) :
    |Real.log (max q (t * c)) - Real.log (max q t)| ≤ |Real.log c| := by
  by_cases hq0 : q = 0
  · rw [hq0, max_eq_right (by positivity), max_eq_right ht.le,
      Real.log_mul ht.ne' hc.ne']
    simp
  · simpa only [div_inv_eq_mul, max_comm, Real.log_inv, abs_neg] using  inversion_logmax_div_scale_bound ht.le (lt_of_le_of_ne hq (Ne.symm hq0)) (inv_pos.mpr hc)

/-- Averaging the source field over an ordinary source circle, then evaluating at an inverted
point, gives a clipped target logarithm with scale `exp (-s) * ‖x‖ * ‖y‖`. The remainder is
exactly the pinning potential averaged on the source circle. -/
theorem inversion_innerPot_eq {y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) :
    CirclePotential.innerPot y⁻¹ s x⁻¹ =
      -Real.log (max ‖x - y‖ (Real.exp (-s) * (‖x‖ * ‖y‖))) +
        Real.log (normPlus x) + Real.log (normPlus y) +
          (CirclePotential.regAvg y⁻¹ s - Real.log (normPlus y⁻¹)) := by
  have hxN  := norm_pos_iff.mpr hx
  have hyN  := norm_pos_iff.mpr hy
  have hc  := mul_pos hxN hyN
  have hxPlus : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left ..)
  have hyPlus : 0 < normPlus y := lt_of_lt_of_le one_pos (le_max_left ..)
  unfold CirclePotential.innerPot
  rw [complexInv_distance_of_ne_zero hx hy, show max _ _ =
      max _ (Real.exp (-s) * (‖x‖ * ‖y‖)) / (‖x‖ * ‖y‖) by
      rw [← max_div_div_right hc.le]
      field_simp,
    Real.log_div (by positivity) hc.ne', Real.log_mul hxN.ne' hyN.ne',
    normPlus_inv_identity hx, normPlus_inv_identity hy,
    Real.log_div hxPlus.ne' hxN.ne', Real.log_div hyPlus.ne' hyN.ne']
  ring

/-- A uniform pointwise error on a circle bounds the difference of its two averages. -/
theorem abs_circleAverage_sub_circleAverage_le {f g : ℂ → ℝ} {ε C : ℝ} (hf : CircleIntegrable f x ε) (hg : CircleIntegrable g x ε) (hbound : ∀ u ∈ sphere x |ε|, |f u - g u| ≤ C) :
    |circleAverage f x ε - circleAverage g x ε| ≤ C := by
  rw [← circleAverage_fun_sub hf hg, abs_le]
  constructor
  · have h := circleAverage_mono (by simp) (hf.sub hg)
      fun u hu => (abs_le.mp (hbound u hu)).1
    rw [circleAverage_const] at h
    assumption
  · exact circleAverage_mono_on_of_le_circle (hf.sub hg)
      fun u hu => (abs_le.mp (hbound u hu)).2

/-- A smooth test can be punctured near zero with arbitrarily small circle-energy error. -/
theorem exists_inversionChart_testFn_gap_approx {f : TestFn} {R : ℝ} (hR : 0 < R) (hs : tsupport f ⊆ closedBall 0 R) :
    ∃ q : ℕ → TestFn,
      (∀ n, tsupport (q n) ⊆ inversionChart) ∧
      Tendsto (fun n => circleEnergyGap x r (q n)) atTop (𝓝 (circleEnergyGap x r f)) := by
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity,
      by bound⟩
  let q : ℕ → TestFn := fun n =>
    ⟨fun z => f z * (1 - b n z), f.contDiff.mul (contDiff_const.sub (b n).contDiff),
      f.hasCompactSupport.mul_right, subset_univ _⟩
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let g (z : ℂ) := if z = 0 then 0 else f z
  have hg : g =ᵐ[volume] f := by
    filter_upwards [volume.ae_ne 0] with z hz
    grind
  refine ⟨q, by
      intro n z hz
      change z ≠ 0
      intro hz0
      apply ((show tsupport _ ⊆
    (ball (0 : ℂ) (1 / ((n : ℝ) + 2)))ᶜ by
    apply closure_minimal _ isOpen_ball.isClosed_compl
    intro z hz hzball
    exact hz (by dsimp only; rw [(b n).one_of_mem_closedBall (ball_subset_closedBall hzball)]; simp)) (tsupport_mul_subset_right hz))
      simp only [hz0, mem_ball, dist_self]; positivity, ?_⟩
  simp_rw [← densityCircleGap_testFn]
  rw [← show densityCircleGap x r g = densityCircleGap .. by
      simp only [densityCircleGap, show densityEnergy g g = densityEnergy (⇑f) (⇑f) by
          apply integral_congr_ae
          filter_upwards [ (Measure.quasiMeasurePreserving_fst  ).ae_eq_comp hg ,  (Measure.quasiMeasurePreserving_snd  (ν := (volume : Measure ℂ))).ae_eq_comp hg ] with p hp hq
          grind, show  ∫ z, g z * ∫ w, gffKernel z w ∂circleMeasure x r  =
          ∫ z, (⇑f) z * ∫ w, gffKernel z w ∂circleMeasure x r by
          apply integral_congr_ae
          filter_upwards [hg] with z hz
          grind]]
  apply tendsto_densityCircleGap_of_common_support x r hR ((norm_nonneg _).trans (hM 0)) (fun n => (q n).continuous.measurable) (fun n => (subset_tsupport _).trans (tsupport_mul_subset_left.trans hs)) _ (by
      intro z
      by_cases hz : z = 0
      · subst z
        have hzero n : q n 0 = 0 := by
          change _ * (1 - b n 0) = 0
          rw [(b n).one_of_mem_closedBall (by simp [b]; positivity)]
          ring
        simp [hzero, g]
      · apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [((show Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop _ by
            convert (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
              (tendsto_add_atTop_nat 2) using 1
            grind).eventually (gt_mem_nhds (norm_pos_iff.mpr hz)))] with n hn
        simp [q, g, hz, image_eq_zero_of_notMem_tsupport (by
              rw [(b n).tsupport_eq]
              simpa using hn)])
  intro n z
  change |_ * _| ≤ M
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (b n).le_one)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (b n).nonneg)).trans
    (by simp_all)

include hX hXc

/-- For each fixed circle radius, covariance against any Gaussian `L²` limit is a continuous
function of the center. -/
theorem continuous_gaussianCovariance_circle_of_IsGaussianL2Limit {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) :
    Continuous (fun x => gaussianCovariance P (fun ω => Xc ω x r) L) := by
  let _  := hX.1
  have hmeanL : (∫ ω, L ω ∂P) = 0 := by
      let _  := hX.1
      obtain ⟨hLmem, f, hLapprox⟩ := hL
      have hcomm n : eLpNorm (fun ω => _ - L ω) 2 P =
                   eLpNorm (fun ω => _ - X ω (f n)) 2 P := eLpNorm_sub_comm ..
      exact integral_eq_zero_of_eLpNorm_sub
        (fun n => equatorGFF_test_memLp X hX _) hLmem
        (fun n => equatorGFF_test_integral X hX (f n)) (by simp_all)
  have hmeanCircle x  :=
    (circleAverage_isGaussianProcess P X Xc hX hXc).2 x r
  have hpair x :
      gaussianCovariance P (fun ω => Xc ω x r) L =
        inner ℝ (circleAverageL2 hXc (x, r)) (hL.1.toLp L) := by
    rw [show gaussianCovariance P _ L =
          covariance _ L P by
        unfold gaussianCovariance
        rw [covariance_eq_sub (hXc.2.1 x r) hL.1, hmeanCircle x, hmeanL]
        simp, ← covariance_congr_ae (circleAverageL2_ae_eq (x, r) hXc)
      (MemLp.coeFn_toLp hL.1), covariance_L2_eq]
    grind [integral_congr_ae, MemLp.coeFn_toLp]
  have hcircle : Continuous  fun x : ℂ => circleAverageL2 hXc (x, r)  :=
    (continuous_circleAverageL2 hX hXc).comp (continuous_id.prodMk continuous_const)
  simpa only [hpair] using hcircle.inner continuous_const

/-- A fixed-radius circle process has a measurable realization as a random continuous function.
Its coordinates agree almost surely with the supplied `IsCircleAverage` witness. -/
theorem exists_measurable_continuousCircleProfile :
    ∃ Z : Ω → C(ℂ, ℝ),
      (∀ x, Measurable  fun ω => Z ω x ) ∧
      (∀ x, (fun ω => Z ω x) =ᵐ[P] fun ω => Xc ω x r) ∧
      Measurable Z := by
  classical
  let _  := hX.1
  let Y : ℂ × ℝ → Ω → ℝ := fun p ω => Xc ω p.1 p.2
  have hprocess := circleAverage_isGaussianProcess P X Xc hX hXc
  have hmeas (p : ℂ × ℝ) : Measurable (Y p) := (hXc.1 p.2).comp (measurable_id.prodMk measurable_const)
  have hmem (p : ℂ × ℝ)  := hXc.2.1 p.1 p.2
  have hmean (p : ℂ × ℝ)  := hprocess.2 p.1 p.2
  have hcov p q :
      ProbabilityTheory.covariance (Y p) (Y q) P =
        ∫ z, ∫ w, gffKernel z w ∂circleMeasure p.1 p.2 ∂circleMeasure q.1 q.2 := by
    rw [ProbabilityTheory.covariance_comm]
    simpa [Y, gaussianCovariance, ProbabilityTheory.covariance, hmean q, hmean p] using
       isCircleAverage_covariance hX q.1 hXc q.2 p.1 p.2 
  obtain ⟨Z, hZm, hZcont, hZae⟩ :=
    exists_continuous_circleL2_modification_at_radius hmeas hmem hprocess.1 hmean hcov r
  have hZ0cont ω  := hZcont ω
  refine ⟨fun ω => ⟨(fun ω x => Z x ω) ω, hZ0cont ω⟩, ?_, ?_, ContinuousMap.measurable_iff_eval.mpr hZm⟩
  · assumption
  assumption

end DOZZ.Proofs
