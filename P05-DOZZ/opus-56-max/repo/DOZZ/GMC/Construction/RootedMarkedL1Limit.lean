module

public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
import DOZZ.GMC.Construction.GMCMeasurableVersion
import DOZZ.GMC.FieldChaosMultiNegativePower
import DOZZ.GMC.Moments.ExactScaleBallMoment
import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Moments.ExactScaleBallMass
import DOZZ.GMC.Moments.ExactScaleLimit
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Construction.GMCIntensityAdapter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DOZZ.GMC.FieldChaosConstantTrickConcave

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}
  (hM : IsGMCOf P X γ M) (z : ℂ) (hXc : IsCircleAverage P X Xc) {φ : Ω → ℝ} {A : Set ℂ} {R : ℝ}
  (r : ℝ) (hA : MeasurableSet A) (hr : 0 < r) (hφ : AEStronglyMeasurable φ P) (x : ℂ) (hR : 0 < R)
  {B : ℝ} (hrR : r ≤ R) (y : ℂ) (hB : 0 ≤ B) (hR1 : R < 1) (hx : ‖x‖ ≤ R) (hzr : ‖z‖ + r < 1)
  (p : ℝ) (hy : ‖y‖ ≤ R)

include hX hγ hγ2 hM hr hR hrR hR1 hzr

/-- Exact scaling expressed using the radius itself, with the Gaussian exponent
`gmcScaleExponent`. -/
theorem gmc_local_ball_moment_scale :
    gmcMassMoment P M (Metric.ball z r) p =
      ENNReal.ofReal ((r / R) ^ gmcScaleExponent γ p) *
        gmcMassMoment P M (Metric.ball 0 R) p := by
  have he : r / R * R = r := div_mul_cancel₀ _ hR.ne'
  have h := gmc_affine_openBall_moment_scale γ (by positivity) p ((div_le_one hR).mpr hrR) hX hγ hγ2 hM hR hR1 (by linarith)
  grind [gmcScaleExponent, Q]

/-- Local scaling preserves infinite moments as well as finite ones. -/
theorem gmc_local_ball_moment_finite_iff :
    gmcMassMoment P M (Metric.ball z r) p < ⊤ ↔
      gmcMassMoment P M (Metric.ball 0 R) p < ⊤ := by
  have he : r / R * R = r := div_mul_cancel₀ _ hR.ne'
  simpa only [he] using  show gmcMassMoment P M (Metric.ball z ( r / R  * R)) p < ⊤ ↔ gmcMassMoment P M _ p < ⊤ by
      have hc :=  div_pos hr hR 
      have hscale := gmc_affine_openBall_moment_scale γ hc p ((div_le_one hR).mpr hrR) hX hγ hγ2 hM hR hR1 (by linarith)
      let ξ  := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
      have hfactorPos : 0 < ENNReal.ofReal _ :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc ξ)
      have hfactorTop : ENNReal.ofReal ((r / R) ^ ξ) < ⊤ := ENNReal.ofReal_lt_top
      rw [hscale, show 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 = ξ by rfl]
      constructor
      · grind [ENNReal.lt_top_of_mul_ne_top_right, ne_of_gt]
      grind [ENNReal.mul_ne_top, ne_of_lt] 

/-- The exact local ball moment is independent of its center while its translated disk stays
inside the unit logarithmic chart. This is equality of actual GMC moments at every real order. -/
theorem gmc_local_ball_moment_center_eq (w : ℂ) (hwr : ‖w‖ + r < 1) :
    gmcMassMoment P M (Metric.ball z r) p = gmcMassMoment P M (Metric.ball w r) p := by
  rw [gmc_local_ball_moment_scale hX γ hγ hγ2 hM z _ hr hR hrR hR1 hzr p,
    gmc_local_ball_moment_scale hX γ hγ hγ2 hM w _ hr hR hrR hR1 hwr p]

omit hr hrR hzr

/-- On the exact local chart, a positive finite reference moment is equivalent to the full
two-sided scaling estimate at that order. Finiteness of the reference moment is one side of the
equivalence, not an assumption, at every order including the inverse ones. -/
theorem gmc_local_twoSided_ball_scaling_iff :
     0 < gmcMassMoment P M (Metric.ball 0 R) p ∧
        gmcMassMoment P M (Metric.ball 0 R) p < ⊤  ↔
      ∃ C , 0 < C ∧ ∀ z , ∀ r , 0 < r → r ≤ R → ‖z‖ + r < 1 →
        ENNReal.ofReal (C⁻¹ * r ^ gmcScaleExponent γ p) ≤
            gmcMassMoment P M (Metric.ball z r) p ∧
          gmcMassMoment P M (Metric.ball z r) p ≤
            ENNReal.ofReal (C * r ^ gmcScaleExponent γ p) := by
  let ξ := gmcScaleExponent γ p
  constructor
  · rintro ⟨hBp, hBf⟩
    let D  := R ^ (-ξ) * (gmcMassMoment P M (Metric.ball 0 R) p).toReal
    refine ⟨max D D⁻¹, (mul_pos (by positivity) (ENNReal.toReal_pos hBp.ne' hBf.ne)).trans_le (le_max_left ..), ?_⟩
    intro z r hr hrR hzr
    rw [show gmcMassMoment .. = ENNReal.ofReal (D * r ^ ξ) by
        rw [show gmcMassMoment .. = ENNReal.ofReal (R ^ (-gmcScaleExponent ..)) * ENNReal.ofReal (r ^ gmcScaleExponent ..) * gmcMassMoment P M (Metric.ball 0 R) p by
            rw [gmc_local_ball_moment_scale hX γ hγ hγ2 hM z _ hr hR hrR hR1 hzr p, show (r / R) ^ gmcScaleExponent .. =
                R ^ (-gmcScaleExponent ..) * r ^ gmcScaleExponent .. by
                rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity),
                  Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
                ring, ENNReal.ofReal_mul (by positivity)], (ENNReal.ofReal_toReal hBf.ne).symm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        grind]
    grind [ENNReal.ofReal_le_ofReal, mul_le_mul_of_nonneg_right, Real.rpow_nonneg]
  · rintro ⟨C, hC, hBound⟩
    have hb := hBound 0 R hR le_rfl (by simp_all)
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le hb.1, hb.2.trans_lt ENNReal.ofReal_lt_top⟩

omit hγ hγ2 hM hR hR1

include hXc

/-- The circle average at a fixed radius is a jointly measurable centered Gaussian field. -/
theorem circleAverage_isCenteredGaussianField :
    IsCenteredGaussianField P  fun ω x => Xc ω x r  :=
  ⟨hXc.1 r, fun _ x => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc
    fun i => (x i, r)⟩

omit hX hXc in
/-- A cutoff chaos mass on a measurable set is the continuum Wick mass of the circle field
against the restricted reference measure. -/
theorem regularizedGMC_apply_eq_fieldChaosMass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (A : Set ℂ) (hA : MeasurableSet A) (ω : Ω) :
    regularizedGMC P Xc γ r ω A =
      fieldChaosMass P (fun ω x => Xc ω x r) (gmcReferenceMeasure.restrict A)
        (fun _ => 1) γ ω := by
  let _ := hX.1
  rw [regularizedGMC_mass_eq_wick_lintegral hXc γ r hA ω, fieldChaosMass]
  apply lintegral_congr
  intro x
  simp [gmcCircleWickDensity]

include hA in
/-- A weighted cutoff chaos mass on a measurable set is the continuum Wick mass of the circle
field with that weight against the restricted reference measure. -/
theorem regularizedGMC_weighted_eq_fieldChaosMass {w : ℂ → ℝ≥0} (hw : Measurable w) (ω : Ω) :
    (∫⁻ x in A, (w x) ∂regularizedGMC P Xc γ r ω) =
      fieldChaosMass P (fun ω x => Xc ω x r) (gmcReferenceMeasure.restrict A) w γ ω := by
  let _ := hX.1
  have hW : Measurable (gmcCircleWickDensity P Xc γ r ω) :=
    (measurable_gmcCircleWickDensity hXc ..).comp
      (measurable_const.prodMk measurable_id)
  rw [regularizedGMC_eq_reference_withDensity_PositiveRoot hXc .., restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ hW (by fun_prop), fieldChaosMass]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, gmcCircleWickDensity]
  ring

/-- The covariance of two circle averages at a common radius is the double circle average of
the equator kernel. -/
theorem circleField_covariance_eq :
    ∫ ω, Xc ω x r * Xc ω y r ∂P = circleKernel x r y r :=
  isCircleAverage_covariance hX x hXc r y r

include hx hy

/-- On a bounded chart the circle covariance is at most `log (1 / max ‖x - y‖ e^{-r})` plus the
uniform chart remainder. -/
theorem circleField_covariance_le_log (hR : 0 ≤ R) (hr : 0 ≤ r) :
    ∫ ω, Xc ω x r * Xc ω y r ∂P ≤
      Real.log (1 / max ‖x - y‖ (Real.exp (-r))) + (Real.log 3 + 2 * Real.log (1 + R)) := by
  rw [circleField_covariance_eq hX hXc ..]
  have h := abs_circleKernel_sub_log_le R hR x y hx hy r r hr hr
  grind

/-- On a bounded chart the circle covariance is at least `log (1 / max ‖x - y‖ e^{-r})` minus the
uniform chart remainder. -/
theorem circleField_covariance_ge_log (hR : 0 ≤ R) (hr : 0 ≤ r) :
    Real.log (1 / max ‖x - y‖ (Real.exp (-r))) - (Real.log 3 + 2 * Real.log (1 + R)) ≤
      ∫ ω, Xc ω x r * Xc ω y r ∂P := by
  rw [circleField_covariance_eq hX hXc ..]
  have h := abs_circleKernel_sub_log_le R hR x y hx hy r r hr hr
  grind

omit hX hXc hx hy

include hφ hB in
/-- A fixed bounded measurable mark can multiply an L1-convergent density. -/
theorem integral_bounded_mul_tendsto_of_l1 {F : ℕ → Ω → ℝ} {G : Ω → ℝ} (hF : ∀ n, Integrable (F n) P) (hG : Integrable G P) (hbound : ∀ ω, |φ ω| ≤ B) (hL1 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal |F n ω - G ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, φ ω * F n ω ∂P) atTop
      (𝓝 (∫ ω, φ ω * G ω ∂P)) := by
  have hφnorm : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ B := ae_of_all _ fun ω => by
    simp_all
  exact tendsto_integral_of_L1 _
    (by fun_prop) (Eventually.of_forall fun n => (hF n).bdd_mul hφ hφnorm) (by
      have hscale : Tendsto (fun n => ENNReal.ofReal B *
          ∫⁻ ω, ENNReal.ofReal |F n ω - G ω| ∂P) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
        (fun _ => zero_le) fun n => ?_
      exact LE.le.trans_eq (by
              apply lintegral_mono
              intro ω
              change ‖_ - _ * G ω‖ₑ ≤
                ENNReal.ofReal B * ENNReal.ofReal _
              rw [← mul_sub, Real.enorm_eq_ofReal_abs, abs_mul]
              exact (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (hbound ω) (abs_nonneg _))).trans_eq
                  (ENNReal.ofReal_mul hB)) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))

/-- A finite expected nonnegative mass has an integrable real representative. -/
theorem integrable_mass_toReal_of_finite_expectation {a : Ω → ℝ≥0∞} (ha : AEMeasurable a P) (haFinite : ∀ᵐ ω ∂P, a ω ≠ ⊤) (hmean :  ∫⁻ ω, a ω ∂P  < ⊤) : Integrable (fun ω => (a ω).toReal) P := by
  refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable ha).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact (lintegral_congr_ae (by
      filter_upwards [haFinite] with ω hω
      exact ENNReal.ofReal_toReal hω)).trans_lt hmean

include hX hγ hγ2 hM hXc hA hφ hB

/-- A bounded nonnegative sample mark preserves convergence of extended expected set masses. -/
theorem regularizedGMC_bounded_mass_mark_lintegral_tendsto (hAR : A ⊆ Metric.closedBall 0 R) (hφpos : ∀ ω, 0 ≤ φ ω) (hbound : ∀ ω, |φ ω| ≤ B) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (φ ω) *
      regularizedGMC P Xc γ n ω A ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (φ ω) * M ω A ∂P)) := by
  have href  :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ A)) gmcReferenceMeasure_univ_ne_top.lt_top
  have hmark (a : Ω → ℝ≥0∞) (ha : AEMeasurable a P)
      (hafin : ∀ᵐ ω ∂P, a ω ≠ ⊤) (hmean :  ∫⁻ ω, a ω ∂P  < ⊤) :
      ENNReal.ofReal (∫ ω, φ ω * (a ω).toReal ∂P) =
        ∫⁻ ω, ENNReal.ofReal (φ ω) * a ω ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal ((integrable_mass_toReal_of_finite_expectation ha hafin hmean).bdd_mul hφ (ae_of_all _ fun ω => hbound ω))
      (ae_of_all _ fun ω => mul_nonneg (hφpos ω) ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [hafin] with ω hω
    simp_all
  have hcut n : ENNReal.ofReal (∫ ω, φ ω *
      (regularizedGMC P Xc γ n ω A).toReal ∂P) =
      ∫⁻ ω, ENNReal.ofReal (φ ω) * regularizedGMC P Xc γ n ω A ∂P := by
    apply hmark
    · exact ((Measure.measurable_coe hA).comp
        (regularizedGMC_measurable γ n hX hXc)).aemeasurable
    · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
      simp
    · rw [regularizedGMC_lintegral_eq_reference γ hX hXc n hA]
      assumption
  simpa only [Function.comp_def, hcut, show ENNReal.ofReal _ =
      ∫⁻ ω, ENNReal.ofReal _ * M ω A ∂P by
      apply hmark
      · apply gmc_set_mass_aemeasurable_of_isGMCOf <;> assumption
      · exact ae_of_all _ fun ω => @measure_ne_top ℂ _ _ (hM.1 ω) A
      grind [equatorGFF_GMC_intensity]] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (show Tendsto (fun n : ℕ => ∫ ω, φ ω * (regularizedGMC P Xc γ (n : ℝ) ω A).toReal ∂P) atTop (𝓝 (∫ ω, φ ω * (M ω A).toReal ∂P)) by
      have hcut (n : ℕ) : Integrable (fun ω =>
          (regularizedGMC P Xc γ n ω A).toReal) P := by
        apply integrable_mass_toReal_of_finite_expectation
        · exact ((Measure.measurable_coe hA).comp
            (regularizedGMC_measurable γ n hX hXc)).aemeasurable
        · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
          simp
        · rw [regularizedGMC_lintegral_eq_reference γ hX hXc n hA]
          assumption
      exact integral_bounded_mul_tendsto_of_l1 hφ hB hcut (by
          apply integrable_mass_toReal_of_finite_expectation
          · apply gmc_set_mass_aemeasurable_of_isGMCOf <;> assumption
          · exact ae_of_all _ fun ω => @measure_ne_top ℂ _ _ (hM.1 ω) A
          grind [equatorGFF_GMC_intensity]) hbound ((equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 hX hγ hγ2 hA hM hXc hAR).comp
            tendsto_natCast_atTop_atTop))

end DOZZ.Proofs
