module

public import DOZZ.GMC.SharpMoments.InverseLimit
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.FieldChaosConvexPower
public import Mathlib.Analysis.Complex.ExponentialBounds
import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.InverseKahane
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {ρ : ℝ} (q r : ℝ) (hρ : 0 < ρ) (hq : 0 < q)

include hX hXc in
/-- A constant multiple of the circle field is a jointly measurable centered Gaussian field. -/
theorem circleAverage_smul_isCenteredGaussianField (c : ℝ) :
    IsCenteredGaussianField P  fun ω x => c * Xc ω x r  :=
  ⟨(hXc.1 r).const_mul c, fun _ x => centeredJointlyGaussian_coordinate_mul (circleAverage_finite_family_jointly_gaussian P X hX Xc hXc fun i => (x i, r)) fun _ => c⟩

/-- The `γ`-chaos is the `g`-chaos of the circle field scaled by `γ / g`. -/
theorem regularizedGMC_apply_eq_fieldChaosMass_scaled
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ g r : ℝ) (hg : g ≠ 0)
    (A : Set ℂ) (hA : MeasurableSet A) (ω : Ω) :
    regularizedGMC P Xc γ r ω A =
      fieldChaosMass P (fun ω x => γ / g * Xc ω x r) (gmcReferenceMeasure.restrict A)
        (fun _ => 1) g ω := by
  rw [regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ r A hA ω]
  apply lintegral_congr
  intro x
  congr 3
  rw [show (fun ω' => (γ / g * Xc ..) ^ 2) = fun ω' => (γ / g) ^ 2 * Xc ω' x r ^ 2 by grind, integral_const_mul]
  field_simp

include hX hXc

/-- The circle covariance is nonnegative on the reference disk at cutoffs `r ≥ 1`. -/
theorem circleField_covariance_nonneg_reference (hr : 1 ≤ r) {x : ℂ} (hx : x ∈ Metric.ball 0 (1 / 8)) (y : ℂ) (hy : y ∈ Metric.ball 0 (1 / 8)) :
    0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P := by
  apply  show ∀ (hclose : ‖x - y‖ + 2 * Real.exp _ ≤ 1), 0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P by
      intro hclose
      rw [circleField_covariance_eq hX hXc .., DOZZ.Proofs.CirclePotential.circleKernel_eq]
      have ha : 0 < Real.exp (-r) := Real.exp_pos _
      have hreg : 0 ≤ DOZZ.Proofs.CirclePotential.regAvg y r := by
        have := Real.circleAverage_mono (circleIntegrable_const 0 y (Real.exp (-r))) continuous_log_normPlus.continuousOn.circleIntegrable'
           fun v _ => DOZZ.Proofs.CirclePotential.log_normPlus_nonneg v 
        rwa [Real.circleAverage_const] at this
      have := Real.circleAverage_mono (circleIntegrable_const 0 x _) (DOZZ.Proofs.CirclePotential.continuous_innerPot y r).continuousOn.circleIntegrable' (by
          intro u hu
          rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
          have hlog : Real.log (max ‖u - y‖ _) ≤ 0 :=
            Real.log_nonpos (le_max_of_le_right ha.le) (max_le (by
              have := norm_sub_le_norm_sub_add_norm_sub u x y
              linarith) (by grind [norm_nonneg]))
          grind [DOZZ.Proofs.CirclePotential.innerPot, DOZZ.Proofs.CirclePotential.log_normPlus_nonneg])
      rwa [Real.circleAverage_const] at this 
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  have hxy  := norm_sub_le x y
  have he : Real.exp (-r) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  linarith

include hρ hq

/-- Coarse cutoffs: Jensen's bound on inverse moments, uniformly in `γ ≤ 2`. -/
theorem regularizedGMC_inverse_moment_le_coarse_uniform {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {T : ℝ} (hρ1 : ρ ≤ 1) (hT : 0 ≤ T) (hr : 0 ≤ r) (hrT : r ≤ T) :
    ∫⁻ ω,  regularizedGMC P Xc γ r ω (Metric.ball 0 ρ)  ^ (-q) ∂P ≤
      gmcReferenceMeasure (Metric.ball 0 ρ) ^ (-q) *
        ENNReal.ofReal (Real.exp (4 * (q ^ 2 + q) / 2 * (T + gmcCircleChartRemainder ρ))) := by
  have hVnn  :=
    add_nonneg hT (gmcCircleChartRemainder_nonneg hρ.le)
  have hγsq : γ ^ 2 ≤ 4 := (pow_le_pow_left₀ hγ.le hγ2.le 2).trans (by norm_num)
  refine (regularizedGMC_inverse_moment_le_variance  hX hq hXc r _ Metric.isOpen_ball.measurableSet (gmc_reference_ball_intensity_pos hρ hρ1).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))) (by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact gmcCircle_variance_le_coarse_chart hX hXc hρ.le r hr x hx.le hrT)).trans ?_
  gcongr

/-- Inverse moments of every small centered disk, uniformly in the cutoff and in `γ`. -/
theorem regularizedGMC_ball_inverse_moment_uniform_gamma {Γ : Set ℝ} (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo 0 2) (hρ8 : ρ ≤ 1 / 8) :
    ∃ K , ∀ γ ∈ Γ, ∀ t , 0 ≤ t →
      ∫⁻ ω,  regularizedGMC P Xc γ t ω (Metric.ball 0 ρ)  ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  obtain ⟨K₀, hK₀⟩ :=  show ∃ K , ∀ γ ∈ Γ, ∀ r : ℝ, 0 ≤ r → ∫⁻ ω,  regularizedGMC P Xc γ r ω _  ^ (-q) ∂P ≤ ENNReal.ofReal K by
      rcases Γ.eq_empty_or_nonempty with hempty | hne
      · simp_all
      set g : ℝ := sSup Γ with hgdef
      have hg := hΓ2 (hΓ.sSup_mem hne)
      obtain ⟨K₁, hK₁⟩ := regularizedGMC_reference_inverse_moment_uniform  (X := X) Xc q g hX hXc hg.1 hg.2 hq
      set B : ℝ≥0∞ := gmcReferenceMeasure _ ^ (-q) *
        ENNReal.ofReal _
        with hB
      refine ⟨max K₁ B.toReal, fun γ hγ r hr => ?_⟩
      have hγ' := hΓ2 hγ
      by_cases hr1 : 1 ≤ r
      · exact (show ∫⁻ ω,  regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))  ^ (-q) ∂P ≤ ∫⁻ ω,  regularizedGMC P Xc g r ω _  ^ (-q) ∂P by
            have hγg :=  le_csSup hΓ.bddAbove hγ 
            have hg : 0 < g := lt_of_lt_of_le hγ'.1 hγg
            set c : ℝ := γ / g with hc
            have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg hγ'.1.le hg.le) ((div_le_one hg).mpr hγg)
            set ν : Measure ℂ := gmcReferenceMeasure.restrict (Metric.ball 0 (1 / 8)) with hν
            have hνfin : IsFiniteMeasure ν := by
              rw [hν]
              exact isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (by simp)))
            have hk := kahane_field_power_convex (PX := P) (PY := P) (p := -q) ν _ measurable_const g ⟨1, fun _ => le_rfl⟩ (circleAverage_smul_isCenteredGaussianField (P := P) (X := X) (Xc := Xc) hX hXc ..) (circleAverage_isCenteredGaussianField (P := P) (X := X) (Xc := Xc) hX hXc r) (by
                rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict ( Metric.ball 0 (1 / 8)  ×ˢ  Metric.ball 0 (1 / 8) ) by
                    have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
                    rw [hν, Measure.prod_restrict]]
                filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)] with q hq.le
                rw [show (fun ω => c * Xc ω q.1 r * (c * Xc ω q.2 r)) =
                    fun ω => c ^ 2 * (Xc ω q.1 r * Xc ω q.2 r) by grind, integral_const_mul]
                grind [mul_le_of_le_one_left, circleField_covariance_nonneg_reference]) (by
                filter_upwards [] with x
                rw [show (fun ω => (c * Xc ω x r) ^ 2) = fun ω => c ^ 2 * Xc ω x r ^ 2 by grind, integral_const_mul]
                exact mul_le_of_le_one_left (by positivity) hc2) (Or.inl (by linarith))
            have hleft : ∀ ω, regularizedGMC P Xc γ r ω _ =
                fieldChaosMass P _ ν .. :=
               regularizedGMC_apply_eq_fieldChaosMass_scaled P X hX Xc hXc γ g r hg.ne' _ Metric.isOpen_ball.measurableSet 
            have hright : ∀ ω, regularizedGMC P Xc g r ω _ =
                fieldChaosMass P _ ν .. :=
               regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc g r _ Metric.isOpen_ball.measurableSet 
            grind).trans ((hK₁ r hr).trans (by simp))
      · refine (regularizedGMC_inverse_moment_le_coarse_uniform     (T := 1) hX hXc q r (by norm_num) hq hγ'.1 hγ'.2 (by norm_num) zero_le_one hr (by linarith)).trans ?_
        rw [← hB]
        exact (ENNReal.ofReal_toReal (by
            rw [hB]
            exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (gmc_reference_ball_intensity_pos (by norm_num) (by norm_num)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))) ENNReal.ofReal_ne_top)).symm.trans_le (by simp) 
  set t₁ : ℝ := max 1 (Real.log (1 / (7 * ρ))) with ht₁
  set B : ℝ≥0∞ := gmcReferenceMeasure (Metric.ball (0 : ℂ) ρ) ^ (-q) *
    ENNReal.ofReal (Real.exp (4 * (q ^ 2 + q) / 2 * (t₁ + gmcCircleChartRemainder ρ))) with hB
  set F : ℝ := (8 * ρ) ^ (-(4 * q + 2 * q ^ 2)) with hF
  refine ⟨max (F * max K₀ 0) B.toReal, fun γ hγ t ht => ?_⟩
  have hγ' := hΓ2 hγ
  by_cases htbig : t₁ ≤ t
  · have htlog  := (le_max_right ..).trans htbig
    have hexp7 : Real.exp (-t) ≤ 7 * ρ := by
      have h := Real.exp_le_exp.mpr (neg_le_neg htlog)
      rwa [Real.exp_neg (Real.log _), Real.exp_log (by positivity), one_div, inv_inv] at h
    change gmcMassMoment .. ≤ _
    rw [regularizedGMC_local_ball_moment_scale (P := P) (X := X) (Xc := Xc) (t := t) hX γ hXc (by norm_num) _ 0 hρ hρ8 (by norm_num) (by simp; linarith) (by
have : Real.exp _ * (1 / 8 / ρ) ≤ 7 / 8 := (mul_le_mul_of_nonneg_right hexp7 (by positivity)).trans_eq (by field_simp)
linarith) (by simp; linarith)]
    have hfac : ENNReal.ofReal ((ρ / (1 / 8)) ^ (2 * -q + γ ^ 2 * -q / 2 - γ ^ 2 * (-q) ^ 2 / 2)) ≤
        ENNReal.ofReal F := by
      apply ENNReal.ofReal_le_ofReal
      rw [hF, show ρ / (1 / 8) = 8 * ρ by field_simp]
      apply Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
      have hγsq : γ ^ 2 ≤ 4 := (pow_le_pow_left₀ hγ'.1.le hγ'.2.le 2).trans (by norm_num)
      nlinarith
    calc _
        ≤ ENNReal.ofReal F * ENNReal.ofReal (max K₀ 0) := by
          gcongr
          exact (hK₀ γ hγ _ (by
              rw [show Real.log _ = Real.log (8 * ρ) by ring_nf]
              have hlog : Real.log (1 / (7 * ρ)) + Real.log (8 * ρ) = Real.log (8 / 7) := by
                rw [← Real.log_mul (by positivity) (by positivity)]
                field_simp
              grind [Real.log_nonneg])).trans (by simp)
      _ ≤ _ := Eq.trans_le (by rw [← ENNReal.ofReal_mul (by positivity)]) (by simp)
  · refine (regularizedGMC_inverse_moment_le_coarse_uniform     (ρ := ρ) (T := t₁) hX hXc q t hρ hq hγ'.1 hγ'.2 (by linarith) (by positivity) ht (by linarith)).trans ?_
    rw [← hB]
    exact (ENNReal.ofReal_toReal (by
        rw [hB]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (gmc_reference_ball_intensity_pos hρ (by linarith)).ne' (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))) ENNReal.ofReal_ne_top)).symm.trans_le (by simp)

end DOZZ.Proofs
