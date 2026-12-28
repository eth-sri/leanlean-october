module

public import DOZZ.FourPoint.BPZ.WeakConvMixed
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.GMC.SharpMoments.WeightedTransfer
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.BPZ.WeakConv
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.GMC.SharpMoments.WeightedScale
import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Brownian.Williams.MaximumGeometry
public import Mathlib.Probability.Distributions.Pareto
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The cutoff chaos, replaced by the zero measure where its total mass is infinite. -/
def bpzCutChaos (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω) :
    Measure ℂ :=
  if regularizedGMC P Xc γ r ω Set.univ < ⊤ then regularizedGMC P Xc γ r ω else 0

theorem bpzCutChaos_isFiniteMeasure (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω) :
    IsFiniteMeasure (bpzCutChaos P Xc γ r ω) := by
  unfold bpzCutChaos
  split_ifs with h
  · exact ⟨h⟩
  infer_instance

theorem measurable_bpzCutChaos (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    Measurable (bpzCutChaos P Xc γ r) := by
  have hm := regularizedGMC_measurable γ r hX hXc
  exact Measurable.ite (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const) hm measurable_const

theorem bpzCutChaos_ae_eq (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ) :
    ∀ᵐ ω ∂P, bpzCutChaos P Xc γ r ω = regularizedGMC P Xc γ r ω := by
  filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
  unfold bpzCutChaos
  simp

/-- The integer-cutoff chaos converges weakly in probability to the limit chaos. -/
theorem bpzWeakConv_gmc (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (hMm : Measurable M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) :
    BPZWeakConv P (fun n => bpzCutChaos P Xc γ n) M where
  meas n := measurable_bpzCutChaos P X hX Xc hXc γ n
  meas₀ := hMm
  fin n ω := bpzCutChaos_isFiniteMeasure P Xc γ n ω
  fin₀ := hM.1
  conv f hf C R hfb hfs := by
    refine TendstoInMeasure.congr_left (fun n => ((show ∀ n : ℕ, (fun ω => ∫ x, f x ∂bpzCutChaos P Xc γ n ω) =ᵐ[P]
        fun ω => ∫ x, f x ∂regularizedGMC P Xc γ n ω by
        intro n
        filter_upwards [bpzCutChaos_ae_eq P X hX Xc hXc γ n] with ω hω
        grind) n).symm) ?_
    exact DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _
      (fun n => ((measurable_integral_measure hf).comp
        (regularizedGMC_measurable γ n hX hXc)).aestronglyMeasurable)
      ((measurable_integral_measure hf).comp hMm).aestronglyMeasurable ((regularizedGMC_integral_l1_tendsto hX hγ hγ2 hM hXc R hf C hfb fun x hx => hfs x (by
                                                                simp_all)).comp tendsto_natCast_atTop_atTop)

end DOZZ.Proofs

end

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Φ : Ω → S → ℝ}
  {γ : ℝ} (hΦ : IsCenteredGaussianField P Φ) (hγ : 0 < γ) (A : Set S)

include hγ in
/-- Subcritical weighted moments vanish with a positive power, uniformly in the unit chart. -/
theorem fusion_weightedMoment_small_uniform {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α p : ℝ} (hp : 0 < p) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    let ξ := γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2
    0 < ξ ∧ ∃ C , C < ⊤ ∧ ∀ z , ‖z‖ ≤ 1 → ∀ r ,
      0 < r → r ≤ 1 / 8 →
      weightedGmcBallMoment P M γ α z r p ≤ C * ENNReal.ofReal (r ^ ξ) := by
  let ξ := γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2
  change 0 < ξ ∧ _
  have hpin := (lt_min_iff.mp hpRange).2
  refine ⟨by
      rw [div_mul_eq_mul_div] at hpin
      have h := (lt_div_iff₀ hγ).mp hpin
      have h' : γ ^ 2 * p < 2 * γ * (Q γ - α) := by
        nlinarith
      have hh := mul_lt_mul_of_pos_left h' hp
      grind,  ENNReal.ofReal (Real.exp
         (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + 2))) / 2 * |p ^ 2 - p|)) *
       ENNReal.ofReal (((1 : ℝ) + 2) ^ 4) ^ |p|  * ENNReal.ofReal ((8 : ℝ) ^ ξ) *  weightedGmcBallMoment P M γ α 0 _ p ,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                           (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top).lt_top) ENNReal.ofReal_lt_top) (weightedGmcBallMoment_lt_top_of_sharp_range hX hγ hγ2 hM α 0 (1 / 8) (by norm_num) hp hpRange), ?_⟩
  intro z hz r hr hr8
  have hscale := gmc_weighted_ball_moment_scale (p := p) (c := 8 * r) (R := 1 / 8) γ hX (by positivity) α hM (by linarith) (by norm_num) (by norm_num)
  rw [show 8 * r * (1 / 8) = r by ring, show (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 = ξ by
      grind [Q], Real.mul_rpow (by positivity) hr.le,
    ENNReal.ofReal_mul (by positivity)] at hscale
  exact (show weightedGmcBallMoment .. ≤ (ENNReal.ofReal _ * ENNReal.ofReal _ ^ |p|) * weightedGmcBallMoment P M γ α .. by
      have hmono : ∀ᵐ ω ∂P, Monotone fun N  => (∫⁻ x in Metric.ball z r,
          (insertionTruncWeight γ α N (x - z)) ∂M ω) ^ p := by
        refine Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow ?_ hp.le
        apply lintegral_mono
        intro x
        simp only [coe_insertionTruncWeight]
        exact insertionTruncWeightE_mono γ α hmn
      exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun N =>
               (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (measurable_coe_nnreal_ennreal.comp ((measurable_insertionTruncWeight ..).comp
                   (measurable_id.sub_const z))) Metric.isOpen_ball.measurableSet).pow_const p) hmono (Eventually.of_forall fun ω =>
                                                                                    ((ENNReal.continuous_rpow_const ).tendsto _).comp
                                                                                      (insertionTrunc_mass_tendsto ..))) (by
          intro N
          refine (gmc_weighted_ball_moment_transfer hX hγ hγ2 z hM r hr hr8 (2 : ℝ) (measurable_insertionTruncWeight γ α N) (insertionTruncWeight_le γ α N) hp (lt_min_iff.mp hpRange).1 (0 : ℂ) (by norm_num) (by linarith) (by simp; linarith)).trans (mul_le_mul' le_rfl ?_)
          apply lintegral_mono
          intro ω
          refine ENNReal.rpow_le_rpow ?_ hp.le
          apply lintegral_mono
          intro x
          grind [coe_insertionTruncWeight, insertionTruncWeightE_le_weight])).trans_eq (by rw [hscale]; ring)

/-- Use the first field copy on `A` and the second independent copy on its complement. -/
def reflected_decoupled_field {Ω S : Type*} (Φ : Ω → S → ℝ) (A : Set S)
    (ω : Ω × Ω) (x : S) : ℝ := A.indicator (Φ ω.1) x + Aᶜ.indicator (Φ ω.2) x

include hΦ

/-- Within either region the covariance is unchanged; across the regions it is zero. -/
theorem reflected_decoupled_field_covariance (x y : S) :
    gaussianCovariance (P.prod P) (fun ω => reflected_decoupled_field Φ A ω x)
      (fun ω => reflected_decoupled_field Φ A ω y) =
      if (x ∈ A ↔ y ∈ A) then gaussianCovariance P (fun ω => Φ ω x) (fun ω => Φ ω y)
        else 0 := by
  classical
  let _  := (hΦ.2 0 Fin.elim0).1
  change gaussianCovariance _
    (fun ω => _ + _)
    (fun ω => _ + _) = _
  rw [gaussianCovariance_prod_add (gluedField_memLp_indicator hΦ ..) (gluedField_memLp_indicator hΦ ..) (gluedField_memLp_indicator hΦ Aᶜ x) (gluedField_memLp_indicator hΦ Aᶜ y) (gluedField_integral_indicator hΦ ..) (gluedField_integral_indicator hΦ ..)]
  unfold gaussianCovariance
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp only [hx, hy, mem_compl_iff, Set.indicator_of_mem, Set.indicator_of_notMem,
      iff_self, iff_false, false_iff, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, zero_mul, mul_zero, integral_zero, add_zero, zero_add]

/-- The independent-copy Wick mass is the sum of the two independent regional masses. -/
theorem reflected_decoupled_field_mass (hA : MeasurableSet A) (ν : Measure S) (h : S → ℝ≥0) (ω : Ω × Ω) :
    fieldChaosMass (P.prod P) (reflected_decoupled_field Φ A) ν h γ ω =
      fieldChaosMass P Φ (ν.restrict A) h γ ω.1 +
        fieldChaosMass P Φ (ν.restrict Aᶜ) h γ ω.2 := by
  have hvar x :  ∫ q,  reflected_decoupled_field Φ A q x  ^ 2 ∂P.prod P  =
      ∫ q,  Φ q x  ^ 2 ∂P := by
    simpa only [ite_true, gaussianCovariance, pow_two] using  reflected_decoupled_field_covariance hΦ A x x 
  refine (lintegral_add_compl _ hA).symm.trans ?_
  congr 1
  · apply setLIntegral_congr_fun hA
    intro x hx
    dsimp only
    rw [hvar, reflected_decoupled_field, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (show x ∉ Aᶜ from fun hn => hn hx), add_zero]
  · apply setLIntegral_congr_fun hA.compl
    intro x hx
    dsimp only
    rw [hvar, reflected_decoupled_field, Set.indicator_of_notMem  hx ,
      Set.indicator_of_mem hx, zero_add]

omit hΦ

/-- The scale-one Pareto measure has the literal power tail above its lower endpoint. -/
theorem reflected_pareto_tail {a v : ℝ} (ha : 0 < a) (hv : 1 ≤ v) :
    paretoMeasure 1 a (Ioi v) = ENNReal.ofReal (v ^ (-a)) := by
  have hp  := zero_lt_one.trans_le hv
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi, show  ∫⁻ y in Ioi v, paretoPDF 1 a y  =
      ∫⁻ y in Ioi v, ENNReal.ofReal _ by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      rw [paretoPDF_of_le (hv.trans hy.le), Real.one_rpow, mul_one], ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) hp).const_mul a) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg ha.le (Real.rpow_nonneg (hp.trans hy).le _)), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hp]
  grind

/-- The Pareto variable is at least one almost surely. -/
theorem reflected_pareto_ge_one_ae {a : ℝ} : ∀ᵐ v ∂paretoMeasure 1 a, 1 ≤ v := by
  rw [ae_iff]
  simp
  change paretoMeasure 1 a (Iio 1) = 0
  rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

include hγ

/-- Exponentiating the literal Brownian maximum gives the scale-one Pareto law of order 2nu/gamma. -/
theorem reflected_brownian_maximum_pareto_law {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {ν : ℝ} (hν : 0 < ν) :
    P.map (fun p => Real.exp (γ * driftedBrownianMaximum ν p)) =
      paretoMeasure 1 (2 * ν / γ) := by
  let _  := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ha : 0 < 2 * ν / γ := div_pos (by positivity) hγ
  let _ := isProbabilityMeasure_paretoMeasure zero_lt_one ha
  have hmax := aemeasurable_driftedBrownianMaximum hν hB
  have hm : AEMeasurable _ P :=
    (hmax.const_mul γ).exp
  let _  :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have htail v : P.map (fun p => Real.exp (γ * driftedBrownianMaximum ν p)) (Ioi v) =
      paretoMeasure 1 (2 * ν / γ) (Ioi v) := by
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ioi]
    by_cases hv : 1 ≤ v
    · have hp  := zero_lt_one.trans_le hv
      rw [show (fun p => Real.exp _) ⁻¹' Ioi v =
           driftedBrownianMaximum ν  ⁻¹' Ioi (Real.log v / γ) by
          ext p
          simp [← Real.log_lt_iff_lt_exp hp, div_lt_iff₀ hγ, mul_comm γ], ← Measure.map_apply_of_aemeasurable hmax measurableSet_Ioi,
        brownianPath_globalMaximum_Ioi hν hB (div_nonneg (Real.log_nonneg hv) hγ.le), reflected_pareto_tail ha hv]
      congr 1
      rw [Real.rpow_def_of_pos hp]
      ring_nf
    · have hv'  := lt_of_not_ge hv
      have hy : ∀ᵐ y ∂paretoMeasure 1 (2 * ν / γ), y ∈ Ioi v :=
        (reflected_pareto_ge_one_ae).mono fun y => hv'.trans_le
      have hl : P ((fun p => Real.exp (γ * _)) ⁻¹' Ioi v) = 1 :=
        (measure_congr ((show ∀ᵐ p ∂P, Real.exp _ ∈ Ioi v by
          filter_upwards [brownianPath_globalMaximum_nonneg_ae hν hB] with p hp
          exact hv'.trans_le (Real.one_le_exp_iff.mpr (mul_nonneg hγ.le hp))).mono fun p hp => propext ⟨fun _ => mem_univ p, fun _ => hp⟩)).trans
           measure_univ 
      have hr  :=
        (measure_congr (hy.mono fun y hy => propext ⟨fun _ => mem_univ y, fun _ => hy⟩)).trans
           measure_univ 
      grind
  apply Measure.ext_of_Iic
  simp [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, htail]

end DOZZ.Proofs
