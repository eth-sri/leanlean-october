module

public import DOZZ.GMC.SharpMoments.MomentRange
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Distributions BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xc : Ω → ℂ → ℝ → ℝ} {γ r : ℝ} {ω : Ω}
  (hwick : Measurable (fun x : ℂ => ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))))

/-- For nonpositive charges the weighted local moment is finite below `4/γ²`. -/
theorem weightedGmcBallMoment_lt_top_of_nonpos_charge {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α : ℝ} (hα : α ≤ 0) {z : ℂ} {p : ℝ} (hp0 : 0 < p) (hp : p < 4 / γ ^ 2) :
    weightedGmcBallMoment P M γ α z r p < ⊤ := by
  set c : ℝ≥0∞ := ENNReal.rpow (ENNReal.ofReal r) (-γ * α) with hc
  exact LE.le.trans_lt (by
          apply lintegral_mono
          intro ω
          exact ENNReal.rpow_le_rpow ((show ∀ ω, weightedGmcBallMass .. ≤ c * M ω _ by
              intro ω
              exact LE.le.trans_eq (by
                      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
                      intro x hx
                      rw [Metric.mem_ball, dist_eq_norm] at hx
                      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.le) (by nlinarith)) (setLIntegral_const ..)) ω) hp0.le) (Eq.trans_lt (by
     rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg c _
      hp0.le, lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
                                         Metric.isOpen_ball.measurableSet).pow_const _)]
     rfl) (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.rpow_ne_top_of_nonneg (by nlinarith) ENNReal.ofReal_ne_top)) (gmc_bounded_moment_lt_top hX hγ hγ2 hM p hp Metric.isBounded_ball hp0.le)))

theorem regularizedGMC_withDensity_box_mass_eq_indicator_integral (i : ℚ × ℚ) {w : BoundedContinuousFunction ℂ ℝ} (hw : ∀ z, 0 ≤ w z) (hfin : IsFiniteMeasure (regularizedGMC P Xc γ r ω)) :
    (((regularizedGMC P Xc γ r ω).withDensity
       fun z => ENNReal.ofReal (w z) ) (gmcLowerBox i)).toReal =
      ∫ z, (gmcLowerBox i).indicator w z ∂regularizedGMC P Xc γ r ω := by
  let μ := regularizedGMC P Xc γ r ω
  let W (z : ℂ) := ENNReal.ofReal (w z)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWlt : ∀ᵐ z ∂μ, W z < ∞ := ae_of_all _ fun z => ENNReal.ofReal_lt_top
  have hIb : ∫ z, (gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z
      ∂_ = ((μ.withDensity W) _).toReal := integral_indicator_one (gmcLowerBox_measurableSet i)
  have hEq : ∫ z, (gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z
      ∂μ.withDensity W = ∫ z, (gmcLowerBox i).indicator w z ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hW hWlt
_]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ gmcLowerBox i
    · simp [W, Set.indicator, ENNReal.toReal_ofReal (hw z)]
    simp_all
  grind

/-- Mapping a density through a measure-preserving involution composes the density with that
involution. -/
theorem measurePreserving_involutive_map_withDensity {α : Type*} [MeasurableSpace α] (φ : α → α) (μ : Measure α) (hφ : MeasurePreserving φ μ μ) (hinv : Function.Involutive φ) {g : α → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map φ = μ.withDensity  fun x => g (φ x)  := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hφ.measurable hs, withDensity_apply _ (hs.preimage hφ.measurable),
    withDensity_apply _ hs]
  exact Eq.trans (by
          apply setLIntegral_congr_fun (hs.preimage hφ.measurable)
          intro x hx
          exact (congrArg g (hinv x)).symm) ((hφ.restrict_preimage hs).lintegral_comp (hg.comp hφ.measurable))

include hwick

/-- The regularized equator chaos is the compactifying reference measure multiplied by its Wick
factor. -/
theorem regularizedGMC_eq_reference_withDensity :
    regularizedGMC P Xc γ r ω = gmcReferenceMeasure.withDensity
       fun x  => ENNReal.ofReal
        (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))  := by
  apply Measure.ext
  intro s hs
  exact ((withDensity_apply _ hs).trans (by
     rw [show ∫⁻ x in s, ENNReal.ofReal
         _
           ∂gmcReferenceMeasure =
         ∫⁻ x in s, refWeight x * ENNReal.ofReal
           _ ∂volume by
         rw [gmcReferenceMeasure]
         exact setLIntegral_withDensity_eq_setLIntegral_mul volume
           refWeight_measurable hwick hs]
     apply setLIntegral_congr_fun hs
     intro x hx
     exact (ENNReal.ofReal_mul (by positivity)).trans (by simp [refWeight, mul_comm]))).trans (withDensity_apply _ hs).symm

/-- The finite-cutoff chaos after complex inversion is exactly the cutoff chaos formed from the
inverted circle-average profile. The field input is abstract here; the pulled-circle covariance
and admissibility estimates are separate. -/
theorem regularizedGMC_map_complexInv :
    (regularizedGMC P Xc γ r ω).map (fun x  => x⁻¹) =
      regularizedGMC P (fun ω y s => Xc ω y⁻¹ s) γ r ω := by
  let φ (x : ℂ) := x⁻¹
  let w : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P))
  rw [regularizedGMC_eq_reference_withDensity hwick,
    regularizedGMC_eq_reference_withDensity     (by
      change Measurable (w ∘ φ)
      fun_prop),
    measurePreserving_involutive_map_withDensity φ gmcReferenceMeasure ⟨by fun_prop, gmcReferenceMeasure_map_complexInv⟩ (by
      intro x
      grind) hwick]

end DOZZ.Proofs
