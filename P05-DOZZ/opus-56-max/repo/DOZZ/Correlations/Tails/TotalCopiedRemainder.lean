module

public import DOZZ.Correlations.Tails.FirstOrderSingularError
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.Correlations.Symmetry.SymmetricExtended
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.GMC.SharpMoments.ReverseJensen
import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.PrefactoredAnnularRemainder
import DOZZ.Correlations.Tails.MultiplierVariation
import DOZZ.Correlations.Tails.PinWickBound
import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
import Mathlib.Analysis.Calculus.MeanValue
public import DOZZ.Correlations.Tails.CopiedErrorMeasurability
public import DOZZ.GMC.WeightedCutoff.RadiusDecomposition
import DOZZ.GMC.SharpMoments.LimitWeightedFatou
import DOZZ.GMC.WeightedCutoff.ReferenceUniform
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit
public import DOZZ.Correlations.Tails.ProbabilityPullback
public import DOZZ.Correlations.Tails.TranslatedField

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {ρ : ℝ}
  (hρ : 0 < ρ) (A : ℝ) {g : ℝ} (hg : 0 < g)

include hX hγ hγ2 hM hρ hg

/-- Uniform envelope and weighted-mass moments give one bound before the translated
GFF/GMC model is selected. Hölder handles their possible correlation. -/
theorem uniform_correlated_improved_charge_moment (hρ1 : ρ ≤ 1) {p q : ℝ} (hpq : p.HolderConjugate q) {L : ℝ≥0∞} (hL : L < ⊤) :
    ∃ C , C < ⊤ ∧ ∀ Y N,
      IsEquatorGFF P Y → IsGMCOf P Y γ N →
      ∀ α r , |α-1/γ| ≤ A → 0 < r → r*q+g ≤ 4/γ^2 →
        r*q+g ≤ 2/γ*(Q γ-(α-1/γ)) →
        ∀ E , AEMeasurable E P →  ∫⁻ ω, E ω^(r*p) ∂P  ≤ L →
           ∫⁻ ω, (E ω*weightedGmcBallMass γ (N ω) (α-1/γ) 0 ρ)^r ∂P  ≤ C := by
  obtain ⟨D,hD,hmodels⟩ :=  show ∃ K , K < ⊤ ∧ ∀ (P' : Measure Ω) (X' : Ω → Distr) (M' : Ω → Measure ℂ), IsEquatorGFF P' X' → IsGMCOf P' X' γ M' → ∀ α t : ℝ, |α| ≤ A → 0 < t → t+g ≤ 4/γ^2 → t+g ≤ 2/γ*(Q γ-α) → weightedGmcBallMoment P' M' γ α 0 ρ t ≤ K by
      obtain ⟨K, hK, hb⟩ := weightedGmcBallMoment_uniform_center γ hX hγ hρ1 hg hγ2 hM hρ A
      refine ⟨K, hK, ?_⟩
      intro P' X' M' hX' hM' α t hα ht hbulk hins
      rw [← show weightedGmcBallMoment P M γ α _ ρ t = weightedGmcBallMoment P' M' γ α _ ρ t by
          have hw : Measurable  fun μ  => weightedGmcBallMass γ μ α (0 : ℂ) ρ  := by
            have hk : Measurable  fun x : ℂ =>  ENNReal.ofReal ‖x-(0 : ℂ)‖ ^(-γ*α)  :=
              ENNReal.continuous_rpow_const.measurable.comp
                (by fun_prop)
            have hb : MeasurableSet (Metric.ball (0 : ℂ) ρ) := Metric.isOpen_ball.measurableSet
            have hm := Measure.measurable_lintegral (hk.indicator hb)
            simpa only [lintegral_indicator hb,
              weightedGmcBallMass, ENNReal.rpow_eq_pow] using hm
          exact equatorGFF_GMC_law_transport hX hX' hM hM' hγ hγ2 (fun _ μ => weightedGmcBallMass γ μ α (0 : ℂ) ρ ^ t) (by fun_prop)]
      grind 
  refine ⟨L^(1/p)*D^(1/q),ENNReal.mul_lt_top
   (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.pos.le) hL.ne)
   (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.symm.pos.le) hD.ne),?_⟩
  intro Y N hY hN α r hα hr hbulk hins E hE hEm
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq (hE.pow_const r) ((gmc_weighted_mass_aemeasurable hY hγ hγ2 hN (α-1/γ) 0 ρ).pow_const r)
  change  ∫⁻ ω, _*_ ∂P  ≤ _ at hh
  simp only [← ENNReal.rpow_mul] at hh
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hr.le] using  hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hEm (div_nonneg zero_le_one hpq.pos.le)) (ENNReal.rpow_le_rpow (hmodels P Y N hY hN _ _ hα (mul_pos hr hpq.symm.pos) hbulk hins) (div_nonneg zero_le_one hpq.symm.pos.le)))

theorem total_copied_remainder_uniform {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) {K : Set ℂ} (hK : IsCompact K) (hz : ∀ z ∈ K, 2 ≤ ‖z‖) {Family : ℂ → Set (ℂ → ℝ)} {radius supBound derivBound lowerBound : ℝ} (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound) (hρR : ρ ≤ min radius 1) (Amax : ℝ) {R pH qH : ℝ} (hR : 0 < R) (hRbulk : R < 4/γ^2) (hpq : pH.HolderConjugate qH) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ F ∈ Family z,
      ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N →
      ∀ α r : ℝ, 0 ≤ α → α ≤ A → |α-1/γ| ≤ Amax → 0 < r → r ≤ R →
        r*qH+g ≤ 4/γ^2 → r*qH+g ≤ 2/γ*(Q γ-(α-1/γ)) →
      let E := fun q : Ω × Ω =>
        ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
          (∫⁻ x in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal
            |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x-
              F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)+
        ENNReal.ofReal (F z*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
          (∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (ρ/4),
            (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)
      AEMeasurable E (P.prod P) ∧ (∫⁻ q, E q^r ∂P.prod P) ≤ C := by
  obtain ⟨D,hD,hError⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ F ∈ Family z, ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N → ∀ α r : ℝ, |α-1/γ| ≤ Amax → 0 < r → r*qH+g ≤ 4/γ^2 → r*qH+g ≤ 2/γ*(Q γ-(α-1/γ)) → r*pH ≤ (R*pH) → (∫⁻ u : Ω × Ω, (ENNReal.ofReal (Real.exp (γ*Xc u.2 z 0-γ^2*Real.log ‖z‖)) * ∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal |copiedMultiplier z γ (Xc u.1 z 0) (Xc u.2 z 0) F x - F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N u.1)^r ∂P.prod P) ≤ C by
      let  := hX.1
      have hfst := measurePreserving_fst (μ := P) (ν := P)
      obtain ⟨L,hL,hEnv⟩ := complete_envelope_moment_uniform_compact (P := P.prod P) γ hK hFamily.2.2.1 hFamily.2.1 (mul_pos hR hpq.pos) hz
      obtain ⟨D,hD,hMass⟩ := uniform_correlated_improved_charge_moment (isEquatorGFF_measurePreserving hfst hX) hγ hγ2 (isGMCOf_measurePreserving hfst hX hM) hρ Amax hg (hρR.trans (min_le_right _ _)) hpq hL
      refine ⟨D,hD,?_⟩
      intro z hzk F hF N hN α r hα hr hbulk hins hrR
      have hzn := hz z hzk
      let A : Ω × Ω → ℝ := fun qH => Xc qH.1 z 0
      let B : Ω × Ω → ℝ := fun qH => Xc qH.2 z 0
      let C : Ω × Ω → ℝ := fun qH =>
        (derivBound+supBound*(pinCorrectionEnvelope z γ (A qH) (B qH)+4))*
          Real.exp (pinCorrectionEnvelope z γ (A qH) (B qH)+4)
      let S : Ω × Ω → ℝ := fun qH => Real.exp (γ*B qH-γ^2*Real.log ‖z‖)
      let E : Ω × Ω → ℝ≥0∞ := fun qH => ENNReal.ofReal (S qH*C qH)
      have hpin : Measurable  fun ω => Xc ω z 0  :=
        (hc.1 0).comp (measurable_id.prodMk measurable_const)
      have hA : Measurable A := hpin.comp measurable_fst
      have hD : Measurable  fun qH => pinCorrectionEnvelope z γ (A qH) (B qH)  := by
        unfold pinCorrectionEnvelope
        fun_prop
      have hpinL := offCenter_pin_law hX hc hzn
      have hAL := hpinL.comp hfst.hasLaw
      have hBL := hpinL.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
      have hY := translated_field_isEquatorGFF hX hc z
      apply le_trans (lintegral_mono fun u => ?_) (hMass _ _ (isEquatorGFF_measurePreserving hfst hY) (isGMCOf_measurePreserving hfst hY hN) α r hα hr hbulk hins E ((((hpin.comp measurable_snd).const_mul γ).sub_const _).exp.mul ((((hD.add_const 4).const_mul supBound).const_add derivBound).mul
                                                                                                                                                                                                                      (hD.add_const 4).exp)).ennreal_ofReal.aemeasurable (hEnv z hzk A B hAL.hasGaussianLaw hBL.hasGaussianLaw (by simpa using hAL.integral_eq) (by simpa using hBL.integral_eq) (by
                                                                                                                                                                                                                                                                                  simpa only [Function.comp_def, variance_id_gaussianReal, Real.coe_toNNReal _ (offCenter_pin_variance_pos z hzn).le] using hAL.variance_eq) (by
                                                                                                                                                                                                                                                                                  simpa only [Function.comp_def, variance_id_gaussianReal, Real.coe_toNNReal _ (offCenter_pin_variance_pos z hzn).le] using hBL.variance_eq)
                                                                                                                                                                                                                                                                                  _ (mul_pos hr hpq.pos) hrR))
      apply ENNReal.rpow_le_rpow _ hr.le
      simpa only [E, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc, S, Function.comp_def] using  mul_le_mul' (le_refl _) (by
          have hd : 0 ≤ derivBound := hFamily.2.2.1
          have hs : 0 ≤ supBound := hFamily.2.1
          have hD : 0 ≤ pinCorrectionEnvelope z γ ((Xc u.1 z 0) : ℝ) ((Xc u.2 z 0) : ℝ) := by
            unfold pinCorrectionEnvelope
            exact add_nonneg (mul_nonneg
              (div_nonneg (abs_nonneg _) (offCenter_pin_variance_pos z hzn).le)
              (abs_nonneg _)) (sq_nonneg _)
          exact first_order_singular_mass_le hγ.ne' (by positivity) (fun x hx => (by
              have hx := ((show ‖x‖ < ρ from by simpa only [Metric.mem_ball,dist_zero_right] using hx).le.trans hρR)
              have hx1 := hx.trans (min_le_right _ _)
              rw [show copiedMultiplier z γ ((Xc u.1 z 0) : ℝ) ((Xc u.2 z 0) : ℝ) F x - F z * Real.exp _ =
                  (F _ * Real.exp (γ * localPinCoefficient z x * (((Xc u.2 z 0) : ℝ)-((Xc u.1 z 0) : ℝ)) -
                    (γ ^ 2 + 4) * (Real.log ‖z+x‖ - Real.log ‖z‖)) - F z) *
                      Real.exp (-4 * Real.log ‖z‖) by unfold copiedMultiplier; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
                (by have hl := Real.log_nonneg (by linarith : 1 ≤ ‖z‖); nlinarith))).trans (multiplier_exponential_variation (by
                  obtain ⟨hr, _, _, _, h⟩ := hFamily
                  obtain ⟨_, _, _, hc, hd⟩ := h z hzk F hF
                  have hx' : z + x ∈ Metric.closedBall z radius := by
                    simp_all
                  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (by
                      intro w hw
                      exact (hc.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith : radius < 2 * radius) hw))) hd
                    (convex_closedBall z radius) (Metric.mem_closedBall_self hr.le) hx'
                  simp_all) ((hFamily.2.2.2.2 z hzk F hF).2.1 z).2 (by
                  have hp := offCenter_pin_potential_bound hzn hx1
                  have ht := pin_correction_exponent_bound γ ((Xc u.1 z 0) : ℝ) ((Xc u.2 z 0) : ℝ) hzn hx1
                  grind) hFamily.2.2.1 (norm_nonneg _) hx1 (by
                                                                                     unfold pinCorrectionEnvelope
                                                                                     bound))))))
  obtain ⟨L,hL,hAnn⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ f : ℝ, 0 ≤ f → f ≤ supBound → ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N → ∀ α r : ℝ, 0 ≤ α → α ≤ A → 0 < r → r ≤ R → (∫⁻ q : Ω × Ω, (ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))* ∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (ρ/4), (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)^r ∂P.prod P) ≤ C by
      let  := hX.1
      obtain ⟨D,hD,hMass⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (P' : Measure Ω) (X' : Ω → Distr) (N : Ω → Measure ℂ), IsEquatorGFF P' X' → IsGMCOf P' X' γ N → ∀ z ∈ (({0}) : Set ℂ), ∀ α r : ℝ, 0 ≤ α → α ≤ A → 0 < r → r ≤ R → ∀ F : ℂ → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ (1 : ℝ)) → (∫⁻ ω, (∫⁻ x in Metric.ball z 1 \ Metric.ball z (ρ/4), ENNReal.ofReal (F x)*(ENNReal.ofReal ‖x-z‖)^(-γ*α) ∂N ω)^r ∂P') ≤ C by
          obtain ⟨C,hC,hbound⟩ := annular_remainder_moment_uniform γ hγ hX hγ2 isCompact_singleton (ρ/4) zero_le_one hR hM A (by positivity) (by grind) hRbulk
          refine ⟨C,hC,?_⟩
          intro P' X' N hX' hN z hzk α r hα hαA hr hrR F hFm hF
          have hd : MeasurableSet (Metric.ball z 1 \ Metric.ball z (ρ/4)) :=
            Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
          rw [← equatorGFF_GMC_law_transport hX hX' hM hN hγ hγ2 (fun _ μ => (∫⁻ x in Metric.ball z 1 \ Metric.ball z (ρ/4),
          ENNReal.ofReal (F x)* ENNReal.ofReal ‖x-z‖ ^(-γ*α) ∂μ)^r) ((show Measurable _ by simpa only [lintegral_indicator hd] using  (Measure.measurable_lintegral ((show Measurable  fun x : ℂ => ENNReal.ofReal (F x)* ENNReal.ofReal ‖x-z‖ ^(-γ*α)  by fun_prop).indicator hd)).pow_const r ).comp measurable_snd)]
          exact hbound z hzk α r hα hαA hr hrR F hF)
      obtain ⟨L,hL,hPin⟩ := actual_prefactor_moment_uniform γ hc hX hK hFamily.2.1 hR hz
      refine ⟨D*L,ENNReal.mul_lt_top hD hL,?_⟩
      intro z hzk f hf hfb N hN α r hα hαA hr hrR
      let S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
        (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
      let mass : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (ρ/4),
         ENNReal.ofReal ‖x‖ ^(-γ*α) ∂N ω
      have hY := translated_field_isEquatorGFF hX hc z
      have hS : Measurable S := ((((((hc.1 0).comp (measurable_id.prodMk (measurable_const : Measurable _))).const_mul γ).sub_const _).exp).const_mul _).ennreal_ofReal
      have hk : Measurable  fun x : ℂ =>  ENNReal.ofReal ‖x‖ ^(-γ*α)  := by fun_prop
      have hd : MeasurableSet (Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (ρ/4)) :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hm :  ∫⁻ ω, mass ω^r ∂P  ≤ D := by
        simpa only [sub_zero, ENNReal.ofReal_one, one_mul] using  hMass P _ N hY hN 0 (mem_singleton 0) α r hα hαA hr hrR
                                                             _ measurable_const fun _ => ⟨zero_le_one,le_rfl⟩ 
      change  ∫⁻ q , (S q.2*mass q.1)^r ∂P.prod P  ≤ _
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,mul_comm (S _^r)]
      rw [lintegral_prod_mul ((show AEMeasurable mass P by
          simpa only [lintegral_indicator hd, Function.comp_def] using  (Measure.measurable_lintegral (hk.indicator hd)).comp_aemeasurable
                                                                    (equatorGFF_GMC_aemeasurable hY hγ hγ2 hN) ).pow_const r) (hS.aemeasurable.pow_const r)]
      bound)
  have htwo : (2 : ℝ≥0∞)^R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hR.le (by norm_num)
  refine ⟨(2 : ℝ≥0∞)^R*(D+L),ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr htwo)
    (ENNReal.add_lt_top.mpr ⟨hD,hL⟩),?_⟩
  intro z hzk F hF N hN α r hα hαA hαmax hr hrR hbulk hins
  dsimp only
  obtain ⟨hFm,hFb,_,_,_⟩ := hFamily.2.2.2.2 z hzk F hF
  have hFz : _ ∧ _ ≤ supBound := ⟨(hFb z).1,
    (le_abs_self _).trans (hFb z).2⟩
  have hE₂ := prefactored_annular_remainder_aemeasurable z γ hc hγ hX hγ2 (ρ/4) (F z) α hN
  exact ⟨(copied_error_mass_aemeasurable hX hc hγ hγ2 hN hFm α ρ).add hE₂,(lintegral_mono fun q => ennreal_rpow_add_le_uniform_order_cap hr.le hrR).trans (Eq.trans_le (by rw [lintegral_const_mul' _ _ htwo,lintegral_add_right' _ (hE₂.pow_const r)]) (mul_le_mul' le_rfl (add_le_add (hError z hzk F hF N hN α r hαmax hr hbulk hins
                                                                                                                                                                                                                                                                                                       (mul_le_mul_of_nonneg_right hrR hpq.pos.le)) (hAnn z hzk _ hFz.1 hFz.2 N hN α r hα hαA hr hrR))))⟩

end DOZZ.Proofs
