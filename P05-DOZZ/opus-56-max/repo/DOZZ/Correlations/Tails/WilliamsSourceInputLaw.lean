module

public import DOZZ.GMC.SharpMoments.SeibergMomentBound
public import DOZZ.Correlations.Tails.TranslatedPolar
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Correlations.Tails.WilliamsPolarMassLaw
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {N : ℕ} [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ) {z : Fin N → ℂ}
  (α : Fin N → ℝ) {R : ℝ} (αinf : ℝ) (Qν : Measure BrownianPath) {O : Set ℂ} (hR : 1 ≤ R)
  (hz : ∀ i, 2 * ‖z i‖ ≤ R) (hO : Metric.ball (((R + 1 : ℝ)) : ℂ) (1 / 8) ⊆ O)

include hR hz

/-- A sufficiently large retained region contains the fixed exterior disk used for negative
moments. This inclusion is uniform in the charge vector. -/
theorem exterior_ball_subset_retainedRegion {r : ℝ} (hr : 0 ≤ r) (hout : R + 2 ≤ Real.exp r) :
    Metric.ball ( (R + 1 : ℝ)  : ℂ) (1 / 8) ⊆ retainedRegion z r := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖( (R + 1 : ℝ)  : ℂ)‖ = R + 1 := by
    grind [Complex.norm_real, Real.norm_eq_abs]
  have hupper := norm_sub_norm_le x ( (R + 1 : ℝ)  : ℂ)
  have hlower := norm_sub_norm_le ( (R + 1 : ℝ)  : ℂ) x
  rw [norm_sub_rev, hc] at hlower
  rw [hc] at hupper
  refine ⟨by linarith, fun i => ?_⟩
  have hi := norm_sub_norm_le x (z i)
  have he  := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  grind

include hO

/-- The fixed-disk lower bound persists after restricting to a retained region containing that
disk. This applies to every charge vector, without a first-moment condition. -/
theorem retained_coulomb_mass_ge_exterior_ball (μ : Measure ℂ) :
    ENNReal.ofReal (2 ^ (-∑ j, |γ * α j|)) *
        ENNReal.ofReal ((R + 2) ^ (-|γ * αinf|)) *
        μ (Metric.ball  (R + 1 : ℝ)  (1 / 8)) ≤
      ∫⁻ x in O, coulombWeight γ α z αinf x ∂μ := by
  have hl := coulombMass_ge_exterior_ball (μ.restrict O) α γ z αinf hR hz
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hO, coulombMass_eq_lintegral_coulombWeight] at hl
  assumption

/-- All nonpositive real moments of a retained weighted mass are finite as soon as one fixed
exterior disk is retained. -/
theorem retained_coulomb_mass_nonpos_moment_finite {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {p : ℝ} (hp : p ≤ 0) :
     ∫⁻ ω, (∫⁻ x in O, coulombWeight γ α z αinf x ∂M ω) ^ p ∂P  < ⊤ := by
  let c := ENNReal.ofReal ((2 : ℝ) ^ (-∑ j, |γ * α j|)) *
    ENNReal.ofReal ((R + 2) ^ (-|γ * αinf|))
  let B := Metric.ball ( (R + 1 : ℝ)  : ℂ) (1 / 8)
  have hc0 : c ≠ 0 := mul_ne_zero
    (by positivity)
    (by positivity)
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ ω, (c * M ω B) ^ p ∂P := lintegral_mono fun ω =>
     ennreal_rpow_antitone_of_nonpos
       (retained_coulomb_mass_ge_exterior_ball γ α αinf hR hz hO (M ω)) hp
    _ < ⊤ := Eq.trans_lt (by
          simp_rw [ennreal_mul_rpow_of_ne_zero_ne_top hc0 hct p]
          exact lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM B
                                 Metric.isOpen_ball.measurableSet).pow_const p)) (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hc0 hct).lt_top (gmc_ball_moment_lt_top_any_center hX hγ hγ2 hM p _ (1 / 8) (by norm_num) le_rfl (lt_of_le_of_lt hp (by positivity))))

omit hR hz hO

theorem williams_reference_input_law {ν : ℝ} (hν : 0 < ν) [IsProbabilityMeasure Qν] {L : Measure (Measure ℝ)} [IsProbabilityMeasure L] (hfin : ∀ᵐ Z ∂L, ∀ a b , Z (Icc a b) < ⊤) :
    (((((brownianMaximumReferenceLaw ν).prod Qν).map
       fun v => (v.1,negativeConditionedLastExitSegment v.1 v.2) ).prod Qν).prod L).map
        (williamsMassFunctional γ) =
    ((brownianMaximumReferenceLaw ν).prod ((Qν.prod Qν).prod L)).map
      (williamsInputMassCode γ) := by
  let μ := brownianMaximumReferenceLaw ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let Raw := ((ℝ × BrownianPath) × BrownianPath) × Measure ℝ
  let R : Measure Raw := ((μ.prod Qν).prod Qν).prod L
  let mark := fun v : ℝ × BrownianPath => (v.1,negativeConditionedLastExitSegment v.1 v.2)
  have hmark : Measurable mark := measurable_fst.prodMk measurable_lastExitSegment_joint
  let H : Raw → ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ :=
    Prod.map (Prod.map mark id) id
  rw [show (((μ.prod Qν).map mark).prod Qν).prod L = R.map H by
      rw [← Measure.map_id (μ := Qν), Measure.map_prod_map _ _ hmark measurable_id,
        ← Measure.map_id (μ := L), Measure.map_prod_map _ _ (hmark.prodMap measurable_id) measurable_id]
      simp
      rfl,Measure.map_map (measurable_williamsMassFunctional γ) (by fun_prop)]
  let T (w : Raw) := (w.1.1.1,((w.1.2,w.1.1.2),w.2))
  have hT : MeasurePreserving T R _ := ((MeasurePreserving.id μ).prod
                                                            ((Measure.measurePreserving_swap (μ := Qν) (ν := Qν)).prod (MeasurePreserving.id L))).comp ((measurePreserving_prodAssoc ..).comp ((measurePreserving_prodAssoc ..).prod (MeasurePreserving.id L)))
  have he :  williamsMassFunctional γ ∘ H  =ᵐ[R]
       williamsInputMassCode γ ∘ T  := by
    filter_upwards [ (measurePreserving_snd  (ν := L)).quasiMeasurePreserving.ae hfin ] with w hw
    change williamsMassFunctional γ
      (((w.1.1.1,negativeConditionedLastExitSegment w.1.1.1 w.1.1.2),w.1.2),w.2) = _
    rw [williamsMassFunctional_lastExit γ hw]
    exact congrArg _
      (williamsCutMassCode_eq γ hw).symm
  grind [Measure.map_congr, Measure.map_map, measurable_williamsInputMassCode, hT.measurable, hT.map_eq]

theorem williams_source_input_law {α : ℝ} (hα : α < Q γ) {B : Ω → BrownianPath × BrownianPath} {Z : Ω → Measure ℝ} (hData : IsReflectionData P γ α B Z) (hQν : IsNegativeConditionedBrownianLaw (Q γ-α) Qν) :
    (((((brownianMaximumReferenceLaw (Q γ-α)).prod Qν).map
       fun v => (v.1,negativeConditionedLastExitSegment v.1 v.2) ).prod Qν).prod
        (P.map Z)).map (williamsMassFunctional γ) =
    ((brownianMaximumReferenceLaw (Q γ-α)).prod P).map
       fun q => ENNReal.ofReal (Real.exp (γ*q.1))*
        twoSidedReflectionCutMass γ q.1 B Z q.2  := by
  let  := hData.2.1.2.2.1
  let  := hQν.2.1
  let  := (Measure.isProbabilityMeasure_map_iff hData.2.1.2.2.2.1).mpr inferInstance
  let μ := brownianMaximumReferenceLaw (Q γ-α)
  let  := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα)
  let pair ω := (B ω,Z ω)
  have hp  := (aemeasurable_of_twoSidedConditioned hData.1).prodMk hData.2.1.2.2.2.1
  rw [williams_reference_input_law γ Qν (sub_pos.mpr hα) (by
      have hn (n : ℕ) : ∀ᵐ μ ∂P.map Z, μ (Icc (-n) n) < ⊤ := by
        apply (ae_map_iff hData.2.1.2.2.2.1 ?_).mpr
        · exact hData.2.1.2.2.2.2.1.mono fun ω hω => hω _ _
        · exact measurableSet_lt (Measure.measurable_coe measurableSet_Icc) measurable_const
      filter_upwards [ae_all_iff.mpr hn] with μ hμ
      intro a b
      obtain ⟨n,hn⟩ := exists_nat_ge (max |a| |b|)
      apply lt_of_le_of_lt (measure_mono ?_) (hμ n)
      grind),← show P.map pair = (Qν.prod Qν).prod _ by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
        (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1).mp hData.2.2,
        show P.map B = Qν.prod Qν by
          let  := isProbabilityMeasure_of_twoSidedConditioned hData.1
          have hl₁ := isNegativeConditionedBrownianLaw_eq _ hData.1.1.2 hQν
          have hl₂ := isNegativeConditionedBrownianLaw_eq _ hData.1.2.1.2 hQν
          have hl := (indepFun_iff_map_prod_eq_prod_map_map hData.1.1.1 hData.1.2.1.1).mp hData.1.2.2
          simp_all]]
  let pm := hp.mk pair
  rw [← show (μ.prod P).map _ = μ.prod _ by
      have heq' := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hp.ae_eq_mk
      have hlift : (fun q : _ => (q.1,pair q.2)) =ᵐ[μ.prod P]
           fun q => (q.1,pm q.2)  := heq'.mono fun q hq => Prod.ext rfl hq
      rw [Measure.map_congr hlift,Measure.map_congr hp.ae_eq_mk,
        ← Measure.map_id (μ := μ),Measure.map_prod_map _ _ measurable_id hp.measurable_mk]
      simp
      rfl,AEMeasurable.map_map_of_aemeasurable
    (measurable_williamsInputMassCode γ).aemeasurable (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [ (measurePreserving_snd  ).quasiMeasurePreserving.ae
        hData.2.1.2.2.2.2.1 ] with q hq
  exact congrArg _
    (williamsCutMassCode_eq  γ hq)

end DOZZ.Proofs
