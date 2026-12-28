module

import DOZZ.Correlations.SeparatedTail.MixedMoment
public import DOZZ.Correlations.Tails.SourceWilliamsUniformTail
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.Correlations.Tails.ExponentialParameterTest
import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
import DOZZ.Correlations.Tails.TranslatedCanonicalWilliamsLaw
import DOZZ.Correlations.Tails.WilliamsSourceInputLaw
public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Correlations.Tails.TranslatedField
public import DOZZ.Correlations.Tails.TranslatedLateralLaw
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Tails.LocalizedCopiedLaw
public import DOZZ.Correlations.Tails.CopiedErrorMeasurability
public import DOZZ.Correlations.Tails.PrefactoredAnnularRemainder
public import DOZZ.Correlations.Tails.ParameterMassMeasurability
public import DOZZ.Correlations.Tails.ProbabilityPullback
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.Correlations.Tails.TotalCopiedRemainder
import DOZZ.Correlations.Tails.UnpinnedMeasureIdentification
import DOZZ.GMC.Construction.RootedContinuousCutoff
import DOZZ.ShiftEquations.Gluing.CoefficientAlgebra
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Statements.Brownian.IsSourceLateralProjection

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable (μ : Measure ℂ) {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  {P : Measure Ω} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {z : ℂ}
  (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (γ : ℝ) (hγ : 0 < γ) {δ : ℝ}
  (hγ2 : γ < 2) (x : ℝ) {a : ℝ} {E : Ω → ℝ≥0∞} (hx : 1 ≤ x) {χ F : ℂ → ℝ} (ha : 0 ≤ a)

include hX hc hm hγ hγ2 in
theorem canonical_leading_tail_uniform (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) {Kz : Set ℂ} (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖) {Kα : Set ℝ} (hKα : IsCompact Kα) (hα : ∀ α ∈ Kα, γ/2 < α ∧ α < Q γ) (B : ℝ → Ω → BrownianPath × BrownianPath) {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) (hData : ∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) {b R η : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (hRbulk : R < 4/γ^2) (hη : 0 < η) (ha : η < a) (r : ℝ → ℝ) (hr : ∀ α ∈ Kα, 0 < r α ∧ r α ≤ R) (hpr : ∀ α ∈ Kα, reflectionExponent γ α+η < (1-a)*r α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ f : ℝ, 0 < f → f ≤ b →
      ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N →
      ∀ x : ℝ, 1 ≤ x →
      |((P.prod P) {q | ENNReal.ofReal x <
          ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
            localSingularMass N (fun _ => 1) 0 γ α q.1}).toReal -
          oneInsertionTailCoefficient γ α z f (reflectionBarR P γ α (B α) Z)*
            x^(-reflectionExponent γ α)| ≤ C*x^(-reflectionExponent γ α-η) := by
  let  := hX.1
  obtain ⟨C,hC,hbound⟩ := source_williams_tail_uniform (P := P) (X := X) (Xc := Xc) (γ := γ) (Kz := Kz) (Kα := Kα) (B := B) (Z := Z) (b := b) (R := R) (η := η) (a := a) (r := r) hX hc hγ hη ha hγ2 hKz hz hKα hα hZ hData hb hR hRbulk hr hpr
  refine ⟨C,hC,?_⟩
  intro z hzk α hαk f hf hfb N hN x hx
  let S : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
  have hS : Measurable S := by
    fun_prop
  let μ := brownianMaximumReferenceLaw (Q γ-α)
  let  := isProbabilityMeasure_brownianMaximumReferenceLaw
    (sub_pos.mpr (hα α hαk).2)
  have hLead := (hS.comp measurable_snd).aemeasurable.mul
    ((localSingularMass_aemeasurable (P := P) (γ := γ) (M := N) (F := fun _ => 1) 0 (translated_field_isEquatorGFF (P := P) (X := X) (Xc := Xc) hX hc z) hγ hγ2 hN measurable_const α).comp_quasiMeasurePreserving (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving)
  change AEMeasurable (fun q : Ω × Ω => S q.2*localSingularMass N _ 0 γ α q.1) _ at hLead
  have hTail := congrArg (fun ν : Measure ℝ≥0∞ => ν (Ioi (ENNReal.ofReal x))) (show (P.prod P).map _ = ((brownianMaximumReferenceLaw _).prod (P.prod P)).map (fun q => (S q.2.2*twoSidedReflectionCutMass γ q.1 ((B α) : Ω → BrownianPath × BrownianPath) Z q.2.1)* ENNReal.ofReal (Real.exp (γ*q.1))) by
      have hα := (hα α hαk).2
      have hData := (hData α hαk)
      let  := hX.1
      let μ := brownianMaximumReferenceLaw (Q γ-α)
      let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα)
      have hB := aemeasurable_of_twoSidedConditioned hData.1
      have hProj := (measurePreserving_fst (μ := P) (ν := P)).comp
        (measurePreserving_snd (μ := μ) (ν := P.prod P))
      have hF  :=
        ((hS.aemeasurable.comp_quasiMeasurePreserving
    ((measurePreserving_snd (μ := P) (ν := P)).comp
    (measurePreserving_snd (μ := μ) (ν := P.prod P))).quasiMeasurePreserving).mul (by
          apply ((measurable_williamsCutMassCode γ).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
                                                           ((hB.prodMk hData.2.1.2.2.2.1).comp_quasiMeasurePreserving hProj.quasiMeasurePreserving))).congr
          filter_upwards [hProj.quasiMeasurePreserving.ae hData.2.1.2.2.2.2.1] with q hq
          exact williamsCutMassCode_eq (m := q.1) γ hq)).mul ((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable
      have hT := measurePreserving_prodAssoc μ P P
      rw [← hT.map_eq,AEMeasurable.map_map_of_aemeasurable (by
          rw [hT.map_eq]
          assumption) hT.aemeasurable]
      convert (independent_product_law (P := P) (g := (fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*q.1))*
                                                   twoSidedReflectionCutMass γ q.1 _ Z q.2)) (S := S) (localSingularMass_aemeasurable (P := P) (γ := γ) (M := N) 0 (translated_field_isEquatorGFF (P := P) (X := X) (Xc := Xc) hX hc z) hγ hγ2 hN measurable_const α) (((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable.mul
                                                                      (actual_cut_mass_joint_aemeasurable (P := P) (μ := μ) (B := ((B α) : Ω → BrownianPath × BrownianPath)) (Z := Z) γ hB hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1)) hS.aemeasurable (by
          let Qν := P.map fun ω => (((B α) : Ω → BrownianPath × BrownianPath) ω).1
          have hl := translated_canonical_williams_mass_law (P := P) (X := X) (Xc := Xc) (z := z) (γ := γ) (α := α) (N := N) (Qν := Qν) hX hc hm hcont hγ hγ2 hα hN hData.1.1.2
          dsimp only at hl
          rw [isLateralGMCOf_map_eq (P := P) (P' := P) (Z' := Z) γ (translated_lateral_isLateralGMCOf (P := P) (X := X) (Xc := Xc) (z := z) (γ := γ) (N := N) hX hc hm hcont hγ hγ2 hN) hData.2.1] at hl
          exact hl.trans (williams_source_input_law (P := P) (α := α) (B := ((B α) : Ω → BrownianPath × BrownianPath)) (Z := Z) γ Qν hα hData hData.1.1.2))) using 1
      congr 1
      funext q
      change (S q.2*twoSidedReflectionCutMass γ q.1.1 _ Z q.1.2)*
        ENNReal.ofReal _ = S q.2*
          (ENNReal.ofReal _*twoSidedReflectionCutMass γ q.1.1 _ Z q.1.2)
      ac_rfl)
  rw [Measure.map_apply_of_aemeasurable hLead measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable (by
      have hProj := (measurePreserving_fst (μ := P) (ν := P)).comp
        (measurePreserving_snd (μ := μ) (ν := P.prod P))
      have hCut : AEMeasurable (fun q  =>
          twoSidedReflectionCutMass γ q.1 ((B α) : Ω → BrownianPath × BrownianPath) Z q.2.1) (μ.prod (P.prod P)) := by
        apply ((measurable_williamsCutMassCode γ).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
                                                         (((aemeasurable_of_twoSidedConditioned (hData α hαk).1).prodMk (hData α hαk).2.1.2.2.2.1).comp_quasiMeasurePreserving hProj.quasiMeasurePreserving))).congr
        filter_upwards [hProj.quasiMeasurePreserving.ae (hData α hαk).2.1.2.2.2.2.1] with q hq
        apply williamsCutMassCode_eq <;> assumption
      fun_prop) measurableSet_Ioi] at hTail
  change (P.prod P) {q | _ < _*localSingularMass N _ 0 γ α q.1} =
    (μ.prod _) {q | _ <
      _*
        ENNReal.ofReal _} at hTail
  grind

theorem ennreal_power_tail_le_moment [IsFiniteMeasure P] (hE : AEMeasurable E P) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {C : ℝ≥0∞} (hC : C < ⊤) (hm :  ∫⁻ ω, E ω^r ∂P  ≤ C) :
    (P {ω | ENNReal.ofReal h < E ω}).toReal ≤ C.toReal*h^(-r) := by
  have hsub : {ω | ENNReal.ofReal h < E ω} ⊆
      {ω | ENNReal.ofReal (h^r) ≤ E ω^r} := by
    intro ω hω
    rw [← ENNReal.ofReal_rpow_of_pos hh]
    exact ENNReal.rpow_le_rpow hω.le hr.le
  have hp : ENNReal.ofReal (h^r) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ht := ENNReal.toReal_mono
    (ENNReal.div_ne_top hC.ne hp) (((measure_mono  hsub).trans (meas_ge_le_lintegral_div (hE.pow_const r) hp ENNReal.ofReal_ne_top)).trans (ENNReal.div_le_div_right hm _))
  simp_all [ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le _), Real.rpow_neg hh.le, div_eq_mul_inv]

theorem localized_mass_comparison (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχzero : ∀ x ∉ Metric.ball z 1, χ x = 0) (hχone : ∀ x ∈ Metric.ball z δ, χ x = 1) (w : ℂ → ℝ≥0∞) (hw : Measurable w) :
     ∫⁻ x, ENNReal.ofReal (χ x)*w x ∂μ  ≤  ∫⁻ x in Metric.ball z 1, w x ∂μ  ∧
     ∫⁻ x in Metric.ball z 1, w x ∂μ  ≤
       ∫⁻ x, ENNReal.ofReal (χ x)*w x ∂μ +
         ∫⁻ x in Metric.ball z 1 \ Metric.ball z δ, w x ∂μ  := by
  have hball := (Metric.isOpen_ball (x := z) (ε := (1 : ℝ))).measurableSet
  have hdiff := hball.diff  (Metric.isOpen_ball (x := z) (ε := δ)).measurableSet 
  constructor
  · rw [← lintegral_indicator hball]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Metric.ball z 1
    · rw [indicator_of_mem hx]
      apply mul_le_of_le_one_left' <;> simp_all
    simp_all
  · rw [← lintegral_indicator hball,← lintegral_indicator hdiff, ← lintegral_add_right _ (hw.indicator hdiff)]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Metric.ball z 1
    · rw [indicator_of_mem hx]
      by_cases hxδ : x ∈ Metric.ball z δ
      · simp_all
      simp_all
    simp_all

theorem actual_copied_localization_comparison (α n nb : ℝ) {ρ : ℝ} (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) (hFm : Measurable F) (hF : ∀ x, 0 ≤ F x) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχzero : ∀ x ∉ Metric.ball 0 ρ, χ x = 0) (hχone : ∀ x ∈ Metric.ball 0 δ, χ x = 1) :
     ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ n nb F x)*
       ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ  ≤
        ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))*
           ∫⁻ x in Metric.ball 0 1,  ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ +
         ∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
          |copiedMultiplier z γ n nb F x-F z*Real.exp (-4*Real.log ‖z‖)| *
             ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ  ∧
    ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))*
         ∫⁻ x in Metric.ball 0 1,  ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ  ≤
       ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ n nb F x)*
         ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ +
       ∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
        |copiedMultiplier z γ n nb F x-F z*Real.exp (-4*Real.log ‖z‖)| *
           ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ +
      ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))*
         ∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 δ,
           ENNReal.ofReal ‖x‖ ^(-γ*α) ∂μ  := by
  let c := F z*Real.exp (-4*Real.log ‖z‖)
  let U := copiedMultiplier z γ n nb F
  let k := fun x : ℂ =>  ENNReal.ofReal ‖x‖ ^(-γ*α)
  let u := fun x => ENNReal.ofReal (U x)*k x
  let v := fun x => ENNReal.ofReal c*k x
  let e := fun x => ENNReal.ofReal |U x-c| *k x
  have hU x : 0 ≤ U x := by
    unfold U copiedMultiplier
    bound
  have hk : Measurable k := by fun_prop
  have hpoint x (_ : x ∈ Metric.ball (0 : ℂ) ρ) : u x ≤ v x+e x ∧ v x ≤ u x+e x := by
    constructor
    · calc _ ≤ ENNReal.ofReal (c+|U x-c|)*k x := mul_le_mul'
            (ENNReal.ofReal_le_ofReal (by grind)) le_rfl
        _ = _ := by grind [ENNReal.ofReal_add, mul_nonneg, Real.exp_nonneg, add_mul]
    · calc _ ≤ ENNReal.ofReal (U x+|U x-c|)*k x := mul_le_mul'
            (ENNReal.ofReal_le_ofReal (by grind)) le_rfl
        _ = _ := by grind [ENNReal.ofReal_add, add_mul]
  have h :  ∫⁻ x, ENNReal.ofReal (χ x)*u x ∂μ  ≤  ∫⁻ x in Metric.ball (0 : ℂ) 1, v x ∂μ + ∫⁻ x in Metric.ball (0 : ℂ) ρ, e x ∂μ  ∧  ∫⁻ x in Metric.ball (0 : ℂ) 1, v x ∂μ  ≤  ∫⁻ x, ENNReal.ofReal (χ x)*u x ∂μ +  ∫⁻ x in Metric.ball (0 : ℂ) ρ, e x ∂μ +  ∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) δ, v x ∂μ  := by
      have hv : Measurable v :=  measurable_const.mul hk 
      have he : Measurable e :=  (continuous_abs.measurable.comp ((show Measurable U by
unfold U copiedMultiplier localPinCoefficient
fun_prop).sub_const c)).ennreal_ofReal.mul hk 
      have hb := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := (1 : ℝ))).measurableSet
      have hρm := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ)).measurableSet
      have hd := hb.diff  (Metric.isOpen_ball (x := (0 : ℂ)) (ε := δ)).measurableSet 
      constructor
      · rw [← lintegral_indicator hb,← lintegral_indicator hρm,← lintegral_add_left (hv.indicator hb)]
        apply lintegral_mono
        intro x
        dsimp only
        by_cases hx : x ∈ Metric.ball (0 : ℂ) ρ
        · rw [indicator_of_mem hx,indicator_of_mem (Metric.ball_subset_ball hρ1 hx)]
          exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hχ x).2)).trans (hpoint x hx).1
        simp_all
      · rw [← lintegral_indicator hb,← lintegral_indicator hρm,← lintegral_indicator hd,
          ← lintegral_add_right _ (he.indicator hρm),← lintegral_add_right _ (hv.indicator hd)]
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
        · rw [indicator_of_mem hx]
          by_cases hxδ : x ∈ Metric.ball (0 : ℂ) δ
          · have hxρ := Metric.ball_subset_ball hδρ hxδ
            simp_all
          simp_all
        simp_all
  have hlocal :  ∫⁻ x, ENNReal.ofReal (χ x)*u x ∂μ  =
       ∫⁻ x, ENNReal.ofReal (χ x*U x)*k x ∂μ  := by
    grind [ENNReal.ofReal_mul, mul_assoc]
  aesop

def localizedOriginal {Ω : Type*} (M : Ω → Measure ℂ)
    (χ F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (χ (y-z)*F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α) ∂M ω

def localizedCopy {Ω : Type*} (N : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (χ F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) (q : Ω × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
    ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x)*
      (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1

def canonicalLeading {Ω : Type*} (N : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (f : ℝ) (z : ℂ) (γ α : ℝ) (q : Ω × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
    localSingularMass N (fun _ => 1) 0 γ α q.1

def originalAnnular {Ω : Type*} (M : Ω → Measure ℂ)
    (F : ℂ → ℝ) (z : ℂ) (γ α δ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y in Metric.ball z 1 \ Metric.ball z δ,
    ENNReal.ofReal (F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α) ∂M ω

def copiedRemainder {Ω : Type*} (N : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (F : ℂ → ℝ) (z : ℂ) (γ α ρ : ℝ) (q : Ω × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
    (∫⁻ x in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal
      |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x-
        F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)+
  ENNReal.ofReal (F z*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
    (∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (ρ/4),
      (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)

theorem actual_prefactor_product (hz : 0 < ‖z‖) {f : ℝ} (n : ℝ) :
    ENNReal.ofReal (Real.exp (γ*n-γ^2*Real.log ‖z‖))*
      ENNReal.ofReal (f*Real.exp (-4*Real.log ‖z‖)) =
    ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*n-γ^2*Real.log ‖z‖)) := by
  grind [ENNReal.ofReal_mul, Real.exp_nonneg, Real.rpow_def_of_pos, mul_comm]

include hX hc hm hγ hγ2 in
theorem localized_insertion_comparison_data {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {K : Set ℂ} {Family : ℂ → Set (ℂ → ℝ)} {radius supBound derivBound lowerBound : ℝ} (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound) (hzk : z ∈ K) (hz : 2 ≤ ‖z‖) (hF : F ∈ Family z) {N : Ω → Measure ℂ} (hN : IsGMCOf P (translatedField X Xc z) γ N) {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hρR : ρ ≤ min radius 1) {χ : BoundedContinuousFunction ℂ ℝ} (hχc : HasCompactSupport χ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχs : tsupport χ ⊆ Metric.ball 0 ρ) (hχone : ∀ x ∈ Metric.closedBall 0 (ρ/4), χ x = 1) :
    P.map (localizedOriginal M χ F z γ α) =
        (P.prod P).map (localizedCopy N Xc χ F z γ α) ∧
    AEMeasurable (localizedOriginal M χ F z γ α) P ∧
    AEMeasurable (localizedCopy N Xc χ F z γ α) (P.prod P) ∧
    AEMeasurable (originalAnnular M F z γ α (ρ/4)) P ∧
    AEMeasurable (copiedRemainder N Xc F z γ α ρ) (P.prod P) ∧
    (∀ᵐ ω ∂P, localizedOriginal M χ F z γ α ω ≤ localSingularMass M F z γ α ω ∧
      localSingularMass M F z γ α ω ≤ localizedOriginal M χ F z γ α ω+
        originalAnnular M F z γ α (ρ/4) ω) ∧
     ∀ᵐ q ∂P.prod P, localizedCopy N Xc χ F z γ α q ≤
        canonicalLeading N Xc (F z) z γ α q+copiedRemainder N Xc F z γ α ρ q ∧
      canonicalLeading N Xc (F z) z γ α q ≤
        localizedCopy N Xc χ F z γ α q+copiedRemainder N Xc F z γ α ρ q  := by
  have hFm := (hFamily.2.2.2.2 z hzk F hF).1
  have hF0 (x : ℂ)  := (hFamily.2.2.2.2 z hzk F hF).2.1 x |>.1
  have hχzero (x : ℂ) (hx : x ∉ Metric.ball _ ρ)  :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hχs h)
  have hone x hx  :=
    hχone x (Metric.ball_subset_closedBall hx)
  have hρ1  := hρR.trans (min_le_right ..)
  refine ⟨?_,by
      have hk : Measurable  fun y  => ENNReal.ofReal (χ (y-z)*F y)*
         ENNReal.ofReal ‖y-z‖ ^(-γ*α)  := by fun_prop
      have h := (Measure.measurable_lintegral hk).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)
      assumption,by
      let  := hX.1
      have hfst := measurePreserving_fst (μ := P) (ν := P)
      have hY := translated_field_isEquatorGFF hX hc z
      have hY' := isEquatorGFF_measurePreserving hfst hY
      have hN' := isGMCOf_measurePreserving hfst hY hN
      have hpin := (hc.1 0).comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => z))
      let θ : Ω × Ω → ℝ × ℝ := fun q => (Xc q.1 z 0,Xc q.2 z 0)
      have hθ : Measurable θ := (hpin.comp measurable_fst).prodMk (hpin.comp measurable_snd)
      let k := fun p : (ℝ × ℝ) × ℂ => ENNReal.ofReal
        (χ p.2*copiedMultiplier z γ p.1.1 p.1.2 F p.2)*
          (ENNReal.ofReal ‖p.2‖)^(-γ*α)
      have hk : Measurable k := by
        unfold k copiedMultiplier localPinCoefficient
        fun_prop
      have hm := gmc_parameter_lintegral_aemeasurable hY' hγ hγ2 hN' hθ.aemeasurable hk
      exact ((((hpin.comp measurable_snd).const_mul γ).sub_const _).exp.ennreal_ofReal).aemeasurable.mul hm,by
      have hk : Measurable  fun y  => ENNReal.ofReal (F y)* ENNReal.ofReal ‖y-z‖ ^(-γ*α)  := by fun_prop
      have hd : MeasurableSet (Metric.ball z 1 \ Metric.ball z (ρ/4)) :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      change AEMeasurable (fun ω => ∫⁻ y in _, _ ∂_) P
      simpa only [lintegral_indicator hd,Function.comp_def] using  (Measure.measurable_lintegral (hk.indicator hd)).comp_aemeasurable
                                                           (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM) ,(copied_error_mass_aemeasurable hX hc hγ hγ2 hN hFm α ρ).add (prefactored_annular_remainder_aemeasurable z γ hc hγ hX hγ2 _ _ α hN),ae_of_all P ?_,ae_of_all _ ?_⟩
  · change P.map (fun ω => ∫⁻ y, _ ∂_) =
      (P.prod P).map fun q => _*
       _
    simpa using  localized_copied_singular_law γ z hX hc hγ hγ2 hz hM hN (by positivity) hm hFamily hzk hF hχc (fun x => (hχ x).1) (hχs.trans (Metric.ball_subset_ball hρR)) 
  · intro ω
    show (∫⁻ y, ENNReal.ofReal _*(ENNReal.ofReal _)^(-γ*α) ∂M ω) ≤ localSingularMass .. ∧ localSingularMass .. ≤ (∫⁻ y, ENNReal.ofReal _*(ENNReal.ofReal _)^(-γ*α) ∂M ω)+ (∫⁻ y in Metric.ball z 1 \ Metric.ball z _, ENNReal.ofReal _*(ENNReal.ofReal _)^(-γ*α) ∂M ω)
    let w := fun y  => ENNReal.ofReal (F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α)
    have hzero y (hy : y ∉ Metric.ball z 1) : χ (y-z) = 0 := by
      apply hχzero
      intro h
      apply hy
      simpa only [Metric.mem_ball,dist_eq_norm] using (show ‖y-z‖ < ρ by simp_all).trans_le hρ1
    have hone y (hy : y ∈ Metric.ball z ((ρ / 4) : ℝ)) : χ (y-z) = 1 := by
      simp_all [dist_eq_norm]
    have h := localized_mass_comparison (M ω) (fun y => hχ _) hzero hone w (by fun_prop)
    have hl : (∫⁻ y, ENNReal.ofReal (χ (y-z))*w y ∂M ω) =
        (∫⁻ y, ENNReal.ofReal (χ (y-z)*F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α) ∂M ω) := by
      grind [ENNReal.ofReal_mul, mul_assoc]
    have hm : localSingularMass M F z γ α ω = ∫⁻ y in Metric.ball z 1, w y ∂M ω := by
      rw [localSingularMass,← lintegral_indicator Metric.isOpen_ball.measurableSet]
      rfl
    grind
  · intro q
    simpa only [localizedCopy,canonicalLeading,copiedRemainder,show localSingularMass N (fun _ => 1) 0 γ α q.1 =
        ∫⁻ x in Metric.ball _ 1,  ENNReal.ofReal _ ^(-γ*α) ∂N q.1 by
        rw [localSingularMass,← lintegral_indicator Metric.isOpen_ball.measurableSet]
        simp only [ENNReal.ofReal_one,one_mul,sub_zero,ENNReal.rpow_eq_pow]
        rfl] using  (by
        have hz := (by positivity : 0 < ‖z‖)
        have h := actual_copied_localization_comparison (z := z) ((N q.1) : Measure ℂ) γ α ((Xc q.1 z 0) : ℝ) ((Xc q.2 z 0) : ℝ) (by linarith) hρ1 hFm hF0 hχ hχzero hone
        let S := ENNReal.ofReal (Real.exp (γ*((Xc q.2 z 0) : ℝ)-γ^2*Real.log ‖z‖))
        let c := ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))
        let I := ∫⁻ x in Metric.ball (0 : ℂ) 1,  ENNReal.ofReal ‖x‖ ^(-γ*α) ∂((N q.1) : Measure ℂ)
        have h₁ := mul_le_mul' (le_refl S) h.1
        have h₂ := mul_le_mul' (le_refl S) h.2
        rw [mul_add,← mul_assoc S c I,actual_prefactor_product γ hz _] at h₁
        rw [mul_add,mul_add,← mul_assoc S c I,← mul_assoc S c _,
          actual_prefactor_product γ hz _] at h₂
        constructor
        · exact h₁.trans (add_le_add le_rfl le_self_add)
        grind [add_assoc])

theorem ennreal_tail_domination [IsFiniteMeasure P] {A B : Ω → ℝ≥0∞} (hcomp : ∀ᵐ ω ∂P, A ω ≤ B ω+E ω) {h : ℝ} (hh : 0 ≤ h) (hhx : h ≤ x) :
    (P {ω | ENNReal.ofReal x < A ω}).toReal ≤
      (P {ω | ENNReal.ofReal (x-h) < B ω}).toReal+
        (P {ω | ENNReal.ofReal h < E ω}).toReal := by
  have hsub : {ω | ENNReal.ofReal x < A ω} ≤ᵐ[P]
      {ω | ENNReal.ofReal (x-h) < B ω} ∪ {ω | ENNReal.ofReal h < E ω} := by
    filter_upwards [hcomp] with ω hω
    intro hx
    by_cases hb : ENNReal.ofReal (x-h) < B ω
    · grind
    by_cases he : ENNReal.ofReal h < E ω
    · grind
    · have hsum : B ω+E ω ≤ ENNReal.ofReal x := by
        grind [add_le_add, ENNReal.ofReal_add, sub_add_cancel]
      grind
  have hm := (measure_mono_ae hsub).trans (measure_union_le ..)
  have ht := ENNReal.toReal_mono (by finiteness) hm
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at ht
  assumption

theorem two_space_localization_tail_sandwich {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P'] {A L : Ω → ℝ≥0∞} {B L' E' : Ω' → ℝ≥0∞} (hL : AEMeasurable L P) (hL' : AEMeasurable L' P') (hLaw : P.map L = P'.map L') (hSource : ∀ᵐ ω ∂P, L ω ≤ A ω ∧ A ω ≤ L ω+E ω) (hCopy : ∀ᵐ ω ∂P', L' ω ≤ B ω+E' ω ∧ B ω ≤ L' ω+E' ω) {h : ℝ} (hh : 0 ≤ h) (hhx : 2*h ≤ x) :
    (P' {ω | ENNReal.ofReal (x+h) < B ω}).toReal-
      (P' {ω | ENNReal.ofReal h < E' ω}).toReal ≤
        (P {ω | ENNReal.ofReal x < A ω}).toReal ∧
    (P {ω | ENNReal.ofReal x < A ω}).toReal ≤
      (P' {ω | ENNReal.ofReal (x-2*h) < B ω}).toReal+
        (P {ω | ENNReal.ofReal h < E ω}).toReal+
        (P' {ω | ENNReal.ofReal h < E' ω}).toReal := by
  have hT y : P {ω | ENNReal.ofReal y < L ω} =
      P' {ω | ENNReal.ofReal y < L' ω} := by
    have h := congrArg (fun μ  => μ (Ioi (ENNReal.ofReal y))) hLaw
    rw [Measure.map_apply_of_aemeasurable hL measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable hL' measurableSet_Ioi] at h
    assumption
  constructor
  · have hb := ennreal_tail_domination (x+h) (hCopy.mono fun _ h => h.2) hh (by linarith)
    rw [add_sub_cancel_right,← hT x] at hb
    have hm : P {ω | _ < _} ≤ P {ω | ENNReal.ofReal x < _} :=
      measure_mono_ae (hSource.mono fun ω hω hlt => hlt.trans_le hω.1)
    have ht := ENNReal.toReal_mono (by finiteness) hm
    linarith
  · have ha := ennreal_tail_domination x (hSource.mono fun _ h => h.2) hh (by linarith)
    have hb := ennreal_tail_domination (x-h) (hCopy.mono fun _ h => h.1) hh (by linarith)
    rw [hT _] at ha
    grind

include hx ha

theorem polynomial_shift_size :
    0 < x^(1-a)/4 ∧ x^(1-a)/4 ≤ x/4 ∧
       x^(1-a)/4 /x = x^(-a)/4 := by
  refine ⟨by positivity,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith)).trans_eq (Real.rpow_one x)
  grind [Real.rpow_sub, Real.rpow_one, Real.rpow_neg]

theorem polynomial_shift_relative {s : ℝ} (hs : |s| ≤ 2) :
    let h := x^(1-a)/4
    let y := (x+s*h)/x
    y ∈ Icc (1/2) (3/2) ∧ |y-1| ≤ x^(-a) := by
  have hbound : |(x+s*(x^(1-a)/4))/x-1| ≤ x^(-a)/2 := by
    rw [show |(x+s*(x^(1-a)/4))/x-1| = |s| *(x^(-a)/4) by rw [show (x+s*(x^(1-a)/4))/x-1 = s*( x^(1-a)/4 /x) by grind,abs_mul,(polynomial_shift_size x hx ha).2.2,abs_of_nonneg (div_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _) (by norm_num : (0 : ℝ) ≤ 4))]]
    have hb := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x^(-a)/4)
    linarith
  grind [Real.rpow_le_one_of_one_le_of_nonpos]

omit hx ha

theorem uniform_tail_sandwich_bound
    (T L : ℝ → ℝ) (p P η a r R c cmax E K₁ K₂ : ℝ)
    (hp : 0 ≤ p) (hpP : p ≤ P) (hη : 0 < η) (ha : η ≤ a)
    (hrR : r ≤ R) (hslack : p+η ≤ (1-a)*r)
    (hc : 0 ≤ c) (hcc : c ≤ cmax) (hE : 0 ≤ E) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hT : ∀ x , 1 ≤ x → 0 ≤ T x ∧ T x ≤ 1)
    (hL : ∀ x , 1 ≤ x → |L x-c*x^(-p)| ≤ E*x^(-p-η))
    (hSand : ∀ x , 2 ≤ x →
      let h := x^(1-a)/4
      L (x+h)-K₂*h^(-r) ≤ T x ∧ T x ≤ L (x-2*h)+(K₁+K₂)*h^(-r))
    (x : ℝ) (hx : 1 ≤ x) :
    |T x-c*x^(-p)| ≤
      ((1+cmax)*2^(P+η)+E*2^(P+η)+cmax*P*2^(P+1)+(K₁+K₂)*4^R)*x^(-p-η) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hP  := hp.trans hpP
  have hcm  := hc.trans hcc
  let Csmall := (1+cmax)*2^(P+η)
  let Cshift := E*2^(P+η)+cmax*P*2^(P+1)
  let Cerr := (K₁+K₂)*4^R
  have hCs : 0 ≤ Csmall := by positivity
  have hCl : 0 ≤ Cshift := by positivity
  have hCe : 0 ≤ Cerr := by positivity
  suffices H : |T x-c*x^(-p)| ≤ (Csmall+Cshift+Cerr)*x^(-p-η) by
    linarith
  by_cases hx2 : 2 ≤ x
  · let h := x^(1-a)/4
    have hs := hSand x hx2
    have hrate : (x^(1-a)/4)^(-r) ≤ 4^R*x^(-p-η) := by
        have hx0  := zero_lt_one.trans_le hx
        rw [show (x^(1-a)/4)^(-r) = 4^r*x^(-(1-a)*r) by
            rw [Real.div_rpow (Real.rpow_nonneg hx0.le _) (by norm_num),
              ← Real.rpow_mul hx0.le,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),div_inv_eq_mul,mul_comm]
            ring_nf]
        bound
    have hshift s (hs : |s| ≤ 2) :
        |L (x+s*h)-c*x^(-p)| ≤ Cshift*x^(-p-η) := by
      let y := (x+s*h)/x
      have hy := polynomial_shift_relative x hx (hη.le.trans ha) hs
      have hxy : x*y = x+s*h := by grind
      have hxy1 : 1 ≤ x*y := by
        have hb := mul_le_mul_of_nonneg_left hy.1.1 hx0.le
        linarith
      have hb : |L (x*y)-c*x^(-p)| ≤ (E*2^(P+η)+cmax*P*2^(P+1))*x^(-p-η) := by
          have hx0 : 0 < x := zero_lt_one.trans_le hx
          have hP : 0 ≤ P := hp.trans hpP
          have hpow (q : ℝ) : _ = _*y^q := Real.mul_rpow hx0.le (show 0 < y by grind).le
          have hsmall : x^(-p)*x^(-a) ≤ x^(-p-η) := by
            rw [← Real.rpow_add hx0]
            bound
          have hybound : y^(-p-η) ≤ 2^(P+η) := ((Real.rpow_le_rpow_of_nonpos
                                     (by norm_num) hy.1.1 (by linarith)).trans_eq (by
                                     rw [one_div,Real.inv_rpow zero_le_two,← Real.rpow_neg zero_le_two]
                                     ring_nf)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add hpP le_rfl))
          have hLeading : E*(x*y)^(-p-η) ≤  E*2^(P+η) *x^(-p-η) := by
            rw [hpow]
            have h := mul_le_mul_of_nonneg_left hybound (mul_nonneg hE (Real.rpow_nonneg hx0.le (-p-η)))
            linarith
          have hDifference : |c*(x*y)^(-p)-c*x^(-p)| ≤
               cmax*P*2^(P+1) *x^(-p-η) := by
            have h0 : 0 ≤ c*x^(-p) := mul_nonneg hc (Real.rpow_nonneg hx0.le _)
            rw [show c*(x*y)^(-p)-c*x^(-p) =  c*x^(-p) *(y^(-p)-1) by grind,abs_mul,abs_of_nonneg h0]
            calc  c*x^(-p) *|y^(-p)-1| ≤  c*x^(-p) *(P*2^(P+1)*|y-1|) :=
                  mul_le_mul_of_nonneg_left (by
                have hder (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2 : ℝ)) :
                    HasDerivWithinAt (fun t : ℝ => t^(-p)) ( -p *t^(-p-1))
                      (Icc (1/2 : ℝ) (3/2 : ℝ)) t :=
                  (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith only [ht.1])))).hasDerivWithinAt
                have hbound (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2 : ℝ)) :
                    ‖ -p *t^(-p-1)‖ ≤ P*2^(P+1) := by
                  have ht0 : 0 < t := by linarith only [ht.1]
                  have hr : t^(-p-1) ≤ 2^(P+1) := by
                    calc t^(-p-1) ≤ (1/2 : ℝ)^(-p-1) := Real.rpow_le_rpow_of_nonpos
                          (by norm_num) ht.1 (by linarith only [hp])
                      _ = (2 : ℝ)^(p+1) := by
                          rw [one_div,Real.inv_rpow zero_le_two,← Real.rpow_neg zero_le_two]
                          congr 1
                          ring
                      _ ≤ 2^(P+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add hpP le_rfl)
                  grind [Real.norm_eq_abs, abs_neg, abs_of_nonneg, Real.rpow_nonneg, mul_le_mul]
                have h := (convex_Icc (1/2 : ℝ) (3/2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
                  hder hbound (by constructor <;> norm_num : (1 : ℝ) ∈ Icc (1/2 : ℝ) (3/2 : ℝ)) hy.1
                grind [Real.one_rpow, Real.norm_eq_abs]) h0
              _ ≤  cmax*P*2^(P+1) *(x^(-p)*x^(-a)) := by
                  calc _ ≤ c*(P*2^(P+1)*(x^(-p)*x^(-a))) := (mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hy.2
                            (mul_nonneg hP (Real.rpow_nonneg zero_le_two _))) h0).trans_eq (by ring)
                    _ ≤ _ := (mul_le_mul_of_nonneg_right hcc (by positivity)).trans_eq (by ring)
              _ ≤  cmax*P*2^(P+1) *x^(-p-η) := mul_le_mul_of_nonneg_left hsmall
                  (mul_nonneg (mul_nonneg (hc.trans hcc) hP) (Real.rpow_nonneg zero_le_two _))
          grind
      grind
    have hupper := (abs_le.mp (hshift (-2) (by norm_num))).2
    have hlower := (abs_le.mp (hshift 1 (by norm_num))).1
    rw [one_mul] at hlower
    have herr₁ : K₂*h^(-r) ≤ Cerr*x^(-p-η) := by
      exact (mul_le_mul_of_nonneg_right
(le_add_of_nonneg_left hK₁) (by positivity)).trans ((mul_le_mul_of_nonneg_left hrate (by positivity)).trans_eq (by dsimp [Cerr]; ring))
    have herr₂ : (K₁+K₂)*h^(-r) ≤ Cerr*x^(-p-η) := by
      grind [mul_assoc, mul_le_mul_of_nonneg_left]
    have hsmall : 0 ≤ Csmall*x^(-p-η) := mul_nonneg hCs (by positivity)
    grind
  · have hx2' : x ≤ 2 := le_of_not_ge hx2
    have hpone  := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hp)
    have hcx : c*x^(-p) ≤ cmax := (mul_le_of_le_one_right hc hpone).trans hcc
    have hcx0 : 0 ≤ c*x^(-p) := mul_nonneg hc (by positivity)
    have hrough : |T x-c*x^(-p)| ≤ 1+cmax := by
      apply abs_le.mpr
      obtain ⟨ht0,ht1⟩ := hT x hx
      constructor <;> linarith only [ht0,ht1,hcx,hcx0,hcm]
    have hpow : (2 : ℝ)^(-(P+η)) ≤ x^(-p-η) := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hpP])).trans (Real.rpow_le_rpow_of_nonpos hx0 hx2' (by linarith only [hp,hη]))
    have hid : (2 : ℝ)^(P+η)*2^(-(P+η)) = 1 := by
      rw [← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero]
    have hmain : 1+cmax ≤ Csmall*x^(-p-η) := by
      have h := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (show 0 ≤ 1+cmax by linarith only [hcm]) (Real.rpow_nonneg zero_le_two (P+η)))
      rw [mul_assoc,hid,mul_one] at h
      exact h
    exact hrough.trans (hmain.trans (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))

theorem oneInsertion_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (Kz : Set ℂ) (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (hKα : IsCompact Kα)
    (hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧
        ∀ η , 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) →
          ∃ C , 0 ≤ C ∧
            ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x , 1 ≤ x →
              |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
                oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) *
                  Real.rpow x (-reflectionExponent γ α)| ≤
                C * Real.rpow x (-reflectionExponent γ α - η) := by
  obtain ⟨B,Z,hsource,hData⟩ := exists_source_reflection_witness γ hγ hγ2 hX hM
  have hhalf : γ/2 < Q γ := by
    unfold Q
    simp_all
  have hZ : IsLateralGMCOf P γ Z := (hData (γ/2) hhalf).2.1
  obtain ⟨Xc,hc,_⟩ := hM.2
  obtain ⟨Y,hY,hmY,hcontY,_⟩ := exists_continuous_circleAverage hX hc
  have hcontY := ae_of_all P hcontY
  refine ⟨B,Z,hsource,fun α hαk => hData α (hα α hαk).2,?_⟩
  intro η hη hceil
  simpa only [Real.rpow_eq_pow] using (by
      let  := hX.1
      rcases Kα.eq_empty_or_nonempty with he | hn
      · refine ⟨0,le_rfl,?_⟩
        grind
      obtain ⟨a,r,R,g,pH,qH,hηa,ha1,hR,hRbulk,hg,hpq,hcuts⟩ :=
        (show ∃ a : ℝ, ∃ r : ℝ → ℝ, ∃ R g pH qH : ℝ, η < a ∧ a < 1 ∧ 0 < R ∧ R < 4/γ^2 ∧ 0 < g ∧ pH.HolderConjugate qH ∧ ∀ α ∈ Kα, 0 < r α ∧ r α ≤ R ∧ reflectionExponent γ α+η < (1-a)*r α ∧ r α*qH+g ≤ oneInsertionMomentCeiling γ α by
          let p :=  reflectionExponent γ 
          let β :=  oneInsertionMomentCeiling γ 
          have hp α hαk : 0 < p α :=
            (residue_critical_order_bounds hγ (hα α hαk).1 (hα α hαk).2).1
          have hβ α (hαk : α ∈ Kα) : 0 < β α := by
            have hb : p α < β α := lt_min (lt_add_of_pos_right _ (by positivity))
              (residue_critical_order_bounds hγ (hα α hαk).1 (hα α hαk).2).2
            grind
          have hpc : Continuous p := by unfold p reflectionExponent; fun_prop
          have hβc : Continuous β := by unfold β oneInsertionMomentCeiling reflectionExponent; fun_prop
          let t := fun α => (β α-p α-η)/β α
          have hηt α (hαk : α ∈ Kα) : η < t α := by
            have hc := (lt_div_iff₀ (by grind : 0 < 1+β α)).mp (hceil α hαk)
            apply (lt_div_iff₀ (hβ α hαk)).mpr
            linarith
          obtain ⟨α₀,hα₀,hmin⟩ := hKα.exists_isMinOn hn (((hβc.continuousOn.sub hpc.continuousOn).sub continuous_const.continuousOn).div
                                                          hβc.continuousOn fun α hαk => (hβ α hαk).ne')
          obtain ⟨a,hηa,hat₀⟩ := exists_between (hηt α₀ hα₀)
          have hat α hαk : a < t α := hat₀.trans_le (hmin hαk)
          have ha1 : a < 1 := by
            have ht1 : t α₀ < 1 := (div_lt_one (hβ α₀ hα₀)).mpr (by grind)
            linarith
          have hden : 0 < 1-a := sub_pos.mpr ha1
          let low := fun α => (p α+η)/(1-a)
          have hlow α (hαk : α ∈ Kα) : 0 < low α ∧ low α < β α := by
            refine ⟨div_pos (add_pos (hp α hαk) hη) hden,?_⟩
            have ht := (lt_div_iff₀ (hβ α hαk)).mp (hat α hαk)
            apply (div_lt_iff₀ hden).mpr
            linarith
          let r := fun α => (low α+β α)/2
          have hr α (hαk : α ∈ Kα) : 0 < r α ∧ r α < β α ∧ p α+η < (1-a)*r α := by
            obtain ⟨hl0,hlβ⟩ := hlow α hαk
            have hrl : low α < r α := by grind
            refine ⟨hl0.trans hrl,by grind,?_⟩
            simpa only [mul_comm] using (div_lt_iff₀ hden).mp hrl
          have hrc : Continuous r := (hpc.add continuous_const).div_const _ |>.add hβc |>.div_const 2
          obtain ⟨αδ,hαδ,hδmin⟩ := hKα.exists_isMinOn hn (hβc.sub hrc).continuousOn
          let δ := β αδ-r αδ
          have hδ : 0 < δ := sub_pos.mpr (hr αδ hαδ).2.1
          have hδle α hαk : δ ≤ _-r α := hδmin hαk
          obtain ⟨αM,hαM,hMmax⟩ := hKα.exists_isMaxOn hn hrc.continuousOn
          let M := r αM
          have hM : 0 < M := (hr αM hαM).1
          have hrM α hαk : r α ≤ M := hMmax hαk
          let qH := 1+δ/(4*(M+1))
          let R := 4/γ^2-δ/2
          have hrR α (hαk : α ∈ Kα) : r α ≤ R := by
            have hβbulk : β α ≤ 4/_ := min_le_right _ _
            grind
          refine ⟨a,r,R,δ/4,Real.conjExponent qH,qH,hηa,ha1,(hr α₀ hα₀).1.trans_le (hrR α₀ hα₀),
            by grind,by positivity,(Real.HolderConjugate.conjExponent (lt_add_of_pos_right 1 (by positivity))).symm,?_⟩
          intro α hαk
          refine ⟨(hr α hαk).1,hrR α hαk,(hr α hαk).2.2,?_⟩
          have hsmall : r α*(δ/(4*(M+1))) ≤ δ/4 := by
            rw [← mul_div_assoc]
            apply (div_le_iff₀ (by positivity)).mpr
            rw [show  δ/4 *(4*(M+1)) = δ*(M+1) by ring]
            have hb := mul_le_mul_of_nonneg_right (hrM α hαk) hδ.le
            linarith
          grind)
      have ha0  := hη.trans hηa
      obtain ⟨αA,hαA,hAmax⟩ := hKα.exists_isMaxOn hn continuous_abs.continuousOn
      let A := |αA|
      have hA α hαk  := (le_abs_self α).trans (hAmax hαk)
      have hAmax α hαk  :=
        (show |α-1/γ| ≤ |α|+|1/γ| by
          grind).trans
            (add_le_add (hAmax hαk) le_rfl)
      let ρ := min radius 1/2
      have hρ : 0 < ρ := div_pos (lt_min hFamily.1 zero_lt_one) (by norm_num)
      have hρR : ρ ≤ min radius 1 := by grind
      obtain ⟨χ,hχc,hχ,hχs,hχone⟩ := (show ∃ χ : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (χ : ℂ → ℝ) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ tsupport (χ : ℂ → ℝ) ⊆ Metric.ball 0 ρ ∧ ∀ x ∈ Metric.closedBall (0 : ℂ) (ρ/4), χ x = 1 by
          let b : ContDiffBump (0 : ℂ) :=
            { rIn := ρ/4, rOut := ρ/2,
              rIn_pos := by positivity,
              rIn_lt_rOut := by linarith }
          let χ := BoundedContinuousFunction.ofNormedAddCommGroup (b : ℂ → ℝ)
            b.continuous 1 (fun x => by
              rw [Real.norm_eq_abs,abs_of_nonneg b.nonneg]
              exact b.le_one)
          refine ⟨χ,b.hasCompactSupport,fun x => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
          · change tsupport (b : ℂ → ℝ) ⊆ Metric.ball 0 ρ
            grind [b.tsupport_eq, Metric.closedBall_subset_ball]
          · intro x hx
            exact b.one_of_mem_closedBall hx)
      obtain ⟨E,hE,hLead⟩ := canonical_leading_tail_uniform hX hY hmY γ hγ hγ2 hcontY hKz hz hKα hα B hZ (fun α hαk => hData α (hα α hαk).2) hFamily.2.1 hR hRbulk hη hηa r (fun α hαk => ⟨(hcuts α hαk).1,(hcuts α hαk).2.1⟩) fun α hαk => (hcuts α hαk).2.2.1
      obtain ⟨D₁,hD₁,hOrig⟩ := annular_remainder_moment_uniform γ hγ hX hγ2 hKz (ρ/4) hFamily.2.1 hR hM A (by positivity) (by grind) hRbulk
      obtain ⟨D₂,hD₂,hCopy⟩ := total_copied_remainder_uniform hX hγ hγ2 hM hρ A hg hY hKz hz hFamily hρR (A+|1/γ|) hR hRbulk hpq
      refine ⟨(2+E)*2^(R+η)+E*2^(R+η)+(1+E)*R*2^(R+1)+(D₁.toReal+D₂.toReal)*4^R,by positivity,?_⟩
      intro z hzk α hαk F hF x hx
      obtain ⟨N,hN,_⟩ := (show ∃ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Y z) γ N ∧ ∀ᵐ ω ∂P, (N ω).restrict (Metric.ball 0 1) = transferredMeasure (M ω) z γ (Y ω z 0) by
          obtain ⟨-, N, -, hN⟩ := equatorGFF_circle_average_GMC_exists P
            _ (translated_field_isEquatorGFF hX hY z)
            γ hγ hγ2
          exact ⟨N, hN, by
              obtain ⟨K, hK, -, hNK⟩ := isGMCOf_restrict_admissible_version (translated_field_isEquatorGFF hX hY z) (translated_field_circleAverage hX hY z) hγ hγ2 hN Metric.isOpen_ball
              filter_upwards [hNK, unpinned_source_measure_identity hX hY (hz z hzk) hM hK]
                with ω hω hKω
              grind⟩)
      obtain ⟨hFm,hFb,hFl,_,_⟩ := hFamily.2.2.2.2 z hzk F hF
      have hFz  := hFamily.2.2.2.1.trans_le hFl
      have hα0  := (div_pos hγ (by positivity)).le.trans (hα α hαk).1.le
      obtain ⟨hr,hrR,hpr,hmargin⟩ := hcuts α hαk
      obtain ⟨hLaw,hLm,hLcm,hEm,hEcm,hSource,hCopied⟩ :=
        localized_insertion_comparison_data hX hY hmY γ hγ hγ2 hM hFamily hzk (hz z hzk) hF hN hα0 hρ hρR hχc hχ hχs hχone
      let T := fun t  => (P {ω | ENNReal.ofReal t < localSingularMass M F z γ α ω}).toReal
      let L := fun t  => ((P.prod P) {q | ENNReal.ofReal t < canonicalLeading N Y (F z) z γ α q}).toReal
      let c := oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z)
      have hL t ht : |L t-c*_| ≤ _ :=
        hLead z hzk α hαk _ hFz ((le_abs_self _).trans (hFb z).2) N hN t ht
      have hT t (_ : 1 ≤ t) : 0 ≤ T t ∧ T t ≤ 1 := by
        constructor
        · exact ENNReal.toReal_nonneg
        · change (P _).toReal ≤ 1
          exact measureReal_le_one
      have hSand t (ht : 2 ≤ t) :
          let h := t^(1-a)/4
          L (t+h)-D₂.toReal*h^(- r α ) ≤ T t ∧
          T t ≤ L (t-2*h)+(D₁.toReal+D₂.toReal)*h^(- r α ) := by
        have hsize := polynomial_shift_size t (by linarith) ha0.le
        have hs := two_space_localization_tail_sandwich t hLm hLcm hLaw hSource hCopied hsize.1.le (by linarith only [hsize.2.1,ht])
        have h₂ := ennreal_power_tail_le_moment hEcm hr hsize.1 hD₂ (hCopy z hzk F hF N hN α _ hα0 (hA α hαk) (hAmax α hαk) hr hrR (hmargin.trans (min_le_right _ _)) (by
                                    rw [← show reflectionExponent γ α+2/γ^2 = 2/γ*(Q γ-(α-1/γ)) by
                                        unfold reflectionExponent
                                        field_simp
                                        ring]
                                    exact hmargin.trans (min_le_left _ _))).2
        constructor
        · linarith only [hs.1,h₂]
        · rw [add_mul]
          linarith only [hs.2, ennreal_power_tail_le_moment hEm hr hsize.1 hD₁ (hOrig z hzk α _ hα0 (hA α hαk) hr hrR F
                                                                 fun y => ⟨(hFb y).1,(le_abs_self _).trans (hFb y).2⟩) ,h₂]
      have hb := uniform_tail_sandwich_bound T L (reflectionExponent γ α) R η a (r α) R c
        (1+E) E D₁.toReal D₂.toReal (residue_critical_order_bounds hγ (hα α hαk).1 (hα α hαk).2).1.le (by nlinarith only [hpr,hr,hrR,ha0,hη]) hη hηa.le hrR hpr.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
                                                                                                                                                                    (Real.rpow_nonneg hFz.le _)) ENNReal.toReal_nonneg) (by
          have ht := (abs_le.mp (hL 1 le_rfl)).1
          have h1 : L 1 ≤ 1 := by
            change ((P.prod P) _).toReal ≤ 1
            exact measureReal_le_one
          simp only [Real.one_rpow,mul_one] at ht
          linarith only [ht,h1]) hE
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        hT hL hSand x hx
      linarith)

end DOZZ.Proofs
