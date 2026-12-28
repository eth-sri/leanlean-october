module

public import DOZZ.Brownian.LateralTranslation
public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Correlations.Tails.StoppedMassMeasurability
public import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.Brownian.BrownianFirstHitReversalLaw
import DOZZ.Brownian.Williams.Disintegration
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Correlations.Tails.WilliamsPolarSplit
public import DOZZ.Correlations.Tails.WilliamsSplitValue
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ) {D : Ω → BrownianPath}
  (hD : AEMeasurable D P) (hB : IsBrownianReal (fun t p => p t) (P.map D)) {Z : Ω → Measure ℝ}
  (hZ : IsLateralGMCOf P γ Z) (hInd : IndepFun D Z P) {ν : ℝ} (hν : 0 < ν)

include hD hB hZ hInd hν in
/-- Translation to the maximum retains the lateral law and independence of the entire
Brownian path. The maximum time is only AE measurable; a measurable representative is used
in the random-translation theorem `DOZZ.lateralGMC_random_translation` and then replaced by the
literal time on one event. -/
theorem maximum_shift_lateral_law :
    AEMeasurable (fun ω => (Z ω).map
      (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) P ∧
      P.map (fun ω => (Z ω).map
        (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) = P.map Z ∧
      IndepFun D (fun ω => (Z ω).map
        (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) P := by
  have ht : AEMeasurable (fun p : BrownianPath =>
      -(driftedBrownianMaximumTime ν p : ℝ)) _ :=
    (NNReal.continuous_coe.measurable.comp_aemeasurable
      (aemeasurable_driftedBrownianMaximumTime hν hB)).neg
  let T := ht.mk fun p : BrownianPath => -(driftedBrownianMaximumTime .. : ℝ)
  have hshift : (fun ω => (Z ω).map
      fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ)) =ᵐ[P]
       fun ω => (Z ω).map fun s => s + T (D ω)  := by
    filter_upwards [ae_of_ae_map hD ht.ae_eq_mk] with ω hω
    grind
  obtain ⟨hm, hlaw, hi⟩ := lateralGMC_random_translation γ hZ hD hInd T ht.measurable_mk
  exact ⟨hm.congr hshift.symm, (Measure.map_congr hshift).trans hlaw,
    hi.congr (by simp) hshift.symm⟩

/-- The measurable exponential-height times stopped reflection-mass functional. -/
def williamsMassFunctional (γ : ℝ)
    (z : ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * z.1.1.1)) *
    stoppedReflectionMassCode γ ((z.1.1.2.1, (z.1.2,z.1.1.2.2)),z.2)

theorem measurable_williamsMassFunctional :
    Measurable (williamsMassFunctional γ) := by
  apply ((measurable_fst.fst.fst.const_mul γ).exp.ennreal_ofReal).mul
  exact (measurable_stoppedReflectionMassCode γ).comp
    (by fun_prop)

/-- On the conditioned-copy model the measurable functional is exactly `exp(γ m) J_m`,
with `J_m` the last-exit truncated reflection mass `DOZZ.twoSidedReflectionCutMass`. -/
theorem williamsMassFunctional_lastExit {m : ℝ} {qplus qminus : BrownianPath} {Z : Measure ℝ} (hfin : ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    williamsMassFunctional γ
      (((m,negativeConditionedLastExitSegment m qminus),qplus),Z) =
        ENNReal.ofReal (Real.exp (γ*m)) * twoSidedReflectionCutMass γ m
          (fun _ : Unit => (qplus,qminus)) (fun _ : Unit => Z) () := by
  change ENNReal.ofReal (Real.exp (γ*m)) * stoppedReflectionMassCode γ
    ((negativeLastExitTime ..,
      (qplus,stopBrownianPath ..)),Z) = _
  grind [stoppedReflectionMassCode_eq, stopped_reflection_mass_lastExit]

include hD hB hZ hInd hν

/-- The inward polar mass has the exponential-level Williams law of its last-exit truncated
conditioned reflection mass. All integrals retain their extended-real values. -/
theorem williams_polar_mass_law {Qν : Measure BrownianPath} (hQν : IsNegativeConditionedBrownianLaw ν Qν) :
    P.map (fun ω => ∫⁻ t,  if 0 < t then ENNReal.ofReal
      (Real.exp (γ * (D ω (Real.toNNReal t) - ν * t))) else 0  ∂Z ω) =
      (((((brownianMaximumReferenceLaw ν).prod Qν).map
         fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2) ).prod Qν).prod
          (P.map Z)).map (williamsMassFunctional γ) := by
  let Y := fun ω => (Z ω).map
    fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ)
  have hY := (maximum_shift_lateral_law γ hD hB hZ hInd hν).1
  have hW := (williamsReversedMark_aemeasurable hB hν).comp_aemeasurable hD
  have hpair : AEMeasurable (fun ω => (williamsReversedMark ..,Y ω)) P :=
    hW.prodMk hY
  have heq : (fun ω => ∫⁻ t,  if 0 < t then ENNReal.ofReal
      (Real.exp (γ * (D ω (Real.toNNReal t) - ν * t))) else 0  ∂Z ω) =ᵐ[P]
       fun ω => williamsMassFunctional γ (williamsReversedMark ν (D ω),Y ω)  := by
    filter_upwards [hZ.2.2.2.2.1, lateralGMC_singleton_ae 0 hZ] with ω hfin hzero
    have hYfin a b : Y ω (Icc a b) < ⊤ := by
      have hm : Measurable  fun s : ℝ => s - (driftedBrownianMaximumTime ν (D ω) : ℝ)  := by fun_prop
      aesop
    rw [williams_polar_split γ ν hzero]
    change _ = ENNReal.ofReal (Real.exp (γ * driftedBrownianMaximum ..)) *
      stoppedReflectionMassCode γ
        ((driftedBrownianMaximumTime ..,williamsSplitPaths ..),Y ω)
    rw [stoppedReflectionMassCode_eq γ hYfin]
  rw [Measure.map_congr heq]
  change P.map ( williamsMassFunctional γ  ∘
    _) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (measurable_williamsMassFunctional γ).aemeasurable hpair]
  have hlaw : P.map (fun ω => (williamsReversedMark ν (D ω), (Z ω).map fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))) = ((((brownianMaximumReferenceLaw ν).prod Qν).map fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2)).prod Qν).prod (P.map Z) := by
      let  := hZ.2.2.1
      let Y := fun ω => (Z ω).map
        fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ)
      obtain ⟨hY, hYlaw, hDY⟩ := maximum_shift_lateral_law γ hD hB hZ hInd hν
      have hW := williamsReversedMark_aemeasurable hB hν
      have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hW.comp_aemeasurable hD) hY).mp (hDY.comp₀ hD hY hW measurable_id.aemeasurable)
      change P.map (fun ω => (williamsReversedMark .., Y ω)) =
        (P.map _).prod (P.map Y) at hmap
      rw [hmap, hYlaw, ← AEMeasurable.map_map_of_aemeasurable hW hD]
      have hlaw : (P.map D).map (fun p => (reverseMarkedSegment (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p), brownianPostMaximumPath ν p)) = (((brownianMaximumReferenceLaw ν).prod Qν).map  fun z => (z.1, negativeConditionedLastExitSegment z.1 z.2) ).prod Qν := by
          let  := hQν.2.1
          let  :=
            isProbabilityMeasure_brownianWilliamsPrefixLaw ν hν hB
          exact (((AEMeasurable.map_map_of_aemeasurable (measurable_reverseMarkedSegment.prodMap measurable_id).aemeasurable (((aemeasurable_driftedBrownianMaximum hν hB).prodMk
                                                                                                                                          (aemeasurable_brownianPreMaximumSegment hν hB)).prodMk
                                                                                                                                            (aemeasurable_brownianPostMaximumPath hν hB))).symm.trans (by rw [brownianPath_williams_joint_map ν hν hB hQν])).trans (by
             rw [← Measure.map_prod_map _ _ measurable_reverseMarkedSegment measurable_id,
               Measure.map_id])).trans (by
                  rw [show (brownianWilliamsPrefixLaw (P.map D) ν).map reverseMarkedSegment = ((brownianMaximumReferenceLaw ν).prod Qν).map  fun z => (z.1, negativeConditionedLastExitSegment z.1 z.2)  by
                      let  := hQν.2.1
                      apply Measure.ext_of_lintegral
                      intro F hF
                      rw [lintegral_map hF measurable_reverseMarkedSegment]
                      have hcomp : Measurable  fun z => F _  :=
                        hF.comp measurable_reverseMarkedSegment
                      rw [lintegral_brownianWilliamsPrefixLaw ν hcomp hB,
                        lintegral_map hF (measurable_fst.prodMk measurable_lastExitSegment_joint)]
                      have hlast : Measurable  fun z : _ =>
                          F _  :=
                        hF.comp (measurable_fst.prodMk measurable_lastExitSegment_joint)
                      rw [lintegral_prod _ hlast.aemeasurable]
                      apply lintegral_congr_ae
                      filter_upwards [ show ∀ᵐ m ∂brownianMaximumReferenceLaw ν, 0 < m by
                          unfold brownianMaximumReferenceLaw
                          rw [ae_withDensity_iff (Measurable.ennreal_ofReal ((by fun_prop : Measurable
                                                    _).ite
                                                      (by measurability) measurable_const))]
                          filter_upwards [] with m hm
                          by_contra hn
                          simp_all ] with m hm
                      simp_rw [reverse_firstHitSegment]
                      have ht : Measurable  fun u : StoppedBrownianPath => F (m,u)  :=
                        hF.comp (measurable_const.prodMk measurable_id)
                      rw [← lintegral_map ht (measurable_reversedPositiveFirstHitSegment ..),
                        (brownian_firstHit_reversal_law m hν hm hB hQν).2.2, lintegral_map ht (measurable_negativeConditionedLastExitSegment m)]])
      change (P.map D).map (williamsReversedMark ν) = _ at hlaw
      rw [hlaw]
  grind

end DOZZ.Proofs
