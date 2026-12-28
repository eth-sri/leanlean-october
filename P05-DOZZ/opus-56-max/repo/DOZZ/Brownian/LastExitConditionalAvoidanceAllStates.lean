module

public import DOZZ.Brownian.LateralTranslation
import DOZZ.Brownian.ReflectionJointInputLaw
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import DOZZ.Brownian.ConditionedFutureKernelMarkov
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.Brownian.LastExitReferenceKernel
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.WithDensity
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Full a.e. deterministic-time avoidance identity for arbitrary measurable events of the
recentered rational future. The endpoint equality branch is null because the one-time entrance
density is atomless. -/
theorem conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P] (hP : IsNegativeConditionedBrownianLaw ν P) {B : Measure BrownianPath} [SFinite B] (hB : IsBrownianReal (fun t p => p t) B) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (hν : 0 < ν) {c : ℝ≥0} (hc : 0 < (c : ℝ)) {C : Set (ℚ → ℝ)} (hC : MeasurableSet C) :
    ∀ᵐ p ∂P,
      P[(conditionedPositiveFutureRationalAvoidance t c).indicator
        (fun p => lastExitShiftedFutureTest c C
          (conditionedPositiveFutureRationalEvals t p)) |
        conditionedPositiveNaturalFiltration t] p =
        lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - c)).real C := by
  filter_upwards [ ae_conditionedPositiveStateAt_ne (t := t) hP ht c ,  (show ∀ᵐ p ∂P, (c : ℝ) < conditionedPositiveStateAt t p → P[(conditionedPositiveFutureRationalAvoidance t c).indicator (fun p => lastExitShiftedFutureTest (c : ℝ) C (conditionedPositiveFutureRationalEvals t p)) | conditionedPositiveNaturalFiltration t] p = lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt t p) * (brownianUpperConditionedReferenceFutureKernel B ν hν (conditionedPositiveStateAt t p - c)).real C by
      classical
      let eval  := conditionedPositiveFutureRationalEvals t
      let shift := lastExitRationalShift c
      let test  := lastExitShiftedFutureTest c C
      have hShift  := measurable_lastExitRationalShift c
      have hAvoidEq : conditionedPositiveFutureAvoidanceSequence c = brownianRationalFutureAbove (c : ℝ) := by
          ext y
          simp [conditionedPositiveFutureAvoidanceSequence, brownianRationalFutureAbove]
      filter_upwards [(show P[fun p => (conditionedPositiveFutureRationalAvoidance t c).indicator (fun p => test (conditionedPositiveFutureRationalEvals t p)) p | conditionedPositiveNaturalFiltration t] =ᵐ[P] fun p => ∫ y, (conditionedPositiveFutureAvoidanceSequence c).indicator test y ∂ conditionedPositiveEndpointFutureKernel t P (conditionedPositiveHistory t p) by
          let A  := conditionedPositiveFutureAvoidanceSequence c
          have hA : MeasurableSet A := by
            change MeasurableSet
              ({y  | _} : _)
            measurability
          have hpre : conditionedPositiveFutureRationalAvoidance t c =
               conditionedPositiveFutureRationalEvals t  ⁻¹' A := by
            ext p
            simp only [conditionedPositiveFutureRationalAvoidance, Set.mem_iInter,
              conditionedPositiveFutureAvoidanceCoordinate, Set.mem_preimage, A,
              ]
            constructor
            · intro h q hq
              grind
            · intro h q
              by_cases hq : 0 < (q : ℝ)
              · simpa [hq] using h q hq
              grind
          have hcond : P[fun p => ((A.indicator test) : (ℚ → ℝ) → ℝ) (conditionedPositiveFutureRationalEvals t p) | conditionedPositiveNaturalFiltration t] =ᵐ[P] fun p => ∫ y, ((A.indicator test) : (ℚ → ℝ) → ℝ) y ∂conditionedPositiveEndpointFutureKernel t P (conditionedPositiveHistory t p) := by
              filter_upwards [ conditionedPositiveFutureHistoryKernel_condExp_of_ae_eq_endpoint (P := P) (G := ((A.indicator test) : (ℚ → ℝ) → ℝ)) t ((show Measurable test by
                                        dsimp [test]
                                        exact (measurable_const.indicator hC).comp hShift).stronglyMeasurable.indicator hA) ((Eq.mpr (id (congrArg _ (have this := Eq.refl _; this))) (Integrable.indicator (integrable_const 1) (hC.preimage (hShift.comp (measurable_conditionedPositiveFutureRationalEvals t))))).indicator (hA.preimage (measurable_conditionedPositiveFutureRationalEvals t))) (by
                     filter_upwards [ Filter.Eventually.filter_mono
                            (P.tendsto_ae_map (measurable_conditionedPositiveHistory t).aemeasurable) (by
                         apply conditionedPositiveFutureHistoryKernel_ae_eq_endpoint_of_cylinder_rectangles
                         grind [conditionedPositiveFutureHistoryKernel_cylinder_rectangles]) ] with p hp
                     simpa [conditionedPositiveEndpointFutureKernel, Kernel.comp_deterministic_eq_comap] using hp) ] with p hp
              simpa [conditionedPositiveEndpointFutureKernel, Kernel.comp_deterministic_eq_comap] using hp
          aesop), (P.tendsto_ae_map (measurable_conditionedPositiveStateAt t).aemeasurable (show ∀ᵐ x ∂P.map (conditionedPositiveStateAt t), conditionedPositiveFutureKernel t P x = brownianUpperConditionedReferenceFutureKernel B ν hν x by
          classical
          let μx  := P.map (conditionedPositiveStateAt t)
          let κA  := conditionedPositiveFutureKernel t P
          let κR  :=
            brownianUpperConditionedReferenceFutureKernel B ν hν
          let ρ  := μx ⊗ₘ κA
          have hfst : ρ.fst = μx := by
            aesop
          let : IsFiniteMeasure ρ := ⟨by norm_num⟩
          let   : IsFiniteKernel (brownianUpperConditionedReferenceFutureKernel B ν hν) := by
              refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
              by_cases hx : 0 < x
              · let  :=
                  isProbabilityMeasure_brownianBelowConditionedLaw B ν x hν hx hB
                simp [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx]
              · rw [show brownianUpperConditionedReferenceFutureKernel B ν hν x = 0 by
                    rw [brownianUpperConditionedReferenceFutureKernel_apply, show brownianUpperConditionedRawKernel B ν hν x = 0 by
                        unfold brownianUpperConditionedRawKernel
                        ext s hs
                        rw [Kernel.withDensity_apply _ (measurable_brownianUpperConditionedRawDensity ν), show brownianUpperConditionedRawDensity ν x = 0 by
                            funext q
                            simp [brownianUpperConditionedRawDensity, hx]]
                        simp]
                    simp]
                simp
          have hcomp : ρ = μx ⊗ₘ κR := by
            grind [conditionedPositiveFutureKernel_reference_compProd]
          have hA : ρ = ρ.fst ⊗ₘ κA := by
            grind
          have hAae : ∀ᵐ x ∂μx, κA x = ρ.condKernel x := by
            simpa [hfst] using eq_condKernel_of_measure_eq_compProd κA hA
          have hRae : ∀ᵐ x ∂μx, κR x = ρ.condKernel x := by
            grind [eq_condKernel_of_measure_eq_compProd]
          filter_upwards [hAae, hRae] with x hAx hRx
          grind))] with p hp hk
      intro hcx
      let x  := conditionedPositiveStateAt t p
      have hcond' :
        P[(conditionedPositiveFutureRationalAvoidance t c).indicator
            (fun p => test (eval p)) |
            conditionedPositiveNaturalFiltration t] p =
            ∫ y, (brownianRationalFutureAbove c).indicator test y ∂
                brownianUpperConditionedReferenceFutureKernel B ν hν x := by
        have hp'' :
            P[(conditionedPositiveFutureRationalAvoidance t c).indicator
              (fun p => test (eval p)) |
              conditionedPositiveNaturalFiltration t] p =
              ∫ y, (conditionedPositiveFutureAvoidanceSequence c).indicator test y ∂
                conditionedPositiveFutureKernel t P x := by
          simpa [conditionedPositiveEndpointFutureKernel, Kernel.comp_deterministic_eq_comap] using hp
        grind
      let D  :=
        {y | y ∈ brownianRationalFutureAbove c ∧ shift y ∈ C}
      have hshiftEq y : shift y = (fun r => y r - c) := by
        rfl
      have hD : MeasurableSet D :=
        measurableSet_brownianReferenceAvoidanceAndTest c hC
      have hshift :=
        brownianUpperConditionedReferenceFutureKernel_avoidance_shift_lintegral (B := B) (ν := ν) (x := x) (G := (C.indicator fun _  => (1 : ℝ≥0∞))) c hν hB hc hcx (measurable_const.indicator hC)
      have hmass :
          (brownianUpperConditionedReferenceFutureKernel B ν hν x).real
              D =
            lastExitAvoidanceFactor ν c x *
              (brownianUpperConditionedReferenceFutureKernel B ν hν (x - c)).real C := by
        rw [measureReal_def, show (brownianUpperConditionedReferenceFutureKernel B ν hν x) D =
            ENNReal.ofReal _ *
              (brownianUpperConditionedReferenceFutureKernel B ν hν _) C by
            calc
              (brownianUpperConditionedReferenceFutureKernel B ν hν x) D = ∫⁻ y, (brownianRationalFutureAbove (c : ℝ)).indicator
                  (fun y => (C.indicator fun _ : ℚ → ℝ => (1 : ℝ≥0∞))
                    fun r => y r - (c : ℝ)) y ∂
                    brownianUpperConditionedReferenceFutureKernel B ν hν x := (lintegral_indicator_one hD).symm.trans (by
                    apply lintegral_congr
                    intro y
                    have hmemEq  :=
                      congrArg (fun z : ℚ → ℝ => z ∈ C) (hshiftEq y)
                    by_cases hy : y ∈ brownianRationalFutureAbove (c : ℝ)
                    · simp [D, hmemEq, Set.indicator_apply, hy]
                    simp [D, hy])
              _ = _ := Eq.trans (by assumption) (congrArg
           _
           (lintegral_indicator_one hC)), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (show 0 < lastExitAvoidanceFactor ν _ _ by
            have hHpos : ∀ {z : ℝ}, 0 < z → 0 < conditionedH ν z := by
              simp_all [conditionedH, ite_eq_right hν.ne']
            simp [lastExitAvoidanceFactor]
            bound).le, measureReal_def]
      have hintegral :
          (∫ y, (brownianRationalFutureAbove c).indicator
              test y ∂
                brownianUpperConditionedReferenceFutureKernel B ν hν x) =
            (brownianUpperConditionedReferenceFutureKernel B ν hν x).real D := by
        calc
          (∫ y, (brownianRationalFutureAbove c).indicator
              (fun y => (C.indicator fun _  => (1 : ℝ)) (shift y)) y ∂
                brownianUpperConditionedReferenceFutureKernel B ν hν x) =
            ∫ y, D.indicator (fun _  => (1 : ℝ)) y ∂
                brownianUpperConditionedReferenceFutureKernel B ν hν x := by
              apply integral_congr_ae
              filter_upwards [] with y
              grind [Set.indicator_apply]
          _ = _ := integral_indicator_one hD
      grind) ,  (show ∀ᵐ p ∂P, conditionedPositiveStateAt t p < (c : ℝ) → P[(conditionedPositiveFutureRationalAvoidance t c).indicator (fun p => lastExitShiftedFutureTest (c : ℝ) C (conditionedPositiveFutureRationalEvals t p)) | conditionedPositiveNaturalFiltration t] p = 0 by
      classical
      let eval : BrownianPath → (ℚ → ℝ) := conditionedPositiveFutureRationalEvals t
      let shift := lastExitRationalShift c
      let test : (ℚ → ℝ) → ℝ := lastExitShiftedFutureTest (c : ℝ) C
      let shiftedEval (p : BrownianPath) := shift (eval p)
      let avoid : Set BrownianPath := conditionedPositiveFutureRationalAvoidance t c
      let E : Set BrownianPath := {p | (c : ℝ) ≤ conditionedPositiveStateAt t p}
      let f : BrownianPath → ℝ := fun p => avoid.indicator
        (fun p => test (eval p)) p
      let g : BrownianPath → ℝ := E.indicator (fun _ => 1)
      have hshift : Measurable shift := by
        apply measurable_pi_iff.mpr
        intro r
        exact (measurable_pi_apply r).sub measurable_const
      have heval : Measurable eval := measurable_conditionedPositiveFutureRationalEvals t
      have hA : MeasurableSet (avoid ∩ shiftedEval ⁻¹' C) := (show MeasurableSet avoid by
          change MeasurableSet _
          apply MeasurableSet.iInter
          intro q
          by_cases hq : 0 < (q : ℝ)
          · simp only [conditionedPositiveFutureAvoidanceCoordinate, hq]
            measurability
          simp [conditionedPositiveFutureAvoidanceCoordinate, hq]).inter (by measurability)
      have hf_eq : f = (avoid ∩ shiftedEval ⁻¹' C).indicator (fun _ => (1 : ℝ)) := by
        funext p
        by_cases hp : p ∈ avoid
        · by_cases hq : shiftedEval p ∈ C
          · simp_all [f, test, lastExitShiftedFutureTest, shiftedEval, shift]
          simp [f, test, lastExitShiftedFutureTest, hq, shiftedEval, shift]
        simp [f, hp]
      have hEmeas : MeasurableSet E :=
        measurableSet_le measurable_const
          (by fun_prop)
      have hgInt : Integrable g P := by
        fun_prop
      have hEfil : MeasurableSet[conditionedPositiveNaturalFiltration t] E :=
        measurableSet_le measurable_const (by
          apply Measurable.of_comap_le
          change MeasurableSpace.comap (conditionedPositiveProcessValue t) inferInstance ≤
            _
          exact le_iSup_of_le t (by simp))
      have hgFil : StronglyMeasurable[conditionedPositiveNaturalFiltration t] g := by
        fun_prop
      have hfg : f ≤ᵐ[P] g := by
        apply Filter.Eventually.of_forall
        intro p
        by_cases hp : p ∈ avoid
        · have hpE : p ∈ E := by
            by_contra hnot
            let F : ℝ → ℝ := fun s => conditionedPositiveFuturePath t p
              ⟨max s 0, by positivity⟩
            have hFzero : F 0 = conditionedPositiveStateAt t p := by
              change -_ = -_
              rw [show (⟨max _ 0, le_max_right 0 0⟩ : ℝ≥0) = 0 by simp]
              exact congrArg (fun s : ℝ≥0 => -(p s)) (add_zero t)
            have hmem : (0 : ℝ) ∈ F ⁻¹' Set.Iio (c : ℝ) := by
              grind
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage ((conditionedPositiveFuturePath t p).continuous.comp (by fun_prop))).mem_nhds hmem)
            obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ by positivity)
            have hFq : F _ < _ :=
              hball (Metric.mem_ball.mpr (by
                change ‖(q : ℝ) - 0‖ < δ
                grind [Real.norm_eq_abs]))
            have heval : conditionedPositiveFutureRationalEvals t p q = F q := by
              rfl
            have hpall (r : ℚ) : 0 < (r : ℝ) → (c : ℝ) <
                conditionedPositiveFutureRationalEvals t p r := by
              intro hr
              simpa [conditionedPositiveFutureAvoidanceCoordinate, hr] using ((Set.mem_iInter.mp hp) r)
            grind
          change avoid.indicator _ p ≤
            E.indicator _ p
          by_cases hq : shiftedEval p ∈ C
          · simp_all [test, lastExitShiftedFutureTest, shiftedEval, shift]
          simp_all [test, lastExitShiftedFutureTest, shiftedEval, shift]
        · by_cases hpE : p ∈ E
          · simp [f, g, hp, hpE]
          simp [f, g, hp, hpE]
      have hcondMono := condExp_mono (m := conditionedPositiveNaturalFiltration t)
        (by
          rw [hf_eq]
          fun_prop) hgInt hfg
      have hfilLe : conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := iSup_le fun s => iSup_le fun _ => (measurable_conditionedPositiveProcessValue s).comap_le
      have hgCE := condExp_of_stronglyMeasurable (μ := P) hfilLe hgFil hgInt
      have hcondLe : P[f | conditionedPositiveNaturalFiltration t] ≤ᵐ[P] g := by
        grind
      have hfNonneg : 0 ≤ᵐ[P] f := by
        apply Filter.Eventually.of_forall
        intro p
        by_cases hp : p ∈ avoid
        · have htest0 : 0 ≤ test (eval p) := by
            by_cases hq : shiftedEval p ∈ C
            · simp [test, lastExitShiftedFutureTest, shiftedEval, shift, hq]
            simp [test, lastExitShiftedFutureTest, shiftedEval, shift, hq]
          change 0 ≤ avoid.indicator _ p
          simp_all
        simp_all
      filter_upwards [hcondLe, (condExp_nonneg (m := conditionedPositiveNaturalFiltration t)
              hfNonneg)] with p hle hnonneg
      intro hbelow
      have hg0 : g p = 0 := by simp [g, show p ∉ E by grind]
      exact le_antisymm (by linarith) hnonneg) ] with p hpneq hpabove hpbelow
  grind [lastExitAvoidanceFactor]

end DOZZ.Proofs
