module

public import DOZZ.Brownian.LastExitDyadicMixture
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ConditionedFDDUniqueness
import Mathlib.MeasureTheory.Measure.Portmanteau
import DOZZ.Brownian.TwoSided.InverseMoments
import DOZZ.Brownian.LastExitDyadicCellSum
import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.Coupling.RationalExtension
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.Williams.Disintegration
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {ν : ℝ} (hν : 0 < ν) {P : Measure BrownianPath}
  (hP : IsNegativeConditionedBrownianLaw ν P)

include hν hP in
/-- The finite positive rational projections of any conditioned path law are the same
entrance-density measures used by the dyadic mixture. -/
theorem negativeConditionedLaw_positiveRationalProjection {n : ℕ} (hn : 0 < n) {offsets : Fin n → ℚ} (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) :
     P.map (fun p i => - p (Real.toNNReal (offsets i)) )  =
      volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n  fun i => Real.toNNReal (offsets i) )) := by
  classical
  let ts (i : Fin n) := Real.toNNReal (offsets i)
  let ds  := brownianFirstHitElapsed n ts
  have hts0 i : 0 < ts i := Real.toNNReal_pos.mpr (hoff i)
  have htsmono : StrictMono ts := by
    intro i j hij
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le,
      Real.coe_toNNReal _ (hoff j).le]
    exact_mod_cast hmono hij
  have hfd := negativeConditionedLaw_positiveFDD hP hn ts hts0 htsmono
  have hpdf x :
      brownianEntranceFinitePDF ν n ds x =
        ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
          (List.ofFn fun i =>  ts i ) (List.ofFn x))) := by
    rw [brownianEntranceFinitePDF_eq_conditionedPositiveFDDDensity ν hν n (brownianFirstHitElapsed_pos n ts hts0 htsmono) x, show brownianFirstHitTimes n ds = ts by
        cases n with
        | zero => grind
        | succ m => exact brownianFirstHitTimes_elapsed m htsmono.monotone]
    simp
  aesop

def postLastExitPositiveRationalEvals (p : BrownianPath) :
    {q : ℚ // 0 < (q : ℝ)} → ℝ := fun q =>
  -(p ⟨(q.val : ℝ), q.property.le⟩)

def postLastExitRationalEvalRect
    (I : Finset {q : ℚ // 0 < (q : ℝ)})
    (S : {q : ℚ // 0 < (q : ℝ)} → Set ℝ) : Set BrownianPath :=
  {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q}

def postLastExitRationalEvalRectangles : Set (Set BrownianPath) :=
  {A | ∃ I S, (∀ q, MeasurableSet (S q)) ∧
    A = postLastExitRationalEvalRect I S}

theorem measurable_postLastExitPositiveRationalEvals :
    Measurable postLastExitPositiveRationalEvals := by
  apply measurable_pi_iff.mpr
  intro q
  let t : ℝ≥0 := ⟨q.val, q.property.le⟩
  exact (ContinuousMap.measurable_eval t).neg

include hν hP

/-- The post-last-exit recentering preserves the full conditioned path law. This proves
`DOZZ.negativeConditioned_postLastExit_law` by equality on positive rational evaluation
rectangles. -/
theorem negativeConditioned_postLastExit_law {c : ℝ} (hc : 0 < c) :
    AEMeasurable (negativeConditionedPostLastExitPath c) P ∧
      P.map (negativeConditionedPostLastExitPath c) = P := by
  classical
  have hmap : AEMeasurable _ P := (measurable_negativeConditionedPostLastExitPath c).aemeasurable
  refine ⟨hmap, ?_⟩
  let  :=
    (Measure.isProbabilityMeasure_map_iff hmap).mpr hP.2.1
  let  := hP.2.1
  refine MeasureTheory.ext_of_generate_finite postLastExitRationalEvalRectangles
    (by
      let mRat := MeasurableSpace.generateFrom postLastExitRationalEvalRectangles
      have hcoord (q : {q : ℚ // 0 < (q : ℝ)}) : Measurable[mRat]
          (fun p : BrownianPath => postLastExitPositiveRationalEvals p q) := by
        intro s hs
        let S (r : {q : ℚ // 0 < (q : ℝ)}) := if r = q then s else Set.univ
        change MeasurableSet {p | _ ∈ s}
        rw [← show postLastExitRationalEvalRect {q} S =
            {p | postLastExitPositiveRationalEvals p q ∈ s} by
            simp [postLastExitRationalEvalRect, S]]
        exact MeasurableSpace.measurableSet_generateFrom ⟨{q}, S, by measurability, rfl⟩
      have hEval t : Measurable[mRat] (fun p  => p t) := by
        let qfun  := (Real.exists_seq_rat_strictAnti_tendsto t).choose
        have hqfun : StrictAnti qfun ∧ (∀ n, _ < (qfun n : ℝ)) ∧
            Tendsto (fun n => (qfun n : ℝ)) atTop _ :=
          (Real.exists_seq_rat_strictAnti_tendsto t).choose_spec
        let rfun : ℕ → ℝ≥0 := fun n => ⟨(qfun n),
          (lt_of_le_of_lt (by positivity) (hqfun.2.1 n)).le⟩
        have hrfunReal : Tendsto (fun n => (rfun n : ℝ)) atTop _ := hqfun.2.2
        have hlimit (p : BrownianPath) : Tendsto (fun n => p _) atTop (𝓝 (p t)) := p.continuous.continuousAt.tendsto.comp (NNReal.tendsto_coe.mp hrfunReal)
        exact measurable_of_tendsto_metrizable (by
            intro n
            have heq : (fun p  => p (rfun n)) =
                fun p => -postLastExitPositiveRationalEvals p ((fun n =>
                        ⟨qfun n, lt_of_le_of_lt (by positivity) (hqfun.2.1 n)⟩) n) := by
              funext p
              grind [postLastExitPositiveRationalEvals]
            rw [heq]
            fun_prop) (tendsto_pi_nhds.mpr hlimit)
      have hfull_le : ContinuousMap.measurableSpace ≤ mRat := by
        rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
        exact iSup_le fun t => (hEval t).comap_le
      have hRat_le : mRat ≤ ContinuousMap.measurableSpace := by
        apply MeasurableSpace.generateFrom_le
        intro A hA
        rcases hA with ⟨I, S, hS, rfl⟩
        change MeasurableSet[ContinuousMap.measurableSpace]
          {p | _}
        rw [show {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q} =
            ⋂ q, ⋂ (_ : q ∈ I), {p | postLastExitPositiveRationalEvals p q ∈ S q} by
            ext p
            simp]
        apply MeasurableSet.iInter
        intro q
        apply MeasurableSet.iInter
        intro hq
        exact (hS q).preimage
          ((measurable_pi_apply q).comp measurable_postLastExitPositiveRationalEvals)
      grind) (by
      intro A hA B hB hne
      rcases hA with ⟨I, S, hS, rfl⟩
      rcases hB with ⟨J, T, hT, rfl⟩
      let U (q : {q : ℚ // 0 < (q : ℝ)}) := (if q ∈ I then S q else Set.univ) ∩  if q ∈ J then T q else Set.univ 
      refine ⟨I ∪ J, U, ?_, ?_⟩
      · intro q
        dsimp [U]
        split_ifs <;> simp [hS, hT]
      · ext p
        simp only [postLastExitRationalEvalRect, Set.mem_ofPred_eq, Set.mem_inter_iff]
        grind) (by
      intro A hA
      rcases hA with ⟨I, S, hS, rfl⟩
      by_cases hI : I = ∅
      · simp [postLastExitRationalEvalRect, hI]
      · classical
        let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
        let qidx (i : Fin I.card) := (e i).val
        let offsets (i : Fin I.card) := (qidx i).val
        have hoff i : 0 < (offsets i : ℝ) := (qidx i).property
        have hmono : StrictMono offsets := by
          intro i j hij
          exact_mod_cast e.strictMono hij
        let rpost : BrownianPath → Fin I.card → ℝ := fun p i =>
          postLastExitPositiveRationalEvals
            (negativeConditionedPostLastExitPath c p) (qidx i)
        let rorig : BrownianPath → Fin I.card → ℝ := fun p i =>
          postLastExitPositiveRationalEvals p (qidx i)
        let  := isProbabilityMeasure_wienerPathMeasure
        let : IsFiniteMeasure wienerPathMeasure := ⟨by
          simp⟩
        let : SFinite wienerPathMeasure := by
          infer_instance
        have hpost : (P.map fun p i => -(negativeConditionedPostLastExitPath c p (Real.toNNReal (offsets i : ℝ)))) = volume.withDensity (brownianEntranceFinitePDF ν I.card (brownianFirstHitElapsed I.card fun i => Real.toNNReal (offsets i))) := by
            classical
            let := hP.2.1
            let ts (i : Fin I.card) := Real.toNNReal (offsets i)
            let ds  := brownianFirstHitElapsed I.card ts
            let M : Measure _ := volume.withDensity (brownianEntranceFinitePDF ν I.card ds)
            have hMprob : IsProbabilityMeasure M := by
              refine ⟨?_⟩
              rw [withDensity_apply _ MeasurableSet.univ]
              simpa using lintegral_brownianEntranceFinitePDF_one (Q := P) (ds := ds) ν hν I.card (brownianFirstHitElapsed_pos I.card ts (fun i => Real.toNNReal_pos.mpr (hoff i)) (by
                            intro i j hij
                            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le,
                              Real.coe_toNNReal _ (hoff j).le]
                            exact_mod_cast hmono hij)) hP
            let μ : ProbabilityMeasure _ := ⟨M, hMprob⟩
            let f : BrownianPath → _ := fun p i =>
              -(negativeConditionedPostLastExitPath c p (ts i))
            let fdyad : ℕ → _ := fun k p i =>
              dyadicPositiveLastExitRationalEvals k c p (offsets i)
            have hfdyad k : Measurable (fdyad k) := by
              apply measurable_pi_iff.mpr
              intro i
              exact (measurable_pi_apply _).comp
                (show Measurable (dyadicPositiveLastExitRationalEvals k c) by
                  apply measurable_pi_iff.mpr
                  intro r
                  exact ((measurable_pi_apply r).comp (measurable_brownianPathRationalEvals.comp ((continuous_shiftPathAddConstant c).measurable.comp
                                                                                              (((measurable_dyadicLastExitCeilingTime k).comp (measurable_negativeLastExitTime_joint.comp
                                                                                                                                                 ((measurable_const (a := c)).prodMk measurable_id))).prodMk measurable_id)))).neg)
            let μdyad (k : ℕ) := ProbabilityMeasure.map ⟨P, hP.2.1⟩
                                   (fdyad k)
            have hpoint p : Tendsto (fun k => fdyad k p) atTop (𝓝 (f p)) := by
              apply tendsto_pi_nhds.mpr
              intro i
              rw [show (fun k => fdyad k p i) =
                  fun k => -(dyadicLastExitPathApproximation k c p (ts i)) by rfl]
              exact (continuous_eval_const _).neg.continuousAt.tendsto.comp (by
                  have htime  :=
                    NNReal.tendsto_coe.mp (dyadicLastExitCeilingTime_coe_tendsto (negativeLastExitTime p c))
                  exact (continuous_shiftPathAddConstant c).continuousAt.tendsto.comp (htime.prodMk_nhds tendsto_const_nhds))
            have hpathLaw  :=
              coupling_probabilityMap_tendsto_of_ae (f := fdyad) (g := f) ⟨P, hP.2.1⟩ hfdyad (by
                apply measurable_pi_iff.mpr
                intro i
                exact ((ContinuousMap.measurable_eval _).comp
                  (measurable_negativeConditionedPostLastExitPath c)).neg) (Filter.Eventually.of_forall hpoint)
            have hprobEvent A (hA : MeasurableSet A) :
                Tendsto (fun k => μdyad k A) atTop (𝓝 (μ A)) := by
              have hpre k : fdyad k ⁻¹' A =
                  dyadicPositiveLastExitRationalEvent k c
                    {y | (fun i => y (offsets i)) ∈ A} := by
                rfl
              have hfinite k : (μdyad k : Measure _) A ≠ ∞ := measure_ne_top _ _
              exact (ENNReal.tendsto_toNNReal_iff (by simp) hfinite).2 ((ENNReal.tendsto_toReal_iff hfinite (measure_ne_top M A)).mp (by
                  have heq k :
                      ((μdyad k : Measure (Fin I.card → ℝ)) A).toReal =
                        P.real (dyadicPositiveLastExitRationalEvent k c
                          {y | (fun i => y (offsets i)) ∈ A}) := by
                    rw [show (μdyad k : Measure _) A = P (fdyad k ⁻¹' A) by
                        change (P.map _) A = _
                        simp_all, hpre]
                    rfl
                  simpa using Tendsto.congr'
                    (Filter.Eventually.of_forall fun k => (heq k).symm) (negativeConditionedDyadicLastExit_finiteProjection_tendsto_entrance (c := ⟨c, hc.le⟩) (offsets := offsets) (A := A) hP hν hc wienerPathMeasure_isBrownian hP I.card hoff hmono hA)))
            exact congrArg (fun R : ProbabilityMeasure (Fin I.card → ℝ) => (R : Measure (Fin I.card → ℝ))) (tendsto_nhds_unique hpathLaw (by
                                                                                        apply IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
      
                                                                                        · intro U hU V hV hne
                                                                                          change IsOpen U at hU
                                                                                          change IsOpen V at hV
                                                                                          exact hU.inter hV
                                                                                        · intro U hU
                                                                                          change IsOpen U at hU
                                                                                          exact hU.measurableSet
                                                                                        · intro U hU x hx
                                                                                          exact ⟨U, hU, hU.mem_nhds hx, Subset.rfl⟩
                                                                                        · intro U hU
                                                                                          change IsOpen U at hU
                                                                                          exact hprobEvent U hU.measurableSet))
        have horig := negativeConditionedLaw_positiveRationalProjection (offsets := offsets) hν hP (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)) hoff hmono
        have htime (i : Fin I.card) :
            Real.toNNReal (offsets i : ℝ) =
              (⟨((qidx i).val : ℚ), (qidx i).property.le⟩ : ℝ≥0) := by
          apply Subtype.ext
          simp [offsets, Real.coe_toNNReal _ (hoff i).le]
        have hfunpost : (fun p i =>
- negativeConditionedPostLastExitPath c p
(Real.toNNReal (offsets i : ℝ))) = rpost := by
          grind [postLastExitPositiveRationalEvals]
        have hfunorig : (fun p i =>
- p (Real.toNNReal (offsets i : ℝ))) = rorig := by
          grind [postLastExitPositiveRationalEvals]
        let A : Set (Fin I.card → ℝ) := {x | ∀ i, x i ∈ S (qidx i)}
        have hA : MeasurableSet A := by
          measurability
        have hprepost : rpost ⁻¹' A =
             negativeConditionedPostLastExitPath c  ⁻¹' postLastExitRationalEvalRect I S := by
          ext p
          simp only [Set.mem_preimage, A, rpost, postLastExitRationalEvalRect,
            Set.mem_ofPred_eq]
          constructor
          · intro hp q hq
            have hqi : qidx _ = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
            grind
          grind
        calc
          _ = P (rpost ⁻¹' A) := (Measure.map_apply (measurable_negativeConditionedPostLastExitPath c) (by
            change MeasurableSet[ContinuousMap.measurableSpace]
              {p | _}
            rw [show {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q} =
                ⋂ q, ⋂ (_ : q ∈ I), {p | postLastExitPositiveRationalEvals p q ∈ S q} by
                ext p
                simp]
            apply MeasurableSet.iInter
            intro q
            apply MeasurableSet.iInter
            intro hq
            let t : ℝ≥0 := ⟨q.val, q.property.le⟩
            exact (hS q).preimage
               (ContinuousMap.measurable_eval t).neg )).trans (by grind)
          _ = (P.map rorig) A := (Measure.map_apply (by
            apply measurable_pi_iff.mpr
            intro i
            exact ((ContinuousMap.measurable_eval _).comp
              (measurable_negativeConditionedPostLastExitPath c)).neg) hA).symm.trans (by grind)
          _ = _ := by
                rw [Measure.map_apply (by
                    apply measurable_pi_iff.mpr
                    intro i
                    exact (ContinuousMap.measurable_eval _).neg) hA, show rorig ⁻¹' A = postLastExitRationalEvalRect I S by
                    ext p
                    simp only [Set.mem_preimage, A, rorig, postLastExitRationalEvalRect,
                      Set.mem_ofPred_eq]
                    constructor
                    · intro hp q hq
                      have hqi : qidx _ = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
                      grind
                    grind]) (by simp)

end DOZZ.Proofs
