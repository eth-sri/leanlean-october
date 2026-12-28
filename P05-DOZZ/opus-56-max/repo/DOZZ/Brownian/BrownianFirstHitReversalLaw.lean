module

public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Brownian.TwoSided.InverseMoments
import DOZZ.Brownian.LateralTranslation
import DOZZ.Brownian.LastExitConditionalAvoidanceAllStates
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.LastExitReferenceKernel
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.LastExitDyadicMixture
public import DOZZ.Brownian.ConditionedKernelProbability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Comap
public import DOZZ.Brownian.Williams.FirstHitReversal
public import DOZZ.Brownian.Williams.ConditionedBandFinite
public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- The one-state transition kernel after a finite past, with its literal zero density at
nonpositive past endpoints. -/
def conditionedPastStateKernel (ν dt : ℝ) (k : ℕ) :
    Kernel (Fin (k+1) → ℝ) ℝ :=
  (Kernel.const (Fin (k+1) → ℝ) (volume : Measure ℝ)).withDensity
    (fun x y => ENNReal.ofReal (max 0
      (conditionedPositiveTransitionDensity ν dt (x (Fin.last k)) y)))

variable {ν : ℝ} {α : Type*} {μ η : Measure StoppedBrownianPath} [MeasurableSpace α]
  {B P : Measure BrownianPath} [IsFiniteMeasure μ] [SFinite B]
  (hP : IsNegativeConditionedBrownianLaw ν P) (c : ℝ) [IsFiniteMeasure η] (n : ℕ)
  {ts : Fin (n+1) → ℝ} (hν : 0 < ν) {dt : ℝ} (hc : 0 < c) {x : ℝ} {k : ℕ} {xs : Fin (n+1) → ℝ}
  {U : Set ℝ} (ss : Fin (n+1) → ℝ≥0) (hU : MeasurableSet U) {I : Finset ℝ≥0} {u : ℝ≥0} {t : ℝ}
  (hx : 0 < x) (hdt : 0 < dt) {S : ℝ≥0 → Set ℝ} {A : Set (Fin (k+1) → ℝ)} (hA : MeasurableSet A)

theorem measurable_conditionedPastStateKernel_density :
    Measurable  fun z : (Fin (k+1) → ℝ) × ℝ => ENNReal.ofReal (max 0
      (conditionedPositiveTransitionDensity ν dt (z.1 (Fin.last k)) z.2))  := by
  have hp : Measurable  fun z : (Fin (k+1) → ℝ) × ℝ =>
      conditionedPositiveTransitionDensity ν dt (z.1 (Fin.last k)) z.2  := by
    have hpair : Measurable  fun z : (_ → ℝ) × ℝ =>
        (z.1 (Fin.last k), z.2)  :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    exact (measurable_conditionedPositiveTransitionDensity_pair (ν := ν) dt).comp hpair
  fun_prop

instance (ν dt : ℝ) (k : ℕ) : IsSFiniteKernel (conditionedPastStateKernel ν dt k) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  exact ENNReal.ofReal_ne_top

include hP hν in
/-- The last-exit CDF factors against every event in the deterministic-time history. -/
theorem conditionedPositiveHistory_lastExit_le_setIntegral [IsFiniteMeasure P] (hB : IsBrownianReal (fun t p => p t) B) {t c : ℝ≥0} (ht : 0 < (t : ℝ)) (hc : 0 < (c : ℝ)) (A : Set BrownianPath) (hA : MeasurableSet[conditionedPositiveNaturalFiltration t] A) :
    (∫ p in A, ({p : BrownianPath | negativeLastExitTime p (c : ℝ) ≤ t}).indicator
      (fun _ => 1) p ∂P) =
      ∫ p in A, lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) ∂P := by
  have hm : conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := iSup_le fun s => iSup_le fun _ => (measurable_conditionedPositiveProcessValue s).comap_le
  exact (setIntegral_condExp hm ((integrable_const _).indicator (measurableSet_le (measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)) measurable_const)) hA).symm.trans (setIntegral_congr_ae (by measurability)
 (((condExp_congr_ae (by
 filter_upwards [  show {p  | negativeLastExitTime p _ ≤ t} =ᵐ[P] conditionedPositiveFutureRationalAvoidance t c by
     filter_upwards [ ae_negativeConditionedLevelHitSet_nonempty_bddAbove hP hB hν hc ,  ae_negativeConditionedPath_above_after_lastExit hP hB hν hc ,  measure_eq_zero_iff_ae_notMem.mp (conditionedPositiveFutureAvoidanceTouchEvent_measure_zero hP hν hc hB ht) ] with p hp hafter hnt
     apply propext
     constructor
     · intro hL
       simp only [conditionedPositiveFutureRationalAvoidance, Set.mem_iInter]
       intro q
       by_cases hq : 0 < (q : ℝ)
       · rw [conditionedPositiveFutureAvoidanceCoordinate, dite_eq_left hq]
         simpa [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath, max_eq_left hq.le] using  hafter _ (lt_of_le_of_lt hL (lt_add_of_pos_right t hq)) 
       simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
     · intro havoid
       apply (negativeLastExitTime_le_iff_no_future_visit t c hp.2).mpr
       grind [conditionedPositiveFutureAvoidance_hit_implies_touch]  ] with p hp
 by_cases hL : negativeLastExitTime p c ≤ t
 · simp_all
 simp_all)).trans
(show ∀ᵐ p ∂P, P[(conditionedPositiveFutureRationalAvoidance t c).indicator   fun _ => (1 : ℝ)   | conditionedPositiveNaturalFiltration t] p = lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) by
      have hmass x :
          lastExitAvoidanceFactor ν c x *
            (brownianUpperConditionedReferenceFutureKernel B ν hν (x - c)).real
              Set.univ = lastExitAvoidanceFactor ν c x := by
        by_cases hcx : c < x
        · have hx  := sub_pos.mpr hcx
          have  :=
            isProbabilityMeasure_brownianBelowConditionedLaw B ν (x - c) hν hx hB
          have : IsProbabilityMeasure
              (brownianUpperConditionedReferenceFutureKernel B ν hν (x - c)) := by
            rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned
              B ν (x - c) hν hx]
            infer_instance
          simp
        simp [lastExitAvoidanceFactor, hcx]
      filter_upwards [ conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift hP hB ht hν hc MeasurableSet.univ ] with p hp
      simp_all [lastExitShiftedFutureTest])).mono
   fun p hp _ => hp))

include hν hc hdt in
/-- The scalar state kernel's avoidance integral is the explicit last-exit primitive. -/
theorem conditionedPastStateKernel_integral_avoidance {x : Fin (k+1) → ℝ} (hx : 0 < x (Fin.last k)) :
     ∫ y, lastExitAvoidanceFactor ν c y ∂conditionedPastStateKernel ν dt k x  =
      lastExitGaussianKernelCDF ν c (x (Fin.last k)) dt := by
  rw [conditionedPastStateKernel, Kernel.withDensity_apply _
     measurable_conditionedPastStateKernel_density  x, Kernel.const_apply]
  have hm : Measurable  fun y : ℝ => ENNReal.ofReal (max 0
      (conditionedPositiveTransitionDensity ν dt (x _) y))  :=
    (measurable_conditionedPastStateKernel_density (ν := ν) (dt := dt) (k := k)).comp
      (measurable_const.prodMk measurable_id)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (by simp), show  ∫ y, (ENNReal.ofReal _).toReal •
      lastExitAvoidanceFactor ν c y  =
      ∫ y, conditionedPositiveTransitionDensity ν dt _ y *
        lastExitAvoidanceFactor ν c y by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [ENNReal.toReal_ofReal (by positivity),
        max_eq_right (conditionedPositiveTransitionDensity_nonneg hν.le hdt hx y), smul_eq_mul], integral_conditionedTransition_avoidance_eq_gaussianCDF hν hx hdt hc]

/-- The explicit last-exit primitive is measurable in its starting state. -/
theorem measurable_lastExitGaussianKernelCDF_state :
    Measurable  fun x => lastExitGaussianKernelCDF ν c x dt  := by
  have htail : Measurable (brownianHeatTail dt) :=
    ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_brownianStandardHeatTail x).continuousAt).comp (continuous_id.div_const _)).measurable
  unfold lastExitGaussianKernelCDF
  fun_prop

include hν hc hdt hx in
/-- The last-exit primitive is a probability weight at every positive starting state. -/
theorem lastExitGaussianKernelCDF_bounds :
    0 ≤ lastExitGaussianKernelCDF ν c x dt ∧ lastExitGaussianKernelCDF ν c x dt ≤ 1 := by
  have hp := integrable_conditionedPositiveTransitionDensity hν.le hdt hx
  have hbound : ∀ᵐ y ∂volume, ‖lastExitAvoidanceFactor ν c y‖ ≤ 1 := by
    filter_upwards [] with y
    grind [lastExitAvoidanceFactor_bounds, Real.norm_eq_abs]
  rw [← integral_conditionedTransition_avoidance_eq_gaussianCDF hν hx hdt hc]
  exact ⟨integral_nonneg fun y => mul_nonneg
     (conditionedPositiveTransitionDensity_nonneg hν.le hdt hx y)
     (lastExitAvoidanceFactor_bounds  hν hc).1, (integral_mono (hp.mul_bdd (measurable_lastExitAvoidanceFactor ν c).aestronglyMeasurable hbound) hp fun y => mul_le_of_le_one_right
          (conditionedPositiveTransitionDensity_nonneg hν.le hdt hx y)
          (lastExitAvoidanceFactor_bounds  hν hc).2).trans_eq (conditionedPositiveTransitionDensity_integral_eq_one hν.le hdt hx)⟩

include hP hν hA

/-- A finite past cylinder and a last-exit CDF event have the explicit final-transition CDF. -/
theorem negativeConditionedLaw_finitePast_lastExit_CDF (hB : IsBrownianReal (fun t p => p t) B) {c : ℝ≥0} (hc : 0 < (c : ℝ)) {ss : Fin (k+1) → ℝ≥0} (hs : ∀ i, 0 < (ss i : ℝ)) (hmono : StrictMono ss) (hu : ss (Fin.last k) < u) :
    P.real {p  | (fun i => -(p (ss i))) ∈ A ∧
      negativeLastExitTime p c ≤ u} =
      ∫ x in A, lastExitGaussianKernelCDF ν c (x (Fin.last k))
        (u-(ss (Fin.last k)))
        ∂volume.withDensity
          (conditionedPositiveFDDVectorDensity ν (fun i => (ss i))) := by
  let  := hP.2.1
  let evalPast : BrownianPath →  Fin (k+1) → ℝ  := fun p i => - p (ss i) 
  let evalPair : BrownianPath → (Fin (k+1) → ℝ) × ℝ := fun p => (evalPast p, - p u )
  let μ  := volume.withDensity
    (conditionedPositiveFDDVectorDensity ν fun i =>  ss i )
  let κ := conditionedPastStateKernel ν (u- ss (Fin.last k) ) k
  let U  := evalPast ⁻¹' A
  let E  := {p | negativeLastExitTime p c ≤ u}
  let F  :=
    (Prod.fst ⁻¹' A).indicator fun z => lastExitAvoidanceFactor ν c z.2
  have hmPast : Measurable evalPast :=
    measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg
  have hmPair : Measurable evalPair := hmPast.prodMk (ContinuousMap.measurable_eval u).neg
  have hmF : Measurable F :=
    ((measurable_lastExitAvoidanceFactor ..).comp measurable_snd).indicator
      (hA.preimage measurable_fst)
  have hj : P.map evalPair = μ ⊗ₘ κ :=
    by
      let future : Fin 1 → ℝ≥0 := fun _ => u
      let κ : Kernel (Fin (k+1) → ℝ) (Fin 1 → ℝ) :=
        (Kernel.const (Fin (k+1) → ℝ) volume).withDensity
          (conditionedPositiveFutureVectorDensity ν (fun i => (ss i : ℝ)) (fun _ => (u : ℝ)))
      have hκmeas := measurable_conditionedPositiveFutureVectorDensity (ν := ν) (fun i => (ss i : ℝ)) (fun _ : Fin 1 => (u : ℝ))
      have : IsSFiniteKernel κ := by
        apply Kernel.IsSFiniteKernel.withDensity
        intro x y
        exact ENNReal.ofReal_ne_top
      have hj := negativeConditionedLaw_finitePastFuture_compProd hP hs (fun _ => ((hs _).trans (NNReal.coe_lt_coe.mpr hu))) (strictMono_finAppend_of_cross _ hmono (Subsingleton.strictMono future) (fun i _ => (hmono.monotone (Fin.le_last i)).trans_lt hu))
      let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique fun _ => ℝ
      have hm : Measurable (fun p : BrownianPath =>
          ((fun i => -(p (ss i))), (fun _ : Fin 1 => -(p u)))) :=
        (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).neg).prodMk
          (measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg)
      have ht : Measurable (Prod.map (id : (Fin (k+1) → ℝ) → _) e) :=
        measurable_id.prodMap e.measurable
      calc
        _ = (P.map fun p  =>
           ((fun i => -(p (ss i))), (fun _  => -(p u)))).map (Prod.map id e) := by
          rw [Measure.map_map ht hm]
          rfl
        _ = ((volume.withDensity
            (conditionedPositiveFDDVectorDensity ν fun i => (ss i))) ⊗ₘ κ).map
            (Prod.map id e) := by grind
        _ = _ := by rw [← Measure.compProd_map e.measurable, show κ.map e =
          conditionedPastStateKernel ν ((u : ℝ)-(ss (Fin.last k) : ℝ)) k by
                        ext x : 1
                        have hslice : Measurable (conditionedPositiveFutureVectorDensity ν
                            (fun i => (ss i : ℝ)) _ x) :=
                          hκmeas.comp (measurable_const.prodMk measurable_id)
                        rw [Kernel.map_apply _ e.measurable, Kernel.withDensity_apply _ hκmeas x,
                          Kernel.const_apply, map_withDensity_of_measurePreserving_equiv e (volume_preserving_piUnique _) hslice, conditionedPastStateKernel, Kernel.withDensity_apply _
                          (measurable_conditionedPastStateKernel_density) x, Kernel.const_apply]
                        congr 1
                        funext y
                        simp [conditionedPositiveFutureVectorDensity, conditionedPositiveTimeChainDensity, e]]
  have hFint : Integrable F (P.map evalPair) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hmF.aestronglyMeasurable
    filter_upwards [] with z
    by_cases hz : z.1 ∈ A
    · grind [lastExitAvoidanceFactor_bounds, Set.indicator_of_mem, Real.norm_eq_abs]
    simp [F, hz]
  rw [hj] at hFint
  have hpastLaw : P.map evalPast = μ :=
    negativeConditionedLaw_positiveFDD hP (by omega) ss hs hmono
  calc
    _ = ∫ x in A, ∫ y, lastExitAvoidanceFactor ν c y ∂κ x ∂μ := ((show  ∫ p in U, E.indicator (fun _ => (1 : ℝ)) p ∂P  =
P.real {p  | evalPast p ∈ A ∧ negativeLastExitTime p c ≤ u} by
rw [setIntegral_indicator (measurableSet_le
(measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id))
measurable_const : MeasurableSet E), setIntegral_const, smul_eq_mul, mul_one]
rfl).symm.trans ((conditionedPositiveHistory_lastExit_le_setIntegral hP hν hB ((hs (Fin.last k)).trans (NNReal.coe_lt_coe.mpr hu)) hc U (by
                  let  := conditionedPositiveNaturalFiltration u
                  have hmeval : Measurable evalPast := by
                    apply measurable_pi_iff.mpr
                    intro i
                    change Measurable[conditionedPositiveNaturalFiltration u]
                      (conditionedPositiveProcessValue _)
                    apply Measurable.of_comap_le
                    exact le_iSup_of_le _ (le_iSup_of_le ((hmono.monotone (Fin.le_last i)).trans hu.le) le_rfl)
                  measurability)).trans (by
rw [← hj, integral_map hmPair.aemeasurable hmF.aestronglyMeasurable,
← integral_indicator (hA.preimage hmPast)]
rfl))).trans ((Measure.integral_compProd hFint).trans (by
rw [← integral_indicator hA]
apply integral_congr_ae
filter_upwards [] with x
by_cases hxA : x ∈ A <;> simp [F, hxA]))
    _ = _ := by
      apply setIntegral_congr_ae hA
      filter_upwards [ by
          rw [← hpastLaw]
          exact (ae_map_iff hmPast.aemeasurable
            (measurableSet_lt measurable_const (measurable_pi_apply _))).2
              (conditionedPositiveStateAt_pos_ae _ hP (hs (Fin.last k))) ] with x hx _
      apply conditionedPastStateKernel_integral_avoidance <;> simp_all

/-- The joint finite-past and last-exit lifetime law on every interval beyond the last observation.
The final factor is the boundary density from Lemma `lem:last-density`. -/
theorem negativeConditionedLaw_finitePast_lastExit_Ioc (hB : IsBrownianReal (fun t p => p t) B) (c : ℝ≥0) (hc : 0 < (c : ℝ)) {ss : Fin (k+1) → ℝ≥0} (hs : ∀ i, 0 < (ss i : ℝ)) (hmono : StrictMono ss) {v : ℝ≥0} (hu : ss (Fin.last k) < u) (huv : u ≤ v) :
    P.real {p  | (fun i => -(p (ss i))) ∈ A ∧
      negativeLastExitTime p c ∈ Ioc u v} =
      ∫ x in A, ∫ t in Ioc (u : ℝ) v,
        conditionedPositiveTransitionDensity ν (t-(ss (Fin.last k)))
          (x (Fin.last k)) c * ν / conditionedH ν c
        ∂volume
        ∂volume.withDensity
          (conditionedPositiveFDDVectorDensity ν (fun i => (ss i))) := by
  let  := hP.2.1
  let evalPast : BrownianPath → (Fin (k+1) → ℝ) := fun p i => -(p (ss i))
  let μ : Measure (Fin (k+1) → ℝ) := volume.withDensity
    (conditionedPositiveFDDVectorDensity ν fun i => (ss i : ℝ))
  let E : ℝ≥0 → Set BrownianPath := fun w =>
    {p | evalPast p ∈ A ∧ negativeLastExitTime p (c : ℝ) ≤ w}
  have hmPast : Measurable evalPast :=
    measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg
  have hE w : MeasurableSet (E w) :=
    (hA.preimage hmPast).inter ((measurableSet_Iic (a := w)).preimage (measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)))
  have hpastLaw : P.map evalPast = μ :=
    negativeConditionedLaw_positiveFDD hP (by omega) ss hs hmono
  have : IsProbabilityMeasure μ := by
    rw [← hpastLaw]
    infer_instance
  have hxpos : ∀ᵐ x ∂μ, 0 < x (Fin.last k) := by
    rw [← hpastLaw]
    exact (ae_map_iff hmPast.aemeasurable
      (measurableSet_lt measurable_const (measurable_pi_apply _))).2
        (conditionedPositiveStateAt_pos_ae _ hP (hs _))
  have hi w (hw : ss (Fin.last k) < w) :
      Integrable (fun x => lastExitGaussianKernelCDF ν c (x (Fin.last k))
        (w-(ss (Fin.last k)))) μ := by
    have hm : Measurable (fun x : _ → ℝ => lastExitGaussianKernelCDF ν _
        (x (Fin.last k)) ((w : ℝ)-(ss (Fin.last k) : ℝ))) :=
      (measurable_lastExitGaussianKernelCDF_state  c).comp (measurable_pi_apply _)
    apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    filter_upwards [hxpos] with x hx
    have hb := lastExitGaussianKernelCDF_bounds c hν hc hx (sub_pos.mpr (NNReal.coe_lt_coe.mpr hw))
    simp_all [abs_of_nonneg hb.1]
  have hdiff : {p  | evalPast p ∈ A ∧ negativeLastExitTime p c ∈ Ioc u v} =
      E v \ E u := by
    aesop
  have hsub : E u ⊆ E v := fun p hp => ⟨hp.1, hp.2.trans huv⟩
  have hv  := hu.trans_le huv
  exact Eq.trans (by rw [hdiff, measureReal_sdiff hsub (hE u) (by simp)]) ((Eq.trans (by
rw [negativeConditionedLaw_finitePast_lastExit_CDF hP hν hA hB hc hs hmono hv,
negativeConditionedLaw_finitePast_lastExit_CDF hP hν hA hB hc hs hmono hu]) (integral_sub (hi v hv).integrableOn (hi u hu).integrableOn).symm).trans (by
     apply setIntegral_congr_ae hA
     filter_upwards [hxpos] with x hx _
     exact (integral_lastExit_boundaryDensity_shifted_Ioc hν hx hc (NNReal.coe_lt_coe.mpr hu) (NNReal.coe_le_coe.mpr huv)).symm))

omit hP hν hA

/-- Past rectangles and lifetime intervals above the final observation determine a finite
marked measure supported beyond that observation. -/
theorem measure_eq_of_prod_Ioc_above {μ η : Measure (α × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure η] (s : ℝ) (hμ : ∀ᵐ z ∂μ, s < z.2) (hη : ∀ᵐ z ∂η, s < z.2) (h : ∀ A, MeasurableSet A → ∀ a b , s < a → a < b →
      μ (A ×ˢ Ioc a b) = η (A ×ˢ Ioc a b)) : μ = η := by
  apply Measure.ext_prod
  intro A B hA hB
  let μA := (μ.restrict (A ×ˢ univ)).map Prod.snd
  let ηA := (η.restrict (A ×ˢ univ)).map Prod.snd
  have hslice (C : Set ℝ) (hC : MeasurableSet C) (M : Measure _) :
      ((M.restrict (A ×ˢ univ)).map Prod.snd) C = M (A ×ˢ C) := by
    rw [Measure.map_apply measurable_snd hC,
      Measure.restrict_apply (hC.preimage measurable_snd)]
    congr 1
    grind
  have heq : μA = ηA := by
    apply (show ∀ (h : ∀ a b : ℝ, s < a → a < b → μA _ = ηA _), μA = ηA by
        intro h
        let e : Ioi s → ℝ := Subtype.val
        have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioi
        have hsub : μA.comap e = ηA.comap e := by
          apply Measure.ext_of_Ioc' _ _ fun _ _ _ => measure_ne_top _ _
          intro a b hab
          rw [Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ measurableSet_Ioc,
            Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ measurableSet_Ioc, show e '' Ioc a b = Ioc _ _ by
              ext t
              constructor
              · rintro ⟨u, hu, rfl⟩
                assumption
              · intro ht
                exact ⟨⟨t, a.property.trans ht.1⟩, ht, rfl⟩]
          exact h a b a.property hab
        ext A hA
        have hpre  := hA.preimage he.measurable
        have heq := congrArg (fun M : Measure (Ioi s) => M (e ⁻¹' A)) hsub
        rw [Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ hpre,
          Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ hpre,
          image_preimage_eq_inter_range, Subtype.range_coe] at heq
        rw [← (Measure.restrict_eq_self_of_ae_mem (by
      apply (ae_map_iff measurable_snd.aemeasurable
      (by measurability)).mpr
      exact ae_restrict_of_ae hμ) : μA.restrict (Ioi s) = μA), ← (Measure.restrict_eq_self_of_ae_mem (by
      apply (ae_map_iff measurable_snd.aemeasurable
      (by measurability)).mpr
      exact ae_restrict_of_ae hη) : ηA.restrict (Ioi s) = ηA), Measure.restrict_apply hA, Measure.restrict_apply hA]
        assumption)
    grind [measurableSet_Ioc]
  grind

include hν hx in
theorem harmonic_pos :
    0 < conditionedH ν x := by
  simp_all [conditionedH, ite_eq_right hν.ne']

/-- Appending an observation multiplies an entrance FDD by the final transition. -/
theorem conditionedPositiveFDDDensity_ofFn_snoc :
    conditionedPositiveFDDDensity ν ( List.ofFn ts  ++ [t]) ( List.ofFn xs  ++ [x]) =
      conditionedPositiveFDDDensity ν (List.ofFn ts) (List.ofFn xs) *
        conditionedPositiveTransitionDensity ν (t-ts (Fin.last n)) (xs (Fin.last n)) x := by
  rw [List.ofFn_succ , List.ofFn_succ ]
  simp
  rw [conditionedPositiveFDDDensity_append_split (ν := ν) _ _ _ _ _ _ (by simp), conditionedPositiveLastTime_ofFn_tail, conditionedPositiveLastState_ofFn_tail]
  simp [conditionedPositiveTimeChainDensity]

include hν hc in
/-- The finite killed/hitting density equals the entrance chain in reversed order, including
the last-exit boundary factor. All observation coordinates are kept. -/
theorem brownianFirstHitFinitePDF_reverse_cancel {ds : Fin (n+1) → ℝ≥0} (hds : ∀ i, 0 < ds i) (hxs : ∀ i, 0 < xs i) (ht : (brownianFirstHitHorizon (n+1) ds : ℝ) < t) :
    brownianFirstHitFinitePDF ν (n+1) ds c xs t =
      ENNReal.ofReal (conditionedPositiveFDDDensity ν
        (List.ofFn fun i => t-(brownianFirstHitTimes (n+1) ds i.rev : ℝ))
        (List.ofFn fun i => xs i.rev) *
        conditionedPositiveTransitionDensity ν (ds 0) (xs 0) c * ν / conditionedH ν c) := by
  induction n generalizing c t with
  | zero =>
    have hH := (harmonic_pos hν (hxs 0)).ne'
    have hC := (harmonic_pos hν hc).ne'
    simp only [brownianFirstHitFinitePDF, List.ofFn_succ, List.ofFn_zero,
      Fin.rev_zero, Fin.last_zero, brownianFirstHitTimes, Fin.cons_zero,
      conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity, mul_one]
    rw [brownianKilledTransitionPDF_transpose,
      conditionedPositiveTransitionDensity_eq_killed hν _ (hxs 0) (hds 0) c,
      conditionedPositiveEntranceDensity_eq_firstHit _ hν (hxs 0) (by simpa only [brownianFirstHitHorizon, add_zero] using sub_pos.mpr ht),
      ← ENNReal.ofReal_mul (brownianKilledTransitionPDF_nonneg ν _ _ (hds 0).ne' _)]
    field_simp
  | succ n ih =>
    let ts : Fin (n+1) → ℝ := fun i =>
      (t-(ds 0 : ℝ))-(brownianFirstHitTimes (n+1) (Fin.tail ds) i.rev : ℝ)
    let ys : Fin (n+1) → ℝ := fun i => xs i.rev.succ
    rw [brownianFirstHitFinitePDF, ih _ (hxs 0) (ds := Fin.tail ds) (fun i => hds i.succ)
                          (xs := Fin.tail xs) (fun i => hxs i.succ) (t := t-(ds 0 : ℝ)) (by
                            change ((ds 0 + brownianFirstHitHorizon (n+1) (Fin.tail ds) : ℝ≥0) : ℝ) < t at ht
                            rw [NNReal.coe_add] at ht
                            linarith), brownianKilledTransitionPDF_transpose,
      ← ENNReal.ofReal_mul (brownianKilledTransitionPDF_nonneg ν _ _ (hds 0).ne' _),
      show (List.ofFn fun i : Fin (n+2) => t-(brownianFirstHitTimes (n+2) ds i.rev : ℝ)) =
          (List.ofFn ts) ++ [t-(ds 0 : ℝ)] by
        rw [List.ofFn_succ', List.concat_eq_append]
        congr 1
        · congr 1
          funext i
          simp only [Fin.rev_castSucc, brownianFirstHitTimes, Fin.cons_succ, NNReal.coe_add, ts]
          ring
        · simp only [Fin.rev_last, brownianFirstHitTimes, Fin.cons_zero], show (List.ofFn fun i : Fin (n+2) => xs i.rev) =
        (List.ofFn ys) ++ [xs 0] by
        rw [List.ofFn_succ', List.concat_eq_append]
        grind, conditionedPositiveFDDDensity_ofFn_snoc, show (t-(ds 0 : ℝ))-ts _ = (ds 1 : ℝ) by
        simp only [ts, Fin.rev_last, brownianFirstHitTimes, Fin.cons_zero, Fin.tail]
        simp, show ys _ = xs 1 by simp [ys]]
    change ENNReal.ofReal (_ * (conditionedPositiveFDDDensity ν (List.ofFn ts) (List.ofFn ys) *
      conditionedPositiveTransitionDensity ν (ds 1) (xs 1) _ * ν / _)) = _
    rw [conditionedPositiveTransitionDensity_eq_killed hν _ (hxs 0) (hds 0) c]
    congr 1
    have hH := (harmonic_pos hν (hxs 0)).ne'
    have hC := (harmonic_pos hν hc).ne'
    field_simp

/-- An entrance FDD has no mass density at a nonpositive observation coordinate. -/
theorem conditionedPositiveFDDDensity_ofFn_of_state_le_zero (i : Fin (n+1)) (hi : xs i ≤ 0) :
    conditionedPositiveFDDDensity ν (List.ofFn ts) (List.ofFn xs) = 0 := by
  induction n with
  | zero =>
    simp [conditionedPositiveFDDDensity, conditionedPositiveEntranceDensity, not_lt.mpr (by rwa [Fin.eq_zero i] at hi)]
  | succ n ih =>
    rw [List.ofFn_succ' , List.ofFn_succ' (f := xs), List.concat_eq_append, List.concat_eq_append,
      conditionedPositiveFDDDensity_ofFn_snoc]
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hlast
      simp only [conditionedPositiveTransitionDensity, not_lt.mpr hlast, and_false,
        ite_false, mul_zero]
    · intro hj
      rw [ih j hj, zero_mul]

include hν hc in
/-- The literal lifetime-indexed reversal PDF is the entrance FDD times the last-exit
boundary density, including the zero density outside the positive orthant. -/
theorem brownianFirstHitReversedPDF_eq_lastExitDensity (hss : StrictMono ss) (hs0 : 0 < ss 0) {z : (Fin (n+1) → ℝ) × ℝ} (hz :  ss (Fin.last n)  < z.2) :
    brownianFirstHitReversedPDF ν c n ss z =
      ENNReal.ofReal (conditionedPositiveFDDDensity ν
        (List.ofFn fun i =>  ss i ) (List.ofFn fun i => z.1 i.rev) *
        conditionedPositiveTransitionDensity ν (z.2- ss (Fin.last n) )
          (z.1 0) c * ν / conditionedH ν c) := by
  classical
  let ts : Fin (n+1) → ℝ≥0 := fun i => Real.toNNReal z.2-ss i.rev
  have hz0  := (NNReal.coe_nonneg _).trans hz.le
  have hv : ss (Fin.last n) < Real.toNNReal z.2 := by
    grind [NNReal.coe_lt_coe.mp, Real.coe_toNNReal]
  have hle (i : Fin _)  :=
    (hss.monotone (Fin.le_last i)).trans hv.le
  have hts : StrictMono ts := fun i j hij => tsub_lt_tsub_left_of_le (hle i.rev) (hss (Fin.rev_lt_rev.mpr hij))
  have hts0 (i : Fin _)  :=
    tsub_pos_iff_lt.mpr ((hss.monotone (Fin.le_last i.rev)).trans_lt hv)
  by_cases hpos : ∀ i, 0 < z.1 i
  · rw [brownianFirstHitReversedPDF,
      brownianFirstHitFinitePDF_reverse_cancel c n hν hc (brownianFirstHitElapsed_pos _ ts hts0 hts) hpos (by
        simp_all [brownianFirstHitHorizon_elapsed n hts.monotone, ts]),
      brownianFirstHitTimes_elapsed n hts.monotone, show (fun i : Fin _ => z.2-(ts i.rev : ℝ)) = fun i => (ss i : ℝ) by
        grind [NNReal.coe_sub, Real.coe_toNNReal]]
    simp_all [brownianFirstHitElapsed, ts]
  · obtain ⟨i, hi⟩ := not_forall.mp hpos
    rw [brownianFirstHitReversedPDF,
      brownianFirstHitFinitePDF_of_state_le_zero  ν _ c _ (not_lt.mp hi),
      conditionedPositiveFDDDensity_ofFn_of_state_le_zero  n i.rev (by grind)]
    simp

/-- Reversed first-hit observations in increasing reversed-time order, with the lifetime mark. -/
def brownianFirstHitReversedIncreasingObservation (ν c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => c-(p (firstPassageTime (driftedBrownianPath ν p) c-ss i)+
    ν*((firstPassageTime (driftedBrownianPath ν p) c-ss i : ℝ≥0) : ℝ))),
    (firstPassageTime (driftedBrownianPath ν p) c : ℝ))

/-- Joint measurability of the increasing-order observation and its lifetime. -/
theorem measurable_brownianFirstHitReversedIncreasingObservation :
    Measurable (brownianFirstHitReversedIncreasingObservation ν c n ss) := by
  have hτ : Measurable  fun p : BrownianPath => firstPassageTime (driftedBrownianPath ν p) c  :=
    (measurable_firstPassageTime c).comp
      (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable
  apply Measurable.prodMk _ (NNReal.continuous_coe.measurable.comp hτ)
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.sub ((continuous_eval.measurable.comp (measurable_id.prodMk (hτ.sub (measurable_const (a := ss i))))).add
    (by fun_prop))

/-- Last-exit boundary density for a finite observed past. -/
def brownianReversalBoundaryDensity (ν c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (z : (Fin (n+1) → ℝ) × ℝ) : ℝ :=
  conditionedPositiveTransitionDensity ν (z.2-(ss (Fin.last n) : ℝ))
    (z.1 (Fin.last n)) c * ν / conditionedH ν c

theorem measurable_brownianReversalBoundaryDensity : Measurable (brownianReversalBoundaryDensity ν c n ss) :=
  (((show Measurable  fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν z.1 z.2 c  by
      classical
      have hheat (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
          Measurable  fun z => brownianHeatDensity z.1 (f z)  := by
        apply Measurable.ite (by measurability) _ measurable_const
        fun_prop
      apply Measurable.ite (by measurability) _ measurable_const
      fun_prop).comp
    ((measurable_snd.sub measurable_const).prodMk
      ((measurable_pi_apply _).comp measurable_fst))).mul_const ν).div_const _

/-- A finite nonnegative product density has its iterated real rectangle integral. -/
theorem real_withDensity_prod_rectangle {β : Type*} [MeasurableSpace β] {μ : Measure α} {η : Measure β} [SFinite μ] [SFinite η] {f : α × β → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z) [IsFiniteMeasure ((μ.prod η).withDensity  fun z => ENNReal.ofReal (f z) )] {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((μ.prod η).withDensity  fun z => ENNReal.ofReal (f z) ).real (A ×ˢ B) =
      ∫ x in A, ∫ y in B, f (x,y) ∂η ∂μ := by
  let M := (μ.prod η).withDensity fun z => ENNReal.ofReal (f z)
  calc
    _ = ∫ z in A ×ˢ B, (1 : ℝ) ∂M := by simp [M]
    _ = ∫ z in A ×ˢ B, f z ∂μ.prod η := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hf.ennreal_ofReal.aemeasurable.restrict
        (by simp) _ (hA.prod hB)]
      simp_all
    _ = _ := by
      rw [← Measure.prod_restrict]
      exact integral_prod _ (by rw [Measure.prod_restrict]; exact ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
                                                                     (ae_of_all _ hn)).mp (by
                                                                     rw [← show M univ = ∫⁻ z, ENNReal.ofReal _ ∂μ.prod η by
                                                                         dsimp only [M]
                                                                         simp]
                                                                     simp)).integrableOn)

/-- Finite positive entrance observations with the actual last-exit lifetime. -/
def conditionedLastExitMarkedObservation (c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => -(p (ss i))), (negativeLastExitTime p c : ℝ))

/-- Positive-coordinate observations of a stopped path, with the real lifetime mark. -/
def stoppedPreterminalObservation (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (z : StoppedBrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => -(z.2 (ss i))), (z.1 : ℝ))

theorem measurable_stoppedPreterminalObservation :
    Measurable (stoppedPreterminalObservation n ss) :=
  (measurable_pi_iff.mpr fun _ =>
    ((ContinuousMap.measurable_eval _).comp measurable_snd).neg).prodMk
      (NNReal.continuous_coe.measurable.comp measurable_fst)

/-- Equality of every nonempty positive-time observation law retained before its lifetime. -/
def SameStoppedPreterminalLaws (μ η : Measure StoppedBrownianPath) : Prop :=
  ∀ (n : ℕ) (ss : Fin (n+1) → ℝ≥0), StrictMono ss → 0 < ss 0 →
    (μ.restrict {z | ss (Fin.last n) < z.1}).map (stoppedPreterminalObservation n ss) =
    (η.restrict {z | ss (Fin.last n) < z.1}).map (stoppedPreterminalObservation n ss)

/-- A finite stopped-path cylinder with a lifetime event. -/
def stoppedPathCylinder (U : Set ℝ) (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ) :
    Set StoppedBrownianPath := {z | (z.1 : ℝ) ∈ U ∧ ∀ t ∈ I, -(z.2 t) ∈ S t}

variable (h : SameStoppedPreterminalLaws μ η)

include hU h

/-- Positive lifetimes and the preterminal marked laws determine the whole lifetime marginal. -/
theorem SameStoppedPreterminalLaws.lifetime_event_eq (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1) :
    μ {z | (z.1 : ℝ) ∈ U} = η {z | (z.1 : ℝ) ∈ U} := by
  have hcut s (hs : 0 < s) :
      μ {z | (z.1 : ℝ) ∈ U ∧ s < z.1} = η {z | (z.1 : ℝ) ∈ U ∧ s < z.1} := by
    have he := congrArg (fun M : Measure ((Fin 1 → ℝ) × ℝ) => M (univ ×ˢ U))
      (h 0 (fun _ => s) (by intro i j hij; grind) hs)
    rw [Measure.map_apply (measurable_stoppedPreterminalObservation ..) (MeasurableSet.univ.prod hU),
      Measure.map_apply (measurable_stoppedPreterminalObservation ..) (MeasurableSet.univ.prod hU),
      Measure.restrict_apply ((MeasurableSet.univ.prod hU).preimage
        (measurable_stoppedPreterminalObservation ..)),
      Measure.restrict_apply ((MeasurableSet.univ.prod hU).preimage
        (measurable_stoppedPreterminalObservation ..))] at he
    have hevent : stoppedPreterminalObservation 0 (fun _ => s) ⁻¹' (univ ×ˢ U) ∩
        {z  | s < z.1} = {z | (z.1 : ℝ) ∈ U ∧ s < z.1} := by
      ext z
      simp [stoppedPreterminalObservation]
    grind
  let E : ℕ → Set StoppedBrownianPath := fun n =>
    {z | (z.1 : ℝ) ∈ U ∧ 1/(n+1 : ℝ≥0) < z.1}
  have hmono : Monotone E := by
    intro i j hij z hz
    refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
    gcongr
  have hunion (M : Measure StoppedBrownianPath) (hpos : ∀ᵐ z ∂M, 0 < z.1) :
      (⋃ n, E n) =ᵐ[M] {z | (z.1 : ℝ) ∈ U} := by
    filter_upwards [hpos] with z hz
    apply propext
    constructor
    · intro hmem
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      grind
    · intro hzU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
      exact mem_iUnion.mpr ⟨n, hzU, hn⟩
  have heq n : μ (E n) = η (E n) := hcut _ (by positivity)
  have hl := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hr := tendsto_measure_iUnion_atTop (μ := η) hmono
  rw [measure_congr (hunion μ hμpos)] at hl
  rw [measure_congr (hunion η hηpos)] at hr
  apply tendsto_nhds_unique hl
  convert hr using 1
  funext n
  exact heq n

omit [IsFiniteMeasure μ] [IsFiniteMeasure η] in
/-- A positive-time cylinder retained before its largest observation is determined by the
corresponding marked observation law. -/
theorem SameStoppedPreterminalLaws.preterminal_cylinder_eq (hI : I.Nonempty) (hpos : ∀ t ∈ I, 0 < t) (hS : ∀ t, MeasurableSet (S t)) :
    μ (stoppedPathCylinder U I S ∩ {z | I.max' hI < z.1}) =
      η (stoppedPathCylinder U I S ∩ {z | I.max' hI < z.1}) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, I.card = n+1 := by
    simp_all
  let e  := I.orderIsoOfFin hn
  let ss : Fin (n+1) → ℝ≥0 := fun i => (e i).val
  have hlast : ss (Fin.last n) = I.max' hI := by
    apply le_antisymm
    · apply Finset.le_max' <;> grind
    · obtain ⟨i, hi⟩ := e.surjective ⟨I.max' hI, Finset.max'_mem I hI⟩
      have hi' : ss i = I.max' hI := congrArg Subtype.val hi
      rw [← hi']
      exact e.monotone (Fin.le_last i)
  let A : Set (Fin (n+1) → ℝ) := {x | ∀ i, x i ∈ S (ss i)}
  have hA : MeasurableSet A := by
    measurability
  have he := congrArg (fun M : Measure ((Fin (n+1) → ℝ) × ℝ) => M (A ×ˢ U))
    (h n ss e.strictMono (hpos _ (e 0).property))
  rw [Measure.map_apply (measurable_stoppedPreterminalObservation ..) (hA.prod hU),
    Measure.map_apply (measurable_stoppedPreterminalObservation ..) (hA.prod hU),
    Measure.restrict_apply ((hA.prod hU).preimage (measurable_stoppedPreterminalObservation ..)),
    Measure.restrict_apply ((hA.prod hU).preimage (measurable_stoppedPreterminalObservation ..)),
    hlast] at he
  have hpre : stoppedPreterminalObservation n ss ⁻¹' (A ×ˢ U) = stoppedPathCylinder U I S := by
    ext z
    simp only [mem_preimage, mem_prod, stoppedPreterminalObservation, A,
      stoppedPathCylinder, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hu⟩
      refine ⟨hu, ?_⟩
      intro t ht
      obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
      grind
    grind
  grind

/-- The preterminal laws, positive lifetimes, and the fixed terminal value determine all
finite cylinders at positive observation times, including observations after the lifetime. -/
theorem SameStoppedPreterminalLaws.positive_cylinder_eq (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1) (hμend : ∀ᵐ z ∂μ, ∀ t, z.1 ≤ t → -(z.2 t) = c) (hηend : ∀ᵐ z ∂η, ∀ t, z.1 ≤ t → -(z.2 t) = c) (hpos : ∀ t ∈ I, 0 < t) (hS : ∀ t, MeasurableSet (S t)) :
    μ (stoppedPathCylinder U I S) = η (stoppedPathCylinder U I S) := by
  classical
  induction I using Finset.strongInductionOn generalizing U with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · let t := I.max' hI
      let J := I.erase t
      have htI  := Finset.max'_mem I hI
      let E := stoppedPathCylinder U I S
      let F := {z : StoppedBrownianPath | z.1 ≤ t}
      have hE : MeasurableSet (stoppedPathCylinder U I S) := by
          have heq : stoppedPathCylinder U I S =
              {z : StoppedBrownianPath | (z.1 : ℝ) ∈ U} ∩
                ⋂ t : {t : ℝ≥0 // t ∈ I}, {z : StoppedBrownianPath | - z.2 t.val  ∈ S t.val} := by
            ext z
            simp [stoppedPathCylinder]
          measurability
      have hF : MeasurableSet F := measurableSet_le measurable_fst measurable_const
      have hdisj : Disjoint (E ∩ {z  | t < z.1}) (E ∩ F) := by
        grind
      change μ E = η E
      rw [show E =  E ∩ {z  | t < z.1}  ∪  E ∩ F  by
          ext z
          grind, measure_union hdisj (hE.inter hF), measure_union hdisj (hE.inter hF),
        h.preterminal_cylinder_eq hU hI hpos hS, show μ _ = η _ by
          by_cases hc : c ∈ S t
          · have hevent (M : Measure StoppedBrownianPath)
                (hend : ∀ᵐ z ∂M, ∀ r, z.1 ≤ r → - z.2 r  = c) :
                 E ∩ F  =ᵐ[M] stoppedPathCylinder (U ∩ Iic t) J S := by
              filter_upwards [hend] with z hz
              apply propext
              simp only [E, F, stoppedPathCylinder, mem_inter_iff, mem_ofPred_eq, mem_Iic,
                NNReal.coe_le_coe]
              grind
            rw [measure_congr (hevent μ hμend), measure_congr (hevent η hηend)]
            exact ih J (Finset.erase_ssubset htI) (hU.inter measurableSet_Iic) fun r hr => hpos r (Finset.mem_of_mem_erase hr)
          · have hzero (M : Measure StoppedBrownianPath)
                (hend : ∀ᵐ z ∂M, ∀ r, z.1 ≤ r → - z.2 r  = c) : M (E ∩ F) = 0 := by
              apply measure_eq_zero_iff_ae_notMem.mpr
              filter_upwards [hend] with z hz
              intro hzE
              have hx := hzE.1.2 t htI
              grind
            grind]
    · have hIempty  := Finset.not_nonempty_iff_eq_empty.mp hI
      subst I
      simpa [stoppedPathCylinder] using h.lifetime_event_eq hU hμpos hηpos

/-- Adding the almost-sure initial value recovers cylinders at arbitrary nonnegative times. -/
theorem SameStoppedPreterminalLaws.cylinder_eq (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1) (hμzero : ∀ᵐ z ∂μ, -(z.2 0) = 0) (hηzero : ∀ᵐ z ∂η, -(z.2 0) = 0) (hμend : ∀ᵐ z ∂μ, ∀ t, z.1 ≤ t → -(z.2 t) = c) (hηend : ∀ᵐ z ∂η, ∀ t, z.1 ≤ t → -(z.2 t) = c) (hS : ∀ t, MeasurableSet (S t)) :
    μ (stoppedPathCylinder U I S) = η (stoppedPathCylinder U I S) := by
  classical
  let J := I.erase 0
  by_cases h0 : (0 : ℝ≥0) ∈ I
  · by_cases hval : (0 : ℝ) ∈ S 0
    · have hevent (M : Measure StoppedBrownianPath) (hz : ∀ᵐ z ∂M, -(z.2 0) = 0) :
          stoppedPathCylinder U I S =ᵐ[M] stoppedPathCylinder U J S := by
        filter_upwards [hz] with z hzero
        apply propext
        simp only [stoppedPathCylinder, mem_ofPred_eq]
        grind
      rw [measure_congr (hevent μ hμzero), measure_congr (hevent η hηzero)]
      exact h.positive_cylinder_eq c hU hμpos hηpos hμend hηend (I := J) (fun t ht =>
                                        pos_iff_ne_zero.mpr (Finset.mem_erase.mp ht).1) hS
    · have hzero (M : Measure StoppedBrownianPath) (hz : ∀ᵐ z ∂M, -(z.2 0) = 0) :
          M (stoppedPathCylinder U I S) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hz] with z hz
        intro hmem
        have hv := hmem.2 0 h0
        grind
      grind
  · exact h.positive_cylinder_eq c hU hμpos hηpos hμend hηend
      (fun t ht => pos_iff_ne_zero.mpr (by grind)) hS

omit hU

/-- The complete stopped continuous path measure is determined by the actual preterminal
marked laws, its positive lifetime, its initial value, and its fixed terminal value. -/
theorem SameStoppedPreterminalLaws.measure_eq (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1) (hμzero : ∀ᵐ z ∂μ, -(z.2 0) = 0) (hηzero : ∀ᵐ z ∂η, -(z.2 0) = 0) (hμend : ∀ᵐ z ∂μ, ∀ t, z.1 ≤ t → -(z.2 t) = c) (hηend : ∀ᵐ z ∂η, ∀ t, z.1 ≤ t → -(z.2 t) = c) : μ = η := by
  classical
  let f : StoppedBrownianPath → ℝ × (ℝ≥0 → ℝ) := fun z =>
    (z.1, fun t => -(z.2 t))
  have hf : Measurable f := (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun t => ((ContinuousMap.measurable_eval t).comp measurable_snd).neg)
  have hprocess : μ.map f = η.map f := by
    apply Measure.ext_prod
    intro U V hU hV
    let μU := ((μ.map f).restrict (U ×ˢ univ)).map Prod.snd
    let ηU := ((η.map f).restrict (U ×ˢ univ)).map Prod.snd
    have hslice (M : Measure StoppedBrownianPath) (W : Set _) (hW : MeasurableSet W) :
        (((M.map f).restrict (U ×ˢ univ)).map Prod.snd) W =
          M (f ⁻¹' (U ×ˢ W)) := by
      rw [Measure.map_apply measurable_snd hW,
        Measure.restrict_apply (hW.preimage measurable_snd)]
      have he : Prod.snd ⁻¹' W ∩ (U ×ˢ univ) = U ×ˢ W := by
        grind
      rw [he, Measure.map_apply hf (hU.prod hW)]
    have heq : μU = ηU := by
      apply ext_of_generate_finite
        _
        generateFrom_squareCylinders.symm
        (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
      · rintro W ⟨I, S, hS, rfl⟩
        have hmS : ∀ t, MeasurableSet (S t) := by measurability
        have hmW : MeasurableSet ((I : Set _).pi S) :=
          MeasurableSet.pi (Finset.countable_toSet _) (fun t _ => hmS t)
        rw [hslice _ _ hmW, hslice _ _ hmW]
        have hpre : f ⁻¹' (U ×ˢ (I : Set _).pi S) = stoppedPathCylinder U I S := by
          rfl
        rw [hpre]
        exact h.cylinder_eq c hU hμpos hηpos hμzero hηzero hμend hηend hmS
      · rw [hslice _ univ MeasurableSet.univ, hslice _ univ MeasurableSet.univ]
        have hpre : f ⁻¹' (U ×ˢ univ) = {z  | (z.1 : ℝ) ∈ U} := by
          grind
        rw [hpre]
        exact h.lifetime_event_eq hU hμpos hηpos
    have hh := congrArg (fun M  => M V) heq
    rw [Measure.map_apply hf (hU.prod hV), Measure.map_apply hf (hU.prod hV)]
    grind
  apply Measure.ext_prod
  intro A B hA hB
  let U  := Real.toNNReal ⁻¹' A
  have hU : MeasurableSet U := hA.preimage measurable_real_toNNReal
  obtain ⟨W, hW, hBW⟩ := brownianPath_measurableSpace_eq_comap.le B hB
  let V : Set (ℝ≥0 → ℝ) := (fun g t => -(g t)) ⁻¹' W
  have hV : MeasurableSet V := hW.preimage
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply t).neg)
  have hpre : f ⁻¹' (U ×ˢ V) = A ×ˢ B := by
    rw [← hBW]
    ext z
    simp only [mem_preimage, mem_prod, f, U, V, Real.toNNReal_coe, neg_neg]
  have heq := congrArg (fun M  => M (U ×ˢ V)) hprocess
  rwa [Measure.map_apply hf (hU.prod hV), Measure.map_apply hf (hU.prod hV), hpre] at heq

omit h

include hν hc

/-- Reversal at a first hit is the conditioned path stopped at its last exit, with its lifetime
retained. This proves `DOZZ.brownian_firstHit_reversal_law`. -/
theorem brownian_firstHit_reversal_law (hP : ProbabilityTheory.IsBrownianReal (fun t p => p t) P) {Qν : Measure BrownianPath} (hQν : IsNegativeConditionedBrownianLaw ν Qν) : AEMeasurable (reversedPositiveFirstHitSegment ν c) P ∧
      AEMeasurable (negativeConditionedLastExitSegment c) Qν ∧
      P.map (reversedPositiveFirstHitSegment ν c) =
        Qν.map (negativeConditionedLastExitSegment c) := by
  let  := (hP.hasLaw_eval 0).isProbabilityMeasure
  let  := hQν.2.1
  refine ⟨(measurable_reversedPositiveFirstHitSegment ν c).aemeasurable,
    (measurable_negativeConditionedLastExitSegment c).aemeasurable, ?_⟩
  let X := reversedPositiveFirstHitSegment ν c
  let Y := negativeConditionedLastExitSegment c
  have hX : Measurable X := measurable_reversedPositiveFirstHitSegment ν c
  have hY : Measurable Y := measurable_negativeConditionedLastExitSegment c
  have hfirst := brownianPath_positiveDrift_firstHit_ae c hν hP hc
  let cN := Real.toNNReal c
  have hgood := ae_negativeConditionedLevelHitSet_nonempty_bddAbove (c := cN) hQν hP hν (by positivity)
  simp only [cN, Real.coe_toNNReal _ hc.le] at hgood
  have hlast : ∀ᵐ p ∂Qν, p (negativeLastExitTime p c) = -c ∧ 0 < negativeLastExitTime p c := by
    filter_upwards [hgood, hQν.2.2.1] with p hp hp0
    have hv := negativeLastExitTime_mem_of_nonempty_bddAbove c hp.1 hp.2
    refine ⟨hv, pos_iff_ne_zero.mpr ?_⟩
    grind
  have hmEnd  := (show IsClosed {z : StoppedBrownianPath | ∀ t, z.1 ≤ t → -(z.2 t) = c} by
                                                                                      rw [show {z : StoppedBrownianPath | ∀ t, z.1 ≤ t → -(z.2 t) = c} =
                                                                                          {z | z.2 = stopBrownianPath z.2 z.1 ∧ -(z.2 z.1) = c} by
                                                                                          ext z
                                                                                          constructor
                                                                                          · intro hz
                                                                                            refine ⟨?_, hz z.1 le_rfl⟩
                                                                                            ext t
                                                                                            change z.2 t = z.2 _
                                                                                            grind
                                                                                          · rintro ⟨hstop, hend⟩ t ht
                                                                                            have he := congrArg (fun p  => p t) hstop
                                                                                            change z.2 t = z.2 _ at he
                                                                                            grind]
                                                                                      exact (isClosed_eq continuous_snd
                                                                                        continuous_stopBrownianPath).inter
                                                                                        (isClosed_eq (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).neg continuous_const)).measurableSet
  exact (show SameStoppedPreterminalLaws _ _ by
      intro n ss hss hs0
      rw [Measure.restrict_map hX (measurableSet_lt measurable_const measurable_fst),
        Measure.restrict_map hY (measurableSet_lt measurable_const measurable_fst),
        Measure.map_map (measurable_stoppedPreterminalObservation n ss) hX,
        Measure.map_map (measurable_stoppedPreterminalObservation n ss) hY]
      have heX : stoppedPreterminalObservation n ss ∘ X =
          brownianFirstHitReversedIncreasingObservation ν c n ss := by
        funext p
        apply Prod.ext
        · funext i
          change -(driftedBrownianPath ν p
            (firstPassageTime (driftedBrownianPath ν p) c-
              min (ss i) (firstPassageTime (driftedBrownianPath ν p) c))-c) = _
          rw [min_comm, tsub_min]
          change -(p _+ν*(_ : ℝ)-c) = c-(p _+ν*(_ : ℝ))
          ring
        rfl
      rw [heX]
      change (P.restrict _).map
        _ =
        (Qν.restrict {p | ss (Fin.last n) < negativeLastExitTime p c}).map
          _
      have heY : stoppedPreterminalObservation n ss ∘ Y =ᵐ[
          Qν.restrict {p | ss (Fin.last n) < negativeLastExitTime p c}]
          conditionedLastExitMarkedObservation c n ss := by
        filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
          (measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)))] with p hp
        apply Prod.ext
        · funext i
          change -(p (min (ss i) (negativeLastExitTime p c))) = -(p (ss i))
          rw [min_eq_left ((hss.monotone (Fin.le_last i)).trans hp.le)]
        rfl
      rw [Measure.map_congr heY]
      let  := (hP.hasLaw_eval 0).isProbabilityMeasure
      let  := hQν.2.1
      let L : BrownianPath → ℝ≥0 := fun p => negativeLastExitTime p c
      let μ := (P.restrict {p | ss (Fin.last n) < (fun p => firstPassageTime (driftedBrownianPath ν p) c) p}).map
        (brownianFirstHitReversedIncreasingObservation ν c n ss)
      let η := (Qν.restrict {p | ss (Fin.last n) < L p}).map
        (conditionedLastExitMarkedObservation c n ss)
      have hmη : Measurable (conditionedLastExitMarkedObservation c n ss) := (measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg).prodMk
                    (NNReal.continuous_coe.measurable.comp (measurable_negativeLastExitTime_joint.comp
                      (measurable_const.prodMk measurable_id)))
      apply measure_eq_of_prod_Ioc_above (ss (Fin.last n) : ℝ) (by
          apply (ae_map_iff (measurable_brownianFirstHitReversedIncreasingObservation (ν := ν) c n ss).aemeasurable
            (measurableSet_lt measurable_const measurable_snd)).mpr
          filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp (measurable_fst.comp hX)))] with p hp
          assumption) (by
          apply (ae_map_iff hmη.aemeasurable
            (measurableSet_lt measurable_const measurable_snd)).mpr
          filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (measurable_negativeLastExitTime_joint.comp
                                                     (measurable_const.prodMk measurable_id)))] with p hp
          assumption)
      intro A hA a b ha hab
      have ha0 : 0 ≤ a := (NNReal.coe_nonneg _).trans ha.le
      have hb0 : 0 ≤ b := ha0.trans hab.le
      let u := Real.toNNReal a
      let v := Real.toNNReal b
      let cN := Real.toNNReal c
      have hu : ss (Fin.last n) < u := by
        apply NNReal.coe_lt_coe.mp
        simpa only [u, Real.coe_toNNReal _ ha0] using ha
      have htimes i  :=
        NNReal.coe_pos.mpr (hs0.trans_le (hss.monotone (Fin.zero_le i)))
      have hlast := negativeConditionedLaw_finitePast_lastExit_Ioc hQν hν hA hP cN (by positivity) htimes hss hu (Real.toNNReal_mono hab.le)
      simp only [cN, Real.coe_toNNReal _ hc.le, u, v, Real.coe_toNNReal _ ha0,
        Real.coe_toNNReal _ hb0] at hlast
      have hreal : μ.real (A ×ˢ Ioc a b) = η.real (A ×ˢ Ioc a b) := by
        rw [show ((P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath ν p) c}).map (brownianFirstHitReversedIncreasingObservation ν c n ss)).real (A ×ˢ Ioc a b) = ∫ x in A, ∫ t in Ioc a b, conditionedPositiveTransitionDensity ν (t-(ss (Fin.last n) : ℝ)) (x (Fin.last n)) c * ν / conditionedH ν c ∂(volume : Measure ℝ) ∂(volume : Measure (Fin (n+1) → ℝ)).withDensity (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ))) by
            let  := (hP.hasLaw_eval 0).isProbabilityMeasure
            let μ  := volume.withDensity
              (conditionedPositiveFDDVectorDensity ν fun i =>  ss i )
            have hlaw : (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath ν p) c}).map (brownianFirstHitReversedIncreasingObservation ν c n ss) = (((volume : Measure (Fin (n+1) → ℝ)).withDensity (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ)))).prod volume).withDensity (fun z => ENNReal.ofReal (brownianReversalBoundaryDensity ν c n ss z)) := by
                rw [show (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath ν p) c}).map (brownianFirstHitReversedIncreasingObservation ν c n ss) = ((((volume : Measure (Fin (n+1) → ℝ)).withDensity (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ)))).prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | (ss (Fin.last n) : ℝ) < z.2}).withDensity (fun z => ENNReal.ofReal (brownianReversalBoundaryDensity ν c n ss z)) by
                    let e  :=
                      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ)  Fin.revPerm ).prodCongr
                        (MeasurableEquiv.refl ℝ)
                    have he (z : (Fin (n+1) → ℝ) × ℝ) : e z = ( fun i => z.1 i.rev ,z.2) := by
                      apply Prod.ext
                      · funext i
                        change (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) Fin.revPerm) z.1 i = _
                        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n+1) => ℝ) Fin.revPerm z.1 i.rev
                      rfl
                    have he' (z : (Fin (n+1) → ℝ) × ℝ) : e.symm z = ( fun i => z.1 i.rev ,z.2) := by
                      rfl
                    have hv : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
                      (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => ℝ) Fin.revPerm).prod
                        (MeasurePreserving.id (volume : Measure ℝ))
                    have hD : MeasurableSet  {z : (Fin (n+1) → ℝ) × ℝ | (ss (Fin.last n) : ℝ) < z.2}  := measurableSet_lt measurable_const measurable_snd
                    rw [show brownianFirstHitReversedIncreasingObservation ν c n ss =
                        e ∘ brownianFirstHitReversedObservation ν c n ss by
                        funext p
                        simp only [Function.comp_apply, he, brownianFirstHitReversedIncreasingObservation,
                          brownianFirstHitReversedObservation, Fin.rev_rev], ← Measure.map_map e.measurable (by
                        rw [show brownianFirstHitReversedObservation ν c n ss =
                            e ∘ brownianFirstHitReversedIncreasingObservation ν c n ss by
                            funext p
                            simp only [Function.comp_apply, he, brownianFirstHitReversedIncreasingObservation,
                              brownianFirstHitReversedObservation]]
                        exact e.measurable.comp (measurable_brownianFirstHitReversedIncreasingObservation (ν := ν) c n ss)),
                      brownianPath_firstHit_reversed_observation_density_map ν c hν n hc ss hss hs0 hP,
                      map_withDensity_of_measurePreserving_equiv e (by
                        convert hv.restrict_preimage hD using 1
                        rfl) (measurable_brownianFirstHitReversedPDF ν c n ss),
                      prod_withDensity_left (measurable_conditionedPositiveFDDVectorDensity (ν := ν) _),
                      restrict_withDensity hD, ← withDensity_mul _
                      (show Measurable  fun z : (Fin (n+1) → ℝ) × ℝ =>
                        conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ)) z.1  from
                        (measurable_conditionedPositiveFDDVectorDensity (ν := ν) _).comp measurable_fst)
                      (measurable_brownianReversalBoundaryDensity (ν := ν) c n ss).ennreal_ofReal]
                    apply withDensity_congr_ae
                    filter_upwards [ae_restrict_mem hD] with z hz
                    rw [Function.comp_apply, brownianFirstHitReversedPDF_eq_lastExitDensity c n hν hc ss hss hs0 (by assumption)]
                    simp only [he', Fin.rev_rev, Fin.rev_zero]
                    have hp := conditionedPositiveFDDDensity_nonneg hν.le
                      (List.ofFn fun i => (ss i : ℝ)) (List.ofFn z.1) (by simp)
                    simp only [conditionedPositiveFDDVectorDensity, max_eq_right hp,
                      brownianReversalBoundaryDensity, Pi.mul_apply]
                    rw [← ENNReal.ofReal_mul hp]
                    ring_nf,
                  ← restrict_withDensity (measurableSet_lt measurable_const measurable_snd)]
                apply Measure.restrict_eq_self_of_ae_mem
                apply (ae_withDensity_iff
                  (measurable_brownianReversalBoundaryDensity (ν := ν) c n ss).ennreal_ofReal).mpr
                apply ae_of_all
                intro z hz
                by_contra hnot
                apply hz
                simp only [brownianReversalBoundaryDensity, conditionedPositiveTransitionDensity,
                  show ¬ 0 < z.2- ss (Fin.last n)  by grind, false_and, and_false, ite_false, zero_mul, zero_div, ENNReal.ofReal_zero]
            have : IsFiniteMeasure ((μ.prod volume).withDensity
                fun z => ENNReal.ofReal (brownianReversalBoundaryDensity ν c n ss z)) := by
              rw [← hlaw]
              infer_instance
            rw [hlaw]
            exact real_withDensity_prod_rectangle (measurable_brownianReversalBoundaryDensity (ν := ν) c n ss) (by
                intro z
                by_cases ht : 0 < z.2- ss (Fin.last n) 
                · by_cases hx : 0 < z.1 (Fin.last n)
                  · exact div_nonneg (mul_nonneg
                      (conditionedPositiveTransitionDensity_nonneg hν.le ht hx c) hν.le) (show 0 < conditionedH ν c by
                        rw [conditionedH, ite_eq_right hν.ne']
                        simp_all).le
                  · simp [brownianReversalBoundaryDensity, conditionedPositiveTransitionDensity, hx]
                · simp [brownianReversalBoundaryDensity, conditionedPositiveTransitionDensity, ht]) hA measurableSet_Ioc,
          show η.real _ =
          Qν.real _ by
            unfold Measure.real
            rw [Measure.map_apply hmη (hA.prod measurableSet_Ioc), Measure.restrict_apply ((hA.prod measurableSet_Ioc).preimage hmη : MeasurableSet _), show  conditionedLastExitMarkedObservation c n ss ⁻¹'  A ×ˢ Ioc a b   ∩
                {p | ss _ < L p} =
                {p  | (fun i => - p (ss i) ) ∈ A ∧ negativeLastExitTime p c ∈ Ioc u v} by
                ext p
                rw [← Real.coe_toNNReal _ ha0, ← Real.coe_toNNReal _ hb0]
                simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc,
                  conditionedLastExitMarkedObservation, mem_ofPred_eq, NNReal.coe_lt_coe,
                  NNReal.coe_le_coe, L]
                grind], hlast]
      exact (by simpa using congrArg ENNReal.ofReal hreal : μ _ = η _)).measure_eq c (by
      apply (ae_map_iff hX.aemeasurable (measurableSet_lt measurable_const measurable_fst)).mpr
      filter_upwards [hfirst] with p hp
      exact hp.1) (by
      apply (ae_map_iff hY.aemeasurable (measurableSet_lt measurable_const measurable_fst)).mpr
      filter_upwards [hlast] with p hp
      exact hp.2) (by
      apply (ae_map_iff hX.aemeasurable
        (measurableSet_eq_fun (((ContinuousMap.measurable_eval 0).comp measurable_snd).neg)
          measurable_const)).mpr
      filter_upwards [hfirst] with p hp
      change -(driftedBrownianPath ν p
        (firstPassageTime (driftedBrownianPath ν p) c-min 0 (firstPassageTime (driftedBrownianPath ν p) c))-c) = 0
      simp_all) (by
      apply (ae_map_iff hY.aemeasurable
        (measurableSet_eq_fun (((ContinuousMap.measurable_eval 0).comp measurable_snd).neg)
          measurable_const)).mpr
      filter_upwards [hQν.2.2.1] with p hp
      change -(p (min 0 (negativeLastExitTime p c))) = 0
      simp_all) (by
      apply (ae_map_iff hX.aemeasurable hmEnd).mpr
      filter_upwards [hP.eval_zero_ae_eq_zero] with p hp
      intro t ht
      change -(driftedBrownianPath ν p
        (firstPassageTime (driftedBrownianPath ν p) c-
          min t (firstPassageTime (driftedBrownianPath ν p) c))-c) = c
      change firstPassageTime (driftedBrownianPath ν p) c ≤ t at ht
      rw [min_eq_right ht, tsub_self]
      change -(p 0+ν*(0 : ℝ≥0)-c) = c
      simp_all) (by
      apply (ae_map_iff hY.aemeasurable hmEnd).mpr
      filter_upwards [hlast] with p hp
      intro t ht
      change negativeLastExitTime p c ≤ t at ht
      change -(p (min t (negativeLastExitTime p c))) = c
      grind)

end DOZZ.Proofs
