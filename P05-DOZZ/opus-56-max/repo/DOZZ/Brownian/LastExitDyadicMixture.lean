module

public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import Mathlib.Probability.BrownianMotion.Basic
public import DOZZ.Brownian.LastExitDyadicCellSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DOZZ.Statements.FourPoint.FourPointSExp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
import DOZZ.Brownian.ConditionedFutureKernelMarkov
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.LastExitReferenceKernel
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.WithDensity
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.Brownian.Williams.Disintegration
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Brownian.TwoSided.InverseMoments

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- The selected dyadic endpoint state above the barrier. -/
def dyadicLastExitEndpointExcess
    (n : ℕ) (c : ℝ≥0) (p : BrownianPath) : ℝ :=
  conditionedPositiveStateAt
    (dyadicLastExitCeilingTime n (negativeLastExitTime p (c : ℝ))) p - (c : ℝ)

variable {B P : Measure BrownianPath} [SFinite B] {ν : ℝ} (n : ℕ) {x : ℝ}
  (hP : IsNegativeConditionedBrownianLaw ν P) {c : ℝ≥0} {z : ℝ} (hν : 0 < ν) (hc : 0 < (c : ℝ))
  (δ : ℝ) (C : Set (ℚ → ℝ)) (hz : 0 < z)

/-- The selected positive rational endpoint evaluation has the same tail as the state excess. -/
theorem dyadicPositiveLastExitRationalEvent_zero_eval_eq_endpoint_excess (p : BrownianPath) :
    dyadicPositiveLastExitRationalEvals n c p 0 =
      dyadicLastExitEndpointExcess n c p := by
  let T := dyadicLastExitCeilingTime n (negativeLastExitTime p c)
  rw [show dyadicPositiveLastExitRationalEvals .. =
      - dyadicLastExitPathApproximation n _ p 0  by
      simp only [dyadicPositiveLastExitRationalEvals, brownianPathRationalEvals]
      apply congrArg Neg.neg
      apply congrArg _
      apply Subtype.ext
      norm_num, show dyadicLastExitPathApproximation n _ p 0 = p T + (c : ℝ) by simp [dyadicLastExitPathApproximation, shiftPathAddConstant, T]]
  grind [dyadicLastExitEndpointExcess, conditionedPositiveStateAt]

include hP hν hc in
/-- The cell-sum event that the selected future starts at least `δ` above the barrier has
probability tending to zero. -/
theorem tendsto_measureReal_dyadicPositiveLastExitRationalEvent_zero_eval_ge (hB : IsBrownianReal (fun t p => p t) B) (hδ : 0 < δ) :
    Tendsto
      (fun n => P.real (dyadicPositiveLastExitRationalEvent n c
        {y | δ ≤ y 0})) atTop (𝓝 0) := by
  have hset n :
      dyadicPositiveLastExitRationalEvent n c {y | δ ≤ y 0} =
        {p | δ ≤ dyadicLastExitEndpointExcess n c p} := by
    simp [dyadicPositiveLastExitRationalEvent, dyadicPositiveLastExitRationalEvent_zero_eval_eq_endpoint_excess]
  exact (by
          have  := hP.2.1
          let E (n : ℕ) := {p | δ ≤ dyadicLastExitEndpointExcess n c p}
          have hY n : Measurable (dyadicLastExitEndpointExcess n c) := by
            change Measurable fun p => _ - _
            exact ((show Measurable _ by
                change Measurable fun z : _ => -(z.2 z.1)
                fun_prop).comp
              (((measurable_dyadicLastExitCeilingTime n).comp
                (measurable_negativeLastExitTime_joint.comp
                  ((measurable_const (a := (c : ℝ))).prodMk measurable_id))).prodMk
                    measurable_id)).sub measurable_const
          have hE n : MeasurableSet (E n) :=
            measurableSet_le measurable_const (hY n)
          have hYlim : ∀ᵐ p ∂P, Tendsto
              (fun n => dyadicLastExitEndpointExcess n c p) atTop (𝓝 0) := by
            filter_upwards [(ae_negativeConditionedLevelHitSet_nonempty_bddAbove hP hB hν hc)] with p hp
            show Tendsto (fun n => conditionedPositiveStateAt (dyadicLastExitCeilingTime n (negativeLastExitTime p (c : ℝ))) p - (c : ℝ)) atTop _
            have hstate : Tendsto
                (fun n => conditionedPositiveStateAt
                  (dyadicLastExitCeilingTime n (negativeLastExitTime p (c : ℝ))) p)
                atTop (𝓝 (c : ℝ)) := by
              grind [conditionedPositiveStateAt, neg_neg, (show Tendsto (fun n : ℕ => p (dyadicLastExitCeilingTime ..)) atTop _ by
                  let L  := negativeLastExitTime p (c : ℝ)
                  have hlast  := negativeLastExitTime_mem_of_nonempty_bddAbove _ hp.1 hp.2
                  let F (x : ℝ) := p ⟨max x 0, le_max_right ..⟩
                  have hcomp : Tendsto (fun n  => F (dyadicLastExitCeilingTime n L))
                      atTop (𝓝 (p L)) := by
                    rw [← show F L = p L by
                        change p _ = _
                        congr 1
                        exact Subtype.ext (max_eq_left L.property)]
                    exact ((show Continuous F by fun_prop).tendsto L).comp (dyadicLastExitCeilingTime_coe_tendsto L)
                  aesop).neg]
            simpa using (hstate.sub
              (tendsto_const_nhds : Tendsto _ atTop (𝓝 (c : ℝ))))
          have hflim : ∀ᵐ p ∂P, Tendsto
              (fun n => (E n).indicator (fun _ => (1 : ℝ)) p) atTop (𝓝 0) := by
            filter_upwards [hYlim] with p hp
            have hlt  :=
              hp.eventually (Iio_mem_nhds hδ)
            exact tendsto_const_nhds.congr' (show (fun n  => (E n).indicator _ p) =ᶠ[atTop]
                fun _ => (0 : ℝ) by
                filter_upwards [hlt] with n hn
                simp [E, not_le_of_gt hn]).symm
          have hbound n : ∀ᵐ p ∂P,
              ‖(E n).indicator (fun _ => (1 : ℝ)) p‖ ≤ 1 := by
            filter_upwards [] with p
            by_cases hp : p ∈ E n <;> simp [hp]
          have hIntegral : Tendsto
              (fun n => ∫ p, (E n).indicator (fun _ => (1 : ℝ)) p ∂P)
              atTop (𝓝 0) :=
            by
              simpa using (tendsto_integral_filter_of_norm_le_const
                 (Filter.Eventually.of_forall fun n => (measurable_const.indicator (hE n)).aestronglyMeasurable)
                ⟨1, Filter.Eventually.of_forall hbound⟩ hflim)
          aesop)

include hz in
/-- The reference kernel's time-zero coordinate is its starting state, in the sense of measures. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_initialIci (hB : IsBrownianReal (fun t p => p t) B) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real
      {y | δ ≤ y 0} = if δ ≤ z then 1 else 0 := by
  let K := brownianUpperConditionedReferenceFutureKernel B ν hν z
  have  :=
    isProbabilityMeasure_brownianBelowConditionedLaw B ν z hν hz hB
  have : IsProbabilityMeasure K := by
    dsimp [K]
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
    infer_instance
  have hzero : ∀ᵐ y ∂K, y 0 = z := by
    simpa [K] using  by
        rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
        have hEval : Measurable  fun q : BrownianPath =>
            brownianUpperConditionedPositiveRationalEvals z q  :=
          measurable_brownianUpperConditionedPositiveRationalEvals.comp
            (measurable_const.prodMk measurable_id)
        have hzero : MeasurableSet {y : ℚ → ℝ | _ = z} :=
          measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
        rw [ae_map_iff hEval.aemeasurable hzero]
        filter_upwards [brownianBelowConditionedLaw_eval_zero_ae B ν z hν hz hB]
          with q hq
        simp only [brownianUpperConditionedPositiveRationalEvals,
          brownianUpperConditionedPositivePath]
        aesop 
  by_cases hδz : δ ≤ z
  · have hset : {y  | δ ≤ y 0} =ᵐ[K] Set.univ := by
      filter_upwards [hzero] with y hy
      grind
    have hm  := measure_congr hset
    rw [measureReal_def, hm]
    simp [hδz]
  · have hset : {y  | δ ≤ y 0} =ᵐ[K]  ∅  := by
      filter_upwards [hzero] with y hy
      grind
    have hm : K {y  | δ ≤ y 0} = 0 := by
      rw [measure_congr hset]
      simp
    rw [measureReal_def, hm]
    simp [hδz]

/-- For every measurable finite-dimensional event on positive rational offsets, the real
probability under the reference kernel converges to its entrance probability as the start tends to
zero through positive values. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_projection_tendsto_entrance (hB : IsBrownianReal (fun t p => p t) B) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) {offsets : Fin n → ℚ} (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    Tendsto
      (fun z => (brownianUpperConditionedReferenceFutureKernel B ν hν z).real
        {y | (fun i => y (offsets i)) ∈ A})
      (𝓝[>] 0)
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i))))) A).toReal) := by
  classical
  let project : (ℚ → ℝ) → (Fin n → ℝ) := fun y i => y (offsets i)
  let C  := project ⁻¹' A
  let ts (i : Fin n) := Real.toNNReal (offsets i)
  have hMprob : IsProbabilityMeasure (volume.withDensity
                              (brownianEntranceFinitePDF ν n (brownianFirstHitElapsed n ts))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using lintegral_brownianEntranceFinitePDF_one ν hν n (brownianFirstHitElapsed_pos n ts (fun i => Real.toNNReal_pos.mpr (hoff i)) (by
                  intro i j hij
                  rw [← NNReal.coe_lt_coe,
                    Real.coe_toNNReal _ (hoff i).le,
                    Real.coe_toNNReal _ (hoff j).le]
                  exact_mod_cast hmono hij)) hQ
  rw [Filter.tendsto_iff_seq_tendsto]
  intro xs hxs
  rcases tendsto_nhdsWithin_iff.mp hxs with ⟨hxlim, hxpos⟩
  let ys (k : ℕ) := if 0 < xs k then xs k else 1
  have hfun : (fun k =>
      (brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).real C) =
      fun k => ((brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).map
        project A).toReal := by
    funext k
    rw [measureReal_def, Measure.map_apply (by fun_prop) hA]
  exact (show Tendsto
      (fun k => (brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).real C)
      atTop _ by
      exact hfun ▸ ((ENNReal.continuousAt_toReal (by simp)).tendsto.comp (brownianUpperConditionedReferenceFutureKernel_finite_projection_tendsto_entrance 1 n hν (hxlim.congr' (show (ys) =ᶠ[atTop] xs by
                                                                         filter_upwards [hxpos] with k hk
                                                                         grind).symm) hA hB hQ (by norm_num) hoff hmono (by grind)))).congr' (show (fun k =>
      (brownianUpperConditionedReferenceFutureKernel B ν hν _).real C) =ᶠ[atTop]
      fun k => (brownianUpperConditionedReferenceFutureKernel B ν hν _).real C by
      filter_upwards [hxpos] with k hk
      grind).symm

theorem exists_pos_radius_mem_nhdsWithin_zero
    {S : Set ℝ} (hS : S ∈ 𝓝[>] 0) :
    ∃ δ > 0, ∀ z, 0 < z → z < δ → z ∈ S := by
  rcases Metric.mem_nhdsWithin_iff.mp hS with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzd
  apply hball
  constructor
  · simpa [abs_of_pos hz] using hzd
  assumption

include hν

theorem conditionedH_positive_for_mixture (hx : 0 < x) : 0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  simp_all

/-- The avoidance weight is a subprobability weight, and it is positive precisely above the
barrier. -/
theorem lastExitAvoidanceFactor_bounds {c : ℝ} (hc : 0 < c) :
    0 ≤ lastExitAvoidanceFactor ν c x ∧ lastExitAvoidanceFactor ν c x ≤ 1 := by
  by_cases hcx : c < x
  · rw [lastExitAvoidanceFactor, ite_eq_left hcx]
    have hx  := lt_trans hc hcx
    have hxc  := sub_pos.mpr hcx
    have hden := conditionedH_positive_for_mixture hν hx
    have hnum := conditionedH_positive_for_mixture hν hxc
    constructor
    · positivity
    · rw [div_le_iff₀ hden]
      simpa using  by
          have hxy :=  sub_le_self x hc.le 
          simp only [conditionedH, ite_eq_right hν.ne']
          apply sub_le_sub_left
          simp_all 
  simp [lastExitAvoidanceFactor, hcx]

include hz in
/-- A positive-start reference-kernel event has probability between zero and one. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_bounds (hB : IsBrownianReal (fun t p => p t) B) :
    0 ≤ (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C ∧
      (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C ≤ 1 := by
  have  :=
    isProbabilityMeasure_brownianBelowConditionedLaw B ν z hν hz hB
  simp [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]

include hz in
/-- The positive-start reference kernel is a probability measure. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_univ (hB : IsBrownianReal (fun t p => p t) B) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real Set.univ = 1 := by
  have  :=
    isProbabilityMeasure_brownianBelowConditionedLaw B ν z hν hz hB
  simp [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]

/-- The real mass of a measurable event under the reference kernel is measurable in its start. -/
theorem measurable_brownianUpperConditionedReferenceFutureKernel_real (hC : MeasurableSet C) :
    Measurable  fun z  =>
      (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C  := ENNReal.measurable_toReal.comp
                                                                      (Kernel.measurable_coe _ hC)

include hP hc

/-- The finite-dimensional laws of the shifted path at the dyadic ceiling converge to the
entrance finite-dimensional law. The proof is a weighted-mixture estimate: near the barrier the
reference kernel is close to its entrance limit, while the total weight of endpoints away from the
barrier is the endpoint tail proved in `LastExitDyadicEndpointTail`. -/
theorem negativeConditionedDyadicLastExit_finiteProjection_tendsto_entrance {Q : Measure BrownianPath} [IsFiniteMeasure P] (hB : IsBrownianReal (fun t p => p t) B) (hQ : IsNegativeConditionedBrownianLaw ν Q) (ncoord : ℕ) {offsets : Fin ncoord → ℚ} (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) {A : Set (Fin ncoord → ℝ)} (hA : MeasurableSet A) :
    Tendsto
      (fun n => P.real (dyadicPositiveLastExitRationalEvent n c
        {y | (fun i => y (offsets i)) ∈ A}))
      atTop
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν ncoord
        (brownianFirstHitElapsed ncoord
          (fun i => Real.toNNReal (offsets i))))) A).toReal) := by
  classical
  let := hP.2.1
  let project : (ℚ → ℝ) → (Fin ncoord → ℝ) := fun y i => y (offsets i)
  let C  := project ⁻¹' A
  have hCeq : C = {y | (fun i => y (offsets i)) ∈ A} := rfl
  have hproject : Measurable project :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (offsets i))
  have hC  := hA.preimage hproject
  let ts : Fin ncoord → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds  := brownianFirstHitElapsed ncoord ts
  have hts0 : ∀ i, 0 < ts i := fun i => Real.toNNReal_pos.mpr (hoff i)
  have htsmono : StrictMono ts := by
    intro i j hij
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le,
      Real.coe_toNNReal _ (hoff j).le]
    exact_mod_cast hmono hij
  have hds : ∀ i, 0 < ds i := fun i => brownianFirstHitElapsed_pos ncoord ts hts0 htsmono i
  let M  :=
    volume.withDensity (brownianEntranceFinitePDF ν ncoord ds)
  have hMprob : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    grind [withDensity_apply, MeasurableSet.univ, setLIntegral_univ, lintegral_brownianEntranceFinitePDF_one]
  let := hMprob
  let q  := M.real A
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    exact (measureReal_mono (subset_univ A)
(by simp)).trans_eq (by simp)
  let cell : ℕ → ℕ → Set BrownianPath := fun m k =>
    dyadicLastExitCellEvent m c Set.univ k
  let hit : ℕ → ℕ → Set BrownianPath := fun m k =>
    conditionedPositiveHistoryHitsOnInterval
      (dyadicLastExitCellStartTime m k) (dyadicLastExitCellEndTime m k) c
  let endpoint : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
    conditionedPositiveStateAt (dyadicLastExitCellEndTime m k) p
  let weight : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
    lastExitAvoidanceFactor ν c (endpoint m k p)
  let kernelProb : ℝ → ℝ := fun z =>
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C
  let w : ℕ → ℕ → ℝ := fun m k => P.real (cell m k)
  let r : ℕ → ℕ → ℝ := fun m k =>
    ∫ p in hit m k, weight m k p * kernelProb (endpoint m k p - c) ∂P
  have hcellMeas (m k : ℕ) : MeasurableSet (cell m k) := by
    grind [measurableSet_dyadicLastExitCellEvent, MeasurableSet.univ]
  have hcellDisj (m : ℕ) : Pairwise (Disjoint on cell m) := fun k j hne => pairwiseDisjoint_dyadicLastExitCellEvent m c Set.univ hne
  have hcellUnion (m : ℕ) : (⋃ k, cell m k) = Set.univ := by
    rw [iUnion_dyadicLastExitCellEvent]
    rfl
  have hfilLe (t : ℝ≥0) :
      conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := by
    refine iSup_le fun s => iSup_le fun _ => ?_
    exact (measurable_conditionedPositiveProcessValue s).comap_le
  have hHitMeas (m k : ℕ) : MeasurableSet (hit m k) := hfilLe (dyadicLastExitCellEndTime m k) _
                                                   (measurableSet_conditionedPositiveHistoryHitsOnInterval _ _)
  have hcellMeasureTsum (m : ℕ) :
      (∑' k, P (cell m k)) = P Set.univ := by
    rw [← measure_iUnion (hcellDisj m) (hcellMeas m), hcellUnion]
  have hwSummable (m : ℕ) : Summable (w m) := by
    apply ENNReal.summable_toReal
    simp_all
  have hwTsum (m : ℕ) : ∑' k, w m k = 1 := by
    exact ((ENNReal.tsum_toReal_eq fun k => measure_ne_top P (cell m k)).symm.trans (by rw [hcellMeasureTsum])).trans (by simp)
  have hweightIntegral (m k : ℕ) :
      w m k = ∫ p in hit m k, weight m k p ∂P := by
    have hformula := negativeConditionedDyadicLastExitCell_test_measure (c := c) (C := Set.univ) hP MeasurableSet.univ hB hν hc m k
    have hpoint : ∀ p ∈ hit m k,
        weight m k p *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (endpoint m k p - c)).real Set.univ = weight m k p := by
      grind [lastExitAvoidanceFactor, brownianUpperConditionedReferenceFutureKernel_real_univ]
    calc
      w m k = P.real (cell m k) := rfl
      _ = ∫ p in hit m k, weight m k p ∂P := by
        rw [show P.real (cell m k) =
        ∫ p in hit m k, weight m k p *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (endpoint m k p - c)).real Set.univ ∂P by assumption]
        exact setIntegral_congr_fun (by measurability) fun p hp => hpoint p hp
  have hkernelMeas : Measurable kernelProb := by
    apply measurable_brownianUpperConditionedReferenceFutureKernel_real <;> assumption
  have hweightMeas (m k : ℕ) : Measurable (weight m k) := (measurable_lastExitAvoidanceFactor ν c).comp
                                                      (by fun_prop)
  have hweightBound (m k : ℕ) (p : BrownianPath) :
      0 ≤ weight m k p ∧ weight m k p ≤ 1 := lastExitAvoidanceFactor_bounds hν hc
  have hrIntegrable (m k : ℕ) :
      Integrable (fun p => weight m k p * kernelProb (endpoint m k p - c)) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with p
    by_cases hx : c < endpoint m k p
    · have hz  := sub_pos.mpr hx
      have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds (B := B) (ν := ν) (z := endpoint m k p - c) hν C hz hB
      have ha := hweightBound m k p
      change ‖weight m k p * kernelProb (endpoint m k p - c)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 hg.1)]
      bound
    · have ha : weight m k p = 0 := by
        simp [weight, lastExitAvoidanceFactor, le_of_not_gt hx]
      simp [ha]
  have hwIntegrable (m k : ℕ) : Integrable (weight m k) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with p
    grind [Real.norm_eq_abs]
  have hrLeW (m k : ℕ) : r m k ≤ w m k := by
    rw [hweightIntegral]
    exact setIntegral_mono_on (hrIntegrable m k).integrableOn
      (hwIntegrable m k).integrableOn
      (hHitMeas m k)
      fun p _ => by
       by_cases hx : c < endpoint m k p
       · grind [brownianUpperConditionedReferenceFutureKernel_real_bounds, mul_le_of_le_one_right]
       · simp [show weight m k p = 0 by simp [weight, lastExitAvoidanceFactor, le_of_not_gt hx]]
  have hrNonneg (m k : ℕ) : 0 ≤ r m k := by
    have hmeasure := negativeConditionedDyadicLastExitCell_test_measure (c := c) (C := C) hP hC hB hν hc m k
    rw [show negativeConditionedLastExitTimeCell
        (dyadicLastExitCellStartTime m k) (dyadicLastExitCellEndTime m k) c ∩
          dyadicLastExitCellFutureEvent m k c C =
        dyadicLastExitCellEvent m c C k by rfl] at hmeasure
    change 0 ≤ ∫ p in hit m k,
      weight m k p * kernelProb (endpoint m k p - c) ∂P
    rw [← show P.real (dyadicLastExitCellEvent m c C k) =
        ∫ p in hit m k, weight m k p * kernelProb (endpoint m k p - c) ∂P by assumption]
    positivity
  have hrSummable (m : ℕ) : Summable (r m) := by
    refine Summable.of_nonneg_of_le (hrNonneg m) (hrLeW m) (hwSummable m)
  have hrTsumEq (m : ℕ) :
      (∑' k, r m k) =
        P.real (dyadicPositiveLastExitRationalEvent m c C) := by
    grind [negativeConditionedDyadicLastExitEvent_measure_eq_tsum]
  have hkernelLimit :=
    brownianUpperConditionedReferenceFutureKernel_real_projection_tendsto_entrance (B := B) (Q := Q) (ν := ν) (offsets := offsets) (A := A) ncoord hν hB hQ hoff hmono hA
  have htailLimit (δ : ℝ) (hδ : 0 < δ)  := tendsto_measureReal_dyadicPositiveLastExitRationalEvent_zero_eval_ge (c := c) hP hν hc δ hB hδ
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε  := (q - a) / 4
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hball : Set.Ioo (q - ε) (q + ε) ∈ 𝓝 q :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hnearEvent := hkernelLimit.eventually hball
    obtain ⟨δ, hδ, hnear⟩ := exists_pos_radius_mem_nhdsWithin_zero hnearEvent
    let tailWeight : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
      weight m k p * (if δ ≤ endpoint m k p - c then 1 else 0)
    let tail : ℕ → ℕ → ℝ := fun m k => ∫ p in hit m k, tailWeight m k p ∂P
    have htailWeightMeas (m k : ℕ) : Measurable (tailWeight m k) := by
      apply (hweightMeas m k).mul
      apply Measurable.ite (measurableSet_le measurable_const
        (by fun_prop))
      · exact measurable_const
      · exact measurable_const
    have htailWeightInt (m k : ℕ) : Integrable (tailWeight m k) P := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards [] with p
      grind [Real.norm_eq_abs]
    have htailCellEq (m k : ℕ) :
        tail m k = P.real (dyadicLastExitCellEvent m c {y | δ ≤ y 0} k) := by
      let D : Set (ℚ → ℝ) := {y | δ ≤ y 0}
      have hformula := negativeConditionedDyadicLastExitCell_test_measure (c := c) (C := D) hP (measurableSet_le measurable_const (measurable_pi_apply 0)) hB hν hc m k
      have hpoint : ∀ p ∈ hit m k,
          weight m k p *
            (brownianUpperConditionedReferenceFutureKernel B ν hν
              (endpoint m k p - c)).real D = tailWeight m k p := by
        grind [lastExitAvoidanceFactor, brownianUpperConditionedReferenceFutureKernel_real_initialIci]
      have hformula' :
          P.real (dyadicLastExitCellEvent m c D k) =
            ∫ p in hit m k, tailWeight m k p ∂P := by
        simpa [D, dyadicLastExitCellEvent, dyadicLastExitCellFutureEvent] using
          (hformula.trans (setIntegral_congr_fun (hHitMeas m k) hpoint))
      exact hformula'.symm
    have htailNonneg (m k : ℕ) : 0 ≤ tail m k := by
      rw [htailCellEq]
      exact measureReal_nonneg
    have htailLeW (m k : ℕ) : tail m k ≤ w m k := by
      rw [htailCellEq]
      exact measureReal_mono
        (by
          intro p hp
          exact ⟨hp.1, Set.mem_univ _⟩)
        (by simp)
    have htailSummable (m : ℕ)  :=
      Summable.of_nonneg_of_le (htailNonneg m) (htailLeW m) (hwSummable m)
    have htailTsumEq (m : ℕ) :
        (∑' k, tail m k) =
          P.real (dyadicPositiveLastExitRationalEvent m c
            {y | δ ≤ y 0}) := by
      exact Eq.trans (by
              apply tsum_congr
              intro k
              have hformula := negativeConditionedDyadicLastExitCell_test_measure (c := c) (C := {y | δ ≤ y 0}) hP (measurableSet_le measurable_const (measurable_pi_apply 0)) hB hν hc m k
              exact (htailCellEq m k).trans (by grind [dyadicLastExitCellEvent])) (negativeConditionedDyadicLastExitEvent_measure_eq_tsum m c {y | δ ≤ y 0} hP hB hν hc (measurableSet_le measurable_const (measurable_pi_apply 0))).symm
    have htailTendsto : Tendsto (fun m => ∑' k, tail m k) atTop (𝓝 0) := by
      simpa only [htailTsumEq] using htailLimit δ hδ
    have hlocal (m k : ℕ) :
        (q - ε) * w m k - tail m k ≤ r m k := by
      have hpoint : ∀ p ∈ hit m k,
          (q - ε) * weight m k p - tailWeight m k p ≤
            weight m k p * kernelProb (endpoint m k p - c) := by
        intro p hp
        have ha := hweightBound m k p
        by_cases hx : c < endpoint m k p
        · let z := endpoint m k p - c
          have hz : 0 < z := sub_pos.mpr hx
          by_cases hzd : z < δ
          · have hval := hnear z hz hzd
            have hval' : q - ε < kernelProb z ∧ kernelProb z < q + ε := by
              simp only [Set.mem_ofPred_eq] at hval
              simpa only [kernelProb, hCeq] using hval
            have hzero : tailWeight m k p = 0 := by
              simp [tailWeight, z, not_le_of_gt hzd]
            rw [hzero]
            have hgap : 0 ≤ kernelProb z - (q - ε) := by linarith [hval.1]
            have hmul : (q - ε) * weight m k p ≤
                weight m k p * kernelProb z := by
              linarith only [mul_nonneg ha.1 hgap]
            simpa [z, mul_comm] using hmul
          · have hdz  := le_of_not_gt hzd
            have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds (B := B) (ν := ν) (z := z) hν C hz hB
            have ht : tailWeight m k p = weight m k p := by
              simp [tailWeight, z, hdz]
            rw [ht]
            linarith only [mul_nonneg ha.1 (by linarith only [hq1, hε] : (0 : ℝ) ≤ 1 + ε - q),
              mul_nonneg ha.1 hg.1]
        · have hzero : weight m k p = 0 := by
            simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
          have htailzero : tailWeight m k p = 0 := by
            have hnot : ¬ δ ≤ endpoint m k p - c := by
              intro hbad
              linarith
            simp [tailWeight, hnot]
          simp [hzero, htailzero]
      have hlin := setIntegral_mono_on
        (((hwIntegrable m k).const_mul (q - ε)).sub (by fun_prop)).integrableOn
        (hrIntegrable m k).integrableOn
        (hHitMeas m k)
        hpoint
      simpa [show (∫ p in hit m k, (q - ε) * weight m k p - tailWeight m k p ∂P) =
            (q - ε) * w m k - tail m k by
          rw [integral_sub (((hwIntegrable m k).const_mul (q - ε)).integrableOn)
            (htailWeightInt m k).integrableOn, integral_const_mul, hweightIntegral], r, tail] using hlin
    have hsumLower (m : ℕ) :
        q - ε - (∑' k, tail m k) ≤ ∑' k, r m k := by
      have hpoint  := hlocal m
      have hscaled  :=
        (hwSummable m).mul_left (q - ε)
      have hsum := (hscaled.sub (htailSummable m)).tsum_le_tsum hpoint (hrSummable m)
      rw [hscaled.tsum_sub (htailSummable m), (hwSummable m).tsum_mul_left (q - ε),
        hwTsum m] at hsum
      linarith
    have heventuallyTail : ∀ᶠ m : ℕ in atTop, (∑' k, tail m k) < ε := by
      have := htailTendsto.eventually (Iio_mem_nhds hε)
      simpa using this
    have heventuallyR : ∀ᶠ m : ℕ in atTop,
        a < P.real (dyadicPositiveLastExitRationalEvent m c C) := by
      filter_upwards [heventuallyTail] with m hm
      rw [← hrTsumEq m]
      have h := hsumLower m
      dsimp [ε] at hε hm h ⊢
      linarith only [h, hm, hε]
    assumption
  · intro a ha
    let ε  := (a - q) / 4
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hball : Set.Ioo (q - ε) (q + ε) ∈ 𝓝 q :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hnearEvent := hkernelLimit.eventually hball
    obtain ⟨δ, hδ, hnear⟩ := exists_pos_radius_mem_nhdsWithin_zero hnearEvent
    let tailWeight : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
      weight m k p * (if δ ≤ endpoint m k p - c then 1 else 0)
    let tail : ℕ → ℕ → ℝ := fun m k => ∫ p in hit m k, tailWeight m k p ∂P
    have htailWeightMeas (m k : ℕ) : Measurable (tailWeight m k) := by
      apply (hweightMeas m k).mul
      apply Measurable.ite (measurableSet_le measurable_const
        (by fun_prop)) <;> exact measurable_const
    have htailWeightInt (m k : ℕ) : Integrable (tailWeight m k) P := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards [] with p
      have ha := hweightBound m k p
      by_cases hz : δ ≤ endpoint m k p - c <;>
        simp [tailWeight, hz, Real.norm_eq_abs, abs_of_nonneg ha.1, ha.2]
    have htailCellEq (m k : ℕ) :
        tail m k = P.real (dyadicLastExitCellEvent m c {y | δ ≤ y 0} k) := by
      let D : Set (ℚ → ℝ) := {y | δ ≤ y 0}
      have hformula := negativeConditionedDyadicLastExitCell_test_measure (c := c) (C := D) hP (measurableSet_le measurable_const (measurable_pi_apply 0)) hB hν hc m k
      have hpoint : ∀ p ∈ hit m k,
          weight m k p *
            (brownianUpperConditionedReferenceFutureKernel B ν hν
              (endpoint m k p - c)).real D = tailWeight m k p := by
        intro p hp
        by_cases hx : c < endpoint m k p
        · have hz  := sub_pos.mpr hx
          rw [brownianUpperConditionedReferenceFutureKernel_real_initialIci (B := B) (ν := ν) (z := endpoint m k p - c) hν δ hz hB]
        · have hzero : weight m k p = 0 := by
            simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
          have hnot : ¬ δ ≤ endpoint m k p - c := by
            intro hbad
            linarith [le_of_not_gt hx, hδ]
          simp [hzero, tailWeight, hnot]
      have hformula' :
          P.real (dyadicLastExitCellEvent m c D k) =
            ∫ p in hit m k, tailWeight m k p ∂P := by
        simpa [D, dyadicLastExitCellEvent, dyadicLastExitCellFutureEvent] using
          (hformula.trans (setIntegral_congr_fun (hHitMeas m k) hpoint))
      exact hformula'.symm
    have htailNonneg (m k : ℕ) : 0 ≤ tail m k := by
      rw [htailCellEq]
      exact measureReal_nonneg
    have htailLeW (m k : ℕ) : tail m k ≤ w m k := by
      rw [htailCellEq]
      exact measureReal_mono
        (by
          intro p hp
          exact ⟨hp.1, Set.mem_univ _⟩)
        (by simp)
    have htailSummable (m : ℕ)  :=
      Summable.of_nonneg_of_le (htailNonneg m) (htailLeW m) (hwSummable m)
    have htailTsumEq (m : ℕ) :
        (∑' k, tail m k) =
          P.real (dyadicPositiveLastExitRationalEvent m c
            {y | δ ≤ y 0}) := by
      exact Eq.trans (by
              apply tsum_congr
              intro k
              have hformula := negativeConditionedDyadicLastExitCell_test_measure (c := c) (C := {y | δ ≤ y 0}) hP (measurableSet_le measurable_const (measurable_pi_apply 0)) hB hν hc m k
              exact (htailCellEq m k).trans (by simpa [dyadicLastExitCellEvent, dyadicLastExitCellFutureEvent] using hformula)) (negativeConditionedDyadicLastExitEvent_measure_eq_tsum m c {y | δ ≤ y 0} hP hB hν hc (measurableSet_le measurable_const (measurable_pi_apply 0))).symm
    have htailTendsto : Tendsto (fun m => ∑' k, tail m k) atTop (𝓝 0) := by
      simpa only [htailTsumEq] using htailLimit δ hδ
    have hlocalUpper (m k : ℕ) :
        r m k ≤ (q + ε) * w m k + tail m k := by
      have hpoint : ∀ p ∈ hit m k,
          weight m k p * kernelProb (endpoint m k p - c) ≤
            (q + ε) * weight m k p + tailWeight m k p := by
        intro p hp
        have ha := hweightBound m k p
        by_cases hx : c < endpoint m k p
        · let z := endpoint m k p - c
          have hz : 0 < z := sub_pos.mpr hx
          by_cases hzd : z < δ
          · have hval := hnear z hz hzd
            have hval' : q - ε < kernelProb z ∧ kernelProb z < q + ε := by
              simp only [Set.mem_ofPred_eq] at hval
              simpa only [kernelProb, hCeq] using hval
            have hzero : tailWeight m k p = 0 := by
              simp [tailWeight, z, not_le_of_gt hzd]
            rw [hzero]
            have hgap : 0 ≤ (q + ε) - kernelProb z := by linarith [hval'.2]
            have hmul : weight m k p * kernelProb z ≤
                (q + ε) * weight m k p := by
              linarith only [mul_nonneg ha.1 hgap]
            simpa [z, mul_comm] using hmul
          · have hdz  := le_of_not_gt hzd
            have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds (B := B) (ν := ν) (z := z) hν C hz hB
            have ht : tailWeight m k p = weight m k p := by
              simp [tailWeight, z, hdz]
            rw [ht]
            linarith only [mul_le_of_le_one_right ha.1 hg.2,
              mul_nonneg ha.1 (by linarith only [hq0, hε] : (0 : ℝ) ≤ q + ε)]
        · have hzero : weight m k p = 0 := by
            simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
          have htailzero : tailWeight m k p = 0 := by
            have hnot : ¬ δ ≤ endpoint m k p - c := by
              intro hbad
              linarith [le_of_not_gt hx, hδ]
            simp [tailWeight, hnot]
          simp [hzero, htailzero]
      have hlin := setIntegral_mono_on (hrIntegrable m k).integrableOn
        (((hwIntegrable m k).const_mul (q + ε)).add
          (by fun_prop)).integrableOn
        (hHitMeas m k)
        hpoint
      simpa [show (∫ p in hit m k,
            (q + ε) * weight m k p + tailWeight m k p ∂P) =
              (q + ε) * w m k + tail m k by
          rw [integral_add (((hwIntegrable m k).const_mul (q + ε)).integrableOn)
            (htailWeightInt m k).integrableOn, integral_const_mul, hweightIntegral], r, tail] using hlin
    have hsumUpper (m : ℕ) :
        (∑' k, r m k) ≤ q + ε + (∑' k, tail m k) := by
      have hscaled  :=
        (hwSummable m).mul_left (q + ε)
      have hrightSummable  :=
        hscaled.add (htailSummable m)
      have hsum := (hrSummable m).tsum_le_tsum (hlocalUpper m) hrightSummable
      rw [hscaled.tsum_add (htailSummable m), (hwSummable m).tsum_mul_left (q + ε),
        hwTsum m] at hsum
      linarith
    have heventuallyTail : ∀ᶠ m : ℕ in atTop, (∑' k, tail m k) < ε := by
      simpa using htailTendsto.eventually (Iio_mem_nhds hε)
    have heventuallyR : ∀ᶠ m : ℕ in atTop,
        P.real (dyadicPositiveLastExitRationalEvent m c C) < a := by
      filter_upwards [heventuallyTail] with m hm
      rw [← hrTsumEq m]
      have h := hsumUpper m
      dsimp [ε] at hε hm h ⊢
      linarith only [h, hm, hε]
    simpa only [hCeq] using heventuallyR

end DOZZ.Proofs
