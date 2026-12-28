module

public import DOZZ.Brownian.LastExitConditionalAvoidanceAllStates
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.Brownian.LastExitReferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.Probability.BrownianMotion.Basic
public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DOZZ.Brownian.Lateral.LawUniqueness
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Topology Filter TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {ν : ℝ} {Ω' : Type*} {P : Measure BrownianPath} [MeasurableSpace Ω]
  {B : Measure BrownianPath} [MeasurableSpace Ω'] {x : ℝ} [SFinite B]
  (hP : IsNegativeConditionedBrownianLaw ν P) {P' : Measure Ω'} {t γ a α : ℝ} (hν : 0 < ν)
  {c : ℝ≥0} {Z : Ω → Measure ℝ} {B' : Ω' → BrownianPath × BrownianPath} (hx : 0 < x)
  {Z' : Ω' → Measure ℝ} (hc : 0 < (c : ℝ)) (ht : 0 < t) (hData' : IsReflectionData P' γ α B' Z')

include hP hc in
/-- For a deterministic-time history event, the joint probability of future avoidance and an
arbitrary measurable recentered rational-future event factors through the current state. -/
theorem conditionedPositiveHistory_avoidance_shift_setIntegral [IsFiniteMeasure P] (hB : IsBrownianReal (fun t p => p t) B) {t : ℝ≥0} (ht : 0 < (t : ℝ)) {C : Set (ℚ → ℝ)} (hC : MeasurableSet C) {A : Set BrownianPath} (hA : MeasurableSet[conditionedPositiveNaturalFiltration t] A) :
    (∫ p in A, (conditionedPositiveFutureRationalAvoidance t c).indicator
      (fun p => lastExitShiftedFutureTest c C
        (conditionedPositiveFutureRationalEvals t p)) p ∂P) =
      (∫ p in A, lastExitAvoidanceFactor ν c
        (conditionedPositiveStateAt t p) *
        (brownianUpperConditionedReferenceFutureKernel B ν hν
          (conditionedPositiveStateAt t p - c)).real C ∂P) := by
  classical
  let eval  := conditionedPositiveFutureRationalEvals t
  let shift := lastExitRationalShift c
  let shiftedEval (p : BrownianPath) := shift (eval p)
  let avoid  := conditionedPositiveFutureRationalAvoidance t c
  let f : BrownianPath → ℝ := fun p => avoid.indicator
    (fun p => lastExitShiftedFutureTest c C (eval p)) p
  have heval  := measurable_conditionedPositiveFutureRationalEvals t
  have havoid : MeasurableSet avoid := by
    apply MeasurableSet.iInter
    intro q
    by_cases hq : 0 < q
    · simp only [conditionedPositiveFutureAvoidanceCoordinate]
      measurability
    simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
  have hset : @MeasurableSet BrownianPath ContinuousMap.measurableSpace
      (avoid ∩ shiftedEval ⁻¹' C) := havoid.inter (hC.preimage ((show Measurable shift by
                                                     apply measurable_pi_iff.mpr
                                                     intro r
                                                     exact (measurable_pi_apply r).sub measurable_const).comp heval))
  have hfInt : Integrable f P := by
    rw [show f = (avoid ∩ shiftedEval ⁻¹' C).indicator (fun _ => (1 : ℝ)) by
        funext p
        by_cases hp : p ∈ avoid
        · by_cases hq : shiftedEval p ∈ C
          · simp_all [f, shiftedEval, shift, lastExitShiftedFutureTest]
          simp [f, shiftedEval, shift, hq, lastExitShiftedFutureTest]
        simp [f, hp]]
    fun_prop
  have hm : conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := iSup_le fun s => iSup_le fun _ => (measurable_conditionedPositiveProcessValue s).comap_le
  exact (setIntegral_condExp hm hfInt hA).symm.trans (setIntegral_congr_ae (by measurability)
    ((conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift hP hB ht hν hc hC).mono fun p hp _ => hp))

/-- A positive conditioned path visits `c` in the closed interval `[a,b]`. -/
def conditionedPositiveHistoryHitsOnInterval (a b c : ℝ≥0) : Set BrownianPath :=
  {p | ∃ u : ℝ≥0, a ≤ u ∧ u ≤ b ∧ conditionedPositiveStateAt u p = c}

/-- A compact-interval barrier hit is determined measurably by the history through its right
endpoint. -/
theorem measurableSet_conditionedPositiveHistoryHitsOnInterval (a b : ℝ≥0) :
    MeasurableSet[conditionedPositiveNaturalFiltration b]
      (conditionedPositiveHistoryHitsOnInterval a b c) := by
  let K := {u : ℝ // a ≤ u ∧ u ≤ b}
  let τ : K → ℝ≥0 := fun u => ⟨u.1, le_trans a.property u.2.1⟩
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp
      (isCompact_Icc (a := (a : ℝ)) (b := (b : ℝ)))
  let  := conditionedPositiveNaturalFiltration b
  let H : Set C(K, ℝ) := {f | ∃ u , f u = c}
  let V : Set C(K, ℝ) := {f | MapsTo f Set.univ  {(c : ℝ)}ᶜ }
  have hHV : H = Vᶜ := by
    ext f
    simp [H, V]
  rw [show conditionedPositiveHistoryHitsOnInterval a b c = (fun p =>
                       ⟨fun u => conditionedPositiveStateAt (τ u) p,
                         (p.continuous.neg).comp (by fun_prop)⟩) ⁻¹' H by
      ext p
      constructor
      · rintro ⟨u, hau, hub, hval⟩
        aesop
      · rintro ⟨u, hval⟩
        refine ⟨τ u, NNReal.coe_le_coe.mp u.2.1, NNReal.coe_le_coe.mp u.2.2, ?_⟩
        assumption]
  exact (hHV ▸ (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
            (isOpen_compl_iff.mpr isClosed_singleton)).isClosed_compl).measurableSet.preimage (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      apply Measurable.of_comap_le
      exact le_iSup_of_le (τ u) (le_iSup_of_le (NNReal.coe_le_coe.mp u.2.2) le_rfl))

/-- A positive rational future stays strictly positive and approaches zero somewhere. For a
continuous positive path this records a real-time touch of the boundary. -/
def brownianPositiveRationalTouchZero : Set (ℚ → ℝ) :=
  {y | (∀ r : ℚ, 0 < (r : ℝ) → 0 < y r) ∧
    ∀ n : ℕ, ∃ r : ℚ, 0 < (r : ℝ) ∧ y r < 1 / ((n : ℝ) + 1)}

theorem measurableSet_brownianPositiveRationalTouchZero :
    MeasurableSet brownianPositiveRationalTouchZero := by
  change MeasurableSet
    ({y  | _} : _)
  measurability

/-- The Brownian reference future started at any positive state has zero mass on rational
survival accompanied by a real-time boundary touch. -/
theorem brownianUpperConditionedReferenceFutureKernel_measure_touchZero (hB : IsBrownianReal (fun t p => p t) B) (ha : 0 < a) :
    brownianUpperConditionedReferenceFutureKernel B ν hν a
      brownianPositiveRationalTouchZero = 0 := by
  classical
  let D  := driftedBrownianPath (-ν)
  let eval  :=
    brownianUpperConditionedPositiveRationalEvals a
  let A  := eval ⁻¹' brownianPositiveRationalTouchZero
  have hD : Measurable D := continuous_driftedBrownianPath.measurable.comp
    ((measurable_const (a := -ν)).prodMk measurable_id)
  have hEval : Measurable eval :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp
      (measurable_const.prodMk measurable_id)
  have hA : MeasurableSet A :=
    measurableSet_brownianPositiveRationalTouchZero.preimage hEval
  let _ := noAtoms_brownianMaximumReferenceLaw (ν := ν)
  have hsubset : D ⁻¹' A ⊆ {p | driftedBrownianMaximum ν p = a} := by
    intro p hp
    have hrat (r : ℚ) : ∀ hr : 0 < (r : ℝ),
        D p ⟨(r : ℝ), hr.le⟩ < a := by
      intro hr
      have h := hp.1 r hr
      change 0 < a - D p ⟨max .., le_max_right ..⟩ at h
      grind
    have hweak (t : ℝ≥0) : ((D p) : BrownianPath) t ≤ a := by
        by_contra hnot
        have hgt : a < _ := lt_of_not_ge hnot
        let F (s : ℝ) := ((D p) : BrownianPath) ⟨max s 0, le_max_right ..⟩
        have hF_eval s hs : F s = ((D p) : BrownianPath) ⟨s, hs⟩ := by
          grind
        have hopen : IsOpen (F ⁻¹' Set.Ioi a) := isOpen_Ioi.preimage (by fun_prop)
        have htmem : (t : ℝ) ∈ F ⁻¹' Set.Ioi a := by
          rw [Set.mem_preimage, hF_eval (t : ℝ) t.property]
          assumption
        by_cases htpos : 0 < (t : ℝ)
        · obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioi.inter hopen) ⟨t, htpos, htmem⟩
          grind
        · have ht0 : t = 0 := by
            simp_all
          subst t
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds htmem)
          obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ by positivity)
          have hFr : a < _ := hball (Metric.mem_ball.mpr (by
              change ‖(r : ℝ) - 0‖ < δ
              grind [Real.norm_eq_abs]))
          grind
    have hbound : BddAbove (Set.range (D p)) :=
      ⟨a, fun z hz => by grind⟩
    have hsup : driftedBrownianMaximum ν p =
        sSup (Set.range fun t : ℝ≥0 => D p t) := by
      unfold driftedBrownianMaximum
      simp [D, driftedBrownianPath, sub_eq_add_neg]
    have hle : driftedBrownianMaximum ν p ≤ a := by
      grind [csSup_le, Set.range_nonempty]
    have hge : a ≤ driftedBrownianMaximum ν p := by
      by_contra hnot
      have hMa : sSup (Set.range (D p)) < a := by
        linarith
      let gap  := a - sSup (Set.range (D p))
      have hgap : 0 < gap := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / gap)
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hinv : 1 / ((n : ℝ) + 1) < gap := by
        apply (div_lt_iff₀ hn1).2
        have hncast : (1 / gap) < n + 1 := by
          linarith
        exact Eq.trans_lt (by field_simp) ((mul_lt_mul_of_pos_right hncast hgap).trans_eq (by ring))
      obtain ⟨r, hr, hnear⟩ := hp.2 n
      have hEval : eval (D p) r = a - D p ⟨r, hr.le⟩ := by
        simp [eval, brownianUpperConditionedPositiveRationalEvals,
          brownianUpperConditionedPositivePath, max_eq_left hr.le]
      have hDs  :=
        le_csSup hbound (Set.mem_range_self ⟨(r : ℝ), hr.le⟩)
      grind
    grind
  have hlaw : brownianBelowConditionedLaw B ν a A = 0 := by
    rw [brownianBelowConditionedLaw, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hD hA, Measure.restrict_apply (hD hA)]
    have hsmall : B (_ ∩ {p | ∀ t : _, D p t < a}) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_mono_null hsubset (by
                    have hsingle := congrArg (fun m : Measure ℝ => m {a}) (brownianPath_globalMaximum_map hν hB)
                    rw [Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum hν hB) (measurableSet_singleton a)] at hsingle
                    simpa only [Set.preimage, mem_singleton_iff, measure_singleton] using hsingle))
    grind
  grind [brownianUpperConditionedReferenceFutureKernel_apply_conditioned, Measure.map_apply, measurableSet_brownianPositiveRationalTouchZero]

/-- Strict rational future avoidance together with a rational future approaching the barrier. -/
def conditionedPositiveFutureAvoidanceTouchEvent (t c : ℝ≥0) : Set BrownianPath :=
  conditionedPositiveFutureRationalAvoidance t c ∩
    (fun p => lastExitRationalShift (c : ℝ)
      (conditionedPositiveFutureRationalEvals t p)) ⁻¹'
        brownianPositiveRationalTouchZero

/-- Under rational avoidance, a real-time future hit forces the shifted rational future to
approach zero. -/
theorem conditionedPositiveFutureAvoidance_hit_implies_touch {t : ℝ≥0} {p : BrownianPath} (hp : p ∈ conditionedPositiveFutureRationalAvoidance t c) (hHit : ∃ u , t < u ∧ p u = -c) :
    p ∈ conditionedPositiveFutureAvoidanceTouchEvent t c := by
  rcases hHit with ⟨u, htu, hpu⟩
  have hsreal : 0 < (u : ℝ) - (t : ℝ) :=
    sub_pos.mpr (by assumption)
  let s : ℝ≥0 := ⟨(u : ℝ) - (t : ℝ), hsreal.le⟩
  have hs  := hsreal
  have hts : t + s = u := by
    apply Subtype.ext
    change (t : ℝ) + (_ - _) = (u : ℝ)
    ring
  have hpathHit : conditionedPositiveFuturePath t p s = c := by
    change - _  = _
    grind
  have havoid (r : ℚ) (hr : 0 < (r : ℝ)) :
      (c : ℝ) < conditionedPositiveFutureRationalEvals t p r := by
    simpa [conditionedPositiveFutureAvoidanceCoordinate, hr] using  (Set.mem_iInter.mp hp) r 
  let F : ℝ → ℝ := fun z => conditionedPositiveFuturePath t p
    ⟨max z 0, by positivity⟩
  have hFval z hz :
      F z = conditionedPositiveFuturePath t p ⟨z, hz⟩ := by
    grind
  exact ⟨hp, by
      constructor
      · grind [lastExitRationalShift]
      · intro n
        have hF : Continuous F := by fun_prop
        have hFs : F s = c := by
          rw [hFval (s : ℝ) s.property]
          assumption
        obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioi.inter (isOpen_Iio.preimage hF)) ⟨s, by
            refine ⟨hs, ?_⟩
            change _ < (c : ℝ) + 1 / ((n : ℝ) + 1)
            rw [hFs]
            have : 0 < 1 / ((n : ℝ) + 1) := by positivity
            linarith⟩
        grind [lastExitRationalShift, conditionedPositiveFutureRationalEvals]⟩

include hP hc hν in
/-- For every positive barrier and every deterministic positive time, the probability of strict
rational survival and an actual later level visit is zero. -/
theorem conditionedPositiveFutureAvoidanceTouchEvent_measure_zero (hB : IsBrownianReal (fun t p => p t) B) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    P (conditionedPositiveFutureAvoidanceTouchEvent t c) = 0 := by
  let  := hP.2.1
  have hfact := conditionedPositiveHistory_avoidance_shift_setIntegral hP hν hc hB ht measurableSet_brownianPositiveRationalTouchZero MeasurableSet.univ
  let shiftedEval (p : BrownianPath) := lastExitRationalShift c (conditionedPositiveFutureRationalEvals t p)
  let E  :=
    conditionedPositiveFutureRationalAvoidance t c ∩
      shiftedEval ⁻¹' brownianPositiveRationalTouchZero
  have hE : MeasurableSet E := (show MeasurableSet _ by exact MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate t c)).inter (measurableSet_brownianPositiveRationalTouchZero.preimage
                           ((show Measurable (lastExitRationalShift c) by
      apply measurable_pi_iff.mpr
      intro r
      exact (measurable_pi_apply r).sub measurable_const).comp (measurable_conditionedPositiveFutureRationalEvals t)))
  have hleft :
      (∫ p in Set.univ,
        (conditionedPositiveFutureRationalAvoidance t c).indicator
          (fun p => lastExitShiftedFutureTest (c : ℝ)
            brownianPositiveRationalTouchZero
            (conditionedPositiveFutureRationalEvals t p)) p ∂P) = P.real E := by
    rw [setIntegral_univ]
    have hfun : (fun p : BrownianPath =>
        (conditionedPositiveFutureRationalAvoidance t c).indicator
          (fun p => lastExitShiftedFutureTest (c : ℝ)
            brownianPositiveRationalTouchZero
            (conditionedPositiveFutureRationalEvals t p)) p) =
        E.indicator (fun _ => (1 : ℝ)) := by
      funext p
      by_cases hp : p ∈ conditionedPositiveFutureRationalAvoidance t c
      · by_cases hq : shiftedEval p ∈ brownianPositiveRationalTouchZero
        · simp [E, shiftedEval, lastExitShiftedFutureTest,
            hp, hq]
        simp [E, shiftedEval, lastExitShiftedFutureTest, hq]
      simp [E, hp]
    simp_all
  have hmass p :
      lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) *
        (brownianUpperConditionedReferenceFutureKernel B ν hν
          (conditionedPositiveStateAt t p - c)).real
            brownianPositiveRationalTouchZero = 0 := by
    by_cases hcx : c < conditionedPositiveStateAt t p
    · have hreal :
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - c)).real
              brownianPositiveRationalTouchZero = 0 := by
        rw [measureReal_def, brownianUpperConditionedReferenceFutureKernel_measure_touchZero hν hB (sub_pos.mpr hcx)]
        simp
      grind
    simp [lastExitAvoidanceFactor, hcx]
  have hright :
      (∫ p in Set.univ,
        lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - c)).real
              brownianPositiveRationalTouchZero ∂P) = 0 := by
    simp_all
  have hreal : P.real E = 0 := by
    grind
  exact (measureReal_eq_zero_iff (by simp)).1 hreal

/-- The explicit Gaussian primitive of the deterministic-time avoidance kernel. -/
def lastExitGaussianKernelCDF (ν c x t : ℝ) : ℝ :=
  (brownianHeatTail t (c-x-ν*t) -
    Real.exp (-2*ν*x) * brownianHeatTail t (c+x-ν*t) -
    Real.exp (2*ν*(c-x)) * brownianHeatTail t (c-x+ν*t) +
    Real.exp (2*ν*c) * brownianHeatTail t (c+x+ν*t)) / conditionedH ν x

include hν hx in
theorem harmonic_pos_LastExitKernelCDF :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  simp_all

include ht

/-- The two drift directions differ by the exact Gaussian exponential factor. -/
theorem brownianHeatDensity_opposite_drift {z : ℝ} :
    Real.exp (2*ν*z) * brownianHeatDensity t (z+ν*t) =
      brownianHeatDensity t (z-ν*t) := by
  have hm := brownianHeatDensity_tilt (t := t) (ν := -ν) (z := z) ht
  rw [show z- -ν *t = z+ν*t by ring] at hm
  rw [← hm, ← brownianHeatDensity_tilt (t := t) (ν := ν) (z := z) ht, ← mul_assoc, ← Real.exp_add]
  ring_nf

include hν hx

/-- The avoidance-weighted Doob transition expands into four ordinary Gaussian densities. -/
theorem conditionedTransition_avoidance_gaussian_expansion {c y : ℝ} (hc : 0 < c) (hy : c < y) :
    conditionedPositiveTransitionDensity ν t x y * lastExitAvoidanceFactor ν c y =
      (brownianHeatDensity t (y-(x+ν*t)) -
        Real.exp (-2*ν*x) * brownianHeatDensity t (y-(-x+ν*t)) -
        Real.exp (2*ν*(c-x)) * brownianHeatDensity t (y-(x-ν*t)) +
        Real.exp (2*ν*c) * brownianHeatDensity t (y-(-x-ν*t))) / conditionedH ν x := by
  have hy0  := hc.trans hy
  have hcancel : conditionedPositiveTransitionDensity ν t x y * lastExitAvoidanceFactor ν c y =
       Real.exp (ν*(y-x)-ν^2*t/2) *
        (brownianHeatDensity t (y-x)-brownianHeatDensity t (y+x)) *
        (1-Real.exp (-2*ν*(y-c)))  / conditionedH ν x := by
    simp only [conditionedPositiveTransitionDensity, lastExitAvoidanceFactor,
      ite_eq_left (show 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y from ⟨hν.le,ht,hx,hy0⟩),
      ite_eq_left hy]
    rw [show conditionedH ν (y-c) = 1-Real.exp (-2*ν*(y-c)) by
      simp [conditionedH, ite_eq_right hν.ne']]
    field_simp [(harmonic_pos_LastExitKernelCDF hν hy0).ne']
  have htilt1 := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y-x) ht
  have htilt2 : Real.exp (ν*(y-x)-ν^2*t/2) * brownianHeatDensity t (y+x) =
      Real.exp (-2*ν*x) * brownianHeatDensity t (y+x-ν*t) := by
    rw [show ν*(y-x)-ν^2*t/2 = -2*ν*x+(ν*(y+x)-ν^2*t/2) by ring,
      Real.exp_add, mul_assoc, brownianHeatDensity_tilt _ ht]
  have hcross1 : brownianHeatDensity t (y-x-ν*t) * Real.exp (-2*ν*(y-c)) =
      Real.exp (2*ν*(c-x)) * brownianHeatDensity t (y-x+ν*t) := by
    rw [← brownianHeatDensity_opposite_drift  ht, mul_right_comm, ← Real.exp_add]
    ring_nf
  have hcross2 : Real.exp (-2*ν*x) * brownianHeatDensity t (y+x-ν*t) *
      Real.exp (-2*ν*(y-c)) = Real.exp (2*ν*c) * brownianHeatDensity t (y+x+ν*t) := by
    rw [← brownianHeatDensity_opposite_drift  ht, ← mul_assoc, ← Real.exp_add, mul_assoc, mul_comm (brownianHeatDensity ..), ← mul_assoc,
      ← Real.exp_add]
    ring_nf
  grind

/-- The Gaussian primitive is the actual avoidance-weighted transition integral. -/
theorem integral_conditionedTransition_avoidance_eq_gaussianCDF {c : ℝ} (hc : 0 < c) :
     ∫ y, conditionedPositiveTransitionDensity ν t x y * lastExitAvoidanceFactor ν c y  =
      lastExitGaussianKernelCDF ν c x t := by
  have h1 := (integrable_brownianHeatDensity_sub_const (a := x+ν*t) ht).integrableOn (s := Ioi c)
  have h2 := (integrable_brownianHeatDensity_sub_const (a := -x+ν*t) ht).integrableOn
    (s := Ioi c) |>.const_mul (Real.exp (-2*ν*x))
  have h3 := (integrable_brownianHeatDensity_sub_const (a := x-ν*t) ht).integrableOn
    (s := Ioi c) |>.const_mul (Real.exp (2*ν*(c-x)))
  have h12 : IntegrableOn (fun y => _ -
      _ * brownianHeatDensity t (y-_)) _ := (h1.sub h2).congr (ae_of_all _ fun _ => rfl)
  have h123 : IntegrableOn (fun y => _ -
      _ * brownianHeatDensity t (y-_)) _ := (h12.sub h3).congr (ae_of_all _ fun _ => rfl)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi c) fun y hy => by
     grind [lastExitAvoidanceFactor], show (∫ y in Ioi c, conditionedPositiveTransitionDensity ν t x y * lastExitAvoidanceFactor ν c y) =
      ∫ y in Ioi c,
        (brownianHeatDensity t _ -
          Real.exp _ * brownianHeatDensity t _ -
          Real.exp _ * brownianHeatDensity t _ +
          Real.exp _ * brownianHeatDensity t _) / conditionedH ν x by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact conditionedTransition_avoidance_gaussian_expansion hν hx ht hc hy, integral_div, integral_add h123 ((integrable_brownianHeatDensity_sub_const ht).integrableOn
                                                                                                                 (s := Ioi c) |>.const_mul (Real.exp _)),
    integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [show ∀ (a c : ℝ), (∫ y in Ioi c, brownianHeatDensity t (y-a)) = brownianHeatTail t (c-a) by
      intro a c
      have he : MeasurableEmbedding  fun y : ℝ => y + -a  :=
        (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding
      have hm : (volume : _).map (fun y : ℝ => y + -a) = volume :=
        Measure.IsAddRightInvariant.map_add_right_eq_self _
      have h := he.setIntegral_map (μ := (volume : Measure ℝ))
        (brownianHeatDensity t) (Ioi (c-a))
      have hp : (fun y  => y + -a) ⁻¹' Ioi (c-a) = Ioi c := by
        simp
      rw [hm, hp] at h
      rw [show ∀ (z : ℝ), brownianHeatTail t z = ∫ y in Ioi z, brownianHeatDensity t y by
          intro z
          have hhalf u (hu : 0 < u) :
               ∫ y in Ioi (0 : ℝ), brownianHeatDensity u y  = (1/2 : ℝ) := by
            have h := integral_brownianHeatDensity_halfline_pair (t := u) (a := 0) hu
            grind
          have hscale :  ∫ y in (0 : ℝ)..z, brownianHeatDensity t y  =
              ∫ y in (0 : ℝ).. z / Real.sqrt t , brownianHeatDensity 1 y := by
            simp_rw [← (fun z => brownianHeatDensity_standard_scale z ht)]
            simp [(Real.sqrt_pos.2 ht).ne']
          have hi := intervalIntegral.integral_Ioi_sub_Ioi'
            (a := (0 : ℝ)) (b := z)
            (integrable_brownianHeatDensity ht).integrableOn
            (integrable_brownianHeatDensity ht).integrableOn
          unfold brownianHeatTail brownianStandardHeatTail
          grind]
      grind]
  unfold lastExitGaussianKernelCDF
  ring_nf

/-- The explicit primitive has precisely the last-exit boundary derivative. -/
theorem hasDerivAt_lastExitGaussianKernelCDF {c : ℝ} (hc : 0 < c) :
    HasDerivAt (lastExitGaussianKernelCDF ν c x)
      (conditionedPositiveTransitionDensity ν t x c * ν / conditionedH ν c) t := by
  convert  (((hasDerivAt_brownianHeatTail_affine (a := c-x) ht (-ν)).sub ((hasDerivAt_brownianHeatTail_affine (a := c+x) ht (-ν)).const_mul
            (Real.exp (-2*ν*x)))).sub ((hasDerivAt_brownianHeatTail_affine (a := c-x) ht ν).const_mul
                    (Real.exp (2*ν*(c-x))))).add ((hasDerivAt_brownianHeatTail_affine (a := c+x) ht ν).const_mul
                            (Real.exp (2*ν*c))) |>.div_const (conditionedH ν x)  using 1
  · funext u
    simp [lastExitGaussianKernelCDF, sub_eq_add_neg]
  · simp only [conditionedPositiveTransitionDensity, ite_eq_left
      (show 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < c from ⟨hν.le,ht,hx,hc⟩)]
    rw [mul_sub, brownianHeatDensity_tilt (t := t) (ν := ν) (z := c-x) ht, show Real.exp _ * brownianHeatDensity .. =
      Real.exp (-2*ν*x) * brownianHeatDensity .. by
        rw [show ν*(c-x)-ν^2*t/2 = -2*ν*x+(ν*(c+x)-ν^2*t/2) by ring,
          Real.exp_add, mul_assoc, brownianHeatDensity_tilt _ ht], ← mul_assoc (Real.exp (2*ν*(c-x))), brownianHeatDensity_opposite_drift  ht,
      ← mul_assoc (Real.exp (2*ν*c)), show Real.exp _ * brownianHeatDensity t (c+x+ν*t) =
      Real.exp (-2*ν*x) * brownianHeatDensity .. by
        rw [show 2*ν*c = -2*ν*x+2*ν*(c+x) by ring, Real.exp_add, mul_assoc,
          brownianHeatDensity_opposite_drift  ht]]
    field_simp [(harmonic_pos_LastExitKernelCDF hν hx).ne', (harmonic_pos_LastExitKernelCDF hν hc).ne']
    ring

omit ht

/-- The same boundary-density increment in absolute time coordinates after a fixed past time. -/
theorem integral_lastExit_boundaryDensity_shifted_Ioc {c s b : ℝ} (hc : 0 < c) (ha : s < a) (hab : a ≤ b) :
     ∫ u in Ioc a b, conditionedPositiveTransitionDensity ν (u-s) x c * ν / conditionedH ν c  =
      lastExitGaussianKernelCDF ν c x (b-s) - lastExitGaussianKernelCDF ν c x (a-s) := by
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_sub_right
      (fun v => conditionedPositiveTransitionDensity ν v .. * ν / conditionedH ..) s,
    intervalIntegral.integral_of_le (by linarith)]
  have ha := (sub_pos.mpr ha)
  have hab := (sub_le_sub_right hab s)
  have hcont : ContinuousOn
      (fun u => conditionedPositiveTransitionDensity ν u x c * ν / conditionedH ν c)
      (Icc (a - s) (b - s)) := by
    intro u hu
    have hu0 : 0 < u := ha.trans_le hu.1
    exact ((show ContinuousAt (fun v => Real.exp (ν*(c-x)-ν^2*v/2) *
          (Real.exp (-(c-x)^2/(2*v))/Real.sqrt (2*Real.pi*v) -
            Real.exp (-(c+x)^2/(2*v))/Real.sqrt (2*Real.pi*v)) *
          conditionedH ν c / conditionedH ν x * ν / conditionedH ν c) u by fun_prop (disch := positivity)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hu0] with v hv
        change 0 < v at hv
        simp only [conditionedPositiveTransitionDensity,
          ite_eq_left (show 0 ≤ ν ∧ 0 < v ∧ 0 < x ∧ 0 < c from ⟨hν.le,hv,hx,hc⟩),
          brownianHeatDensity, ite_eq_left hv])).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (by
      intro u hu
      rw [uIcc_of_le hab] at hu
      exact hasDerivAt_lastExitGaussianKernelCDF hν hx (ha.trans_le hu.1) hc) (hcont.intervalIntegrable_of_Icc hab)
  grind [intervalIntegral.integral_of_le]

omit hν hx

include hData'

/-- The reflection moment does not depend on the probability space or chosen reflection data.
Its law is pinned by the conditioned entrance law, lateral-law uniqueness, and independence. -/
theorem reflectionBarR_eq_of_isReflectionData {P : Measure Ω} {B : Ω → BrownianPath × BrownianPath} (hData : IsReflectionData P γ α B Z) :
    reflectionBarR P γ α B Z = reflectionBarR P' γ α B' Z' := by
  have hLaw := (show P.map (fun ω => (B ω, Z ω)) = P'.map (fun ω => (B' ω, Z' ω)) by
      have hZlaw := (isLateralGMCOf_map_eq γ hData.2.1 hData'.2.1)
      rcases hData with ⟨hB, hZ, hBInd⟩
      rcases hData' with ⟨hB', hZ', hB'Ind⟩
      let  := hZ.2.2.1
      let  := hZ'.2.2.1
      have hBlaw := twoSidedConditionedPathPair_law_eq _ hB hB'
      rcases hB with ⟨hB₁, hB₂, _⟩
      rcases hB' with ⟨hB₁', hB₂', _⟩
      rcases hB₁ with ⟨hB₁m, _⟩
      rcases hB₂ with ⟨hB₂m, _⟩
      rcases hB₁' with ⟨hB₁'m, _⟩
      rcases hB₂' with ⟨hB₂'m, _⟩
      have hJoint  :=
        (indepFun_iff_map_prod_eq_prod_map_map (by exact hB₁m.prodMk hB₂m) hZ.2.2.2.1).1 hBInd
      have hJoint'  :=
        (indepFun_iff_map_prod_eq_prod_map_map (by exact hB₁'m.prodMk hB₂'m) hZ'.2.2.2.1).1 hB'Ind
      grind)
  rcases hData with ⟨hB, hZ, _hInd⟩
  rcases hData' with ⟨hB', hZ', _hInd'⟩
  rcases hB with ⟨hB₁, hB₂, _hPathInd⟩
  rcases hB' with ⟨hB₁', hB₂', _hPathInd'⟩
  rcases hB₁ with ⟨hB₁m, _⟩
  rcases hB₂ with ⟨hB₂m, _⟩
  rcases hB₁' with ⟨hB₁'m, _⟩
  rcases hB₂' with ⟨hB₂'m, _⟩
  rcases hZ with ⟨_, _, _, hZm, hZlocal, _, _, _, _⟩
  rcases hZ' with ⟨_, _, _, hZ'm, _, _, _, _, _⟩
  let pair (ω : Ω) := (B ω, Z ω)
  have hBm : AEMeasurable B P := hB₁m.prodMk hB₂m
  have hB'm : AEMeasurable B' P' := hB₁'m.prodMk hB₂'m
  have hpair : AEMeasurable pair P := by
    fun_prop
  have hLocal : ∀ᵐ ω ∂P, LocallyFiniteOnTranslationWindows (Z ω) := by
    filter_upwards [hZlocal] with ω hω
    intro n
    bound
  have hMass := aemeasurable_reflectionMassInput_map_of_locallyFinite γ hpair (by assumption)
  have hpow : Measurable  fun x : _ =>
      ENNReal.rpow x (reflectionExponent γ α)  :=
    ENNReal.continuous_rpow_const.measurable
  have hPair' : AEMeasurable (fun ω => (B' ω, Z' ω)) P' := (by fun_prop)
  have hMassMoment : AEMeasurable (fun z  => ENNReal.rpow (twoSidedReflectionMassInput γ z) (reflectionExponent γ α)) (P.map (fun ω => _)) := (by fun_prop)
  let pair (ω : Ω) := (B ω, Z ω)
  let pair' (ω : Ω') := (B' ω, Z' ω)
  let f (z : (BrownianPath × BrownianPath) × Measure ℝ) := ENNReal.rpow (twoSidedReflectionMassInput γ z) (reflectionExponent γ α)
  have hMassMoment' : AEMeasurable f (P'.map pair') := by
    rw [← hLaw]
    assumption
  have hmoment :
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω)
        (reflectionExponent γ α) ∂P) =
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B' Z' ω)
        (reflectionExponent γ α) ∂P') := by
    calc
      _ = _ := Eq.trans (by rfl) (lintegral_map' hMassMoment hpair).symm
      _ = _ := Eq.trans (by grind) ((lintegral_map' hMassMoment' hPair').trans (by rfl))
  unfold reflectionBarR
  grind

/-- Well-definedness of the full coefficient follows from that of its reflection moment. -/
theorem reflectionR_eq_of_isReflectionData {P : Measure Ω} (μ : ℝ) {B : Ω → BrownianPath × BrownianPath} (hData : IsReflectionData P γ α B Z) :
    reflectionR P γ μ α B Z = reflectionR P' γ μ α B' Z' := by
  simp [DOZZ.reflectionR,  reflectionBarR_eq_of_isReflectionData hData' hData ]

end DOZZ.Proofs
