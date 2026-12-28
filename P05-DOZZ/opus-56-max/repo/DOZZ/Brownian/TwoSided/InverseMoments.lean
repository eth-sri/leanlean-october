module

public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.Coupling.VectorMarkov
import Mathlib.Topology.Basic
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.Brownian.ReflectionExponentBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Probability.BrownianMotion.Basic
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.LastExitReferenceKernel
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- The positive coordinate lies below `c` at all sufficiently late positive integer times. -/
def conditionedPositiveEventuallyBelow (c : ℝ) : Set BrownianPath :=
  {p | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → -(p ((n + 1 : ℕ) : ℝ≥0)) ≤ c}

def conditionedPositiveBelowAfter (c : ℝ) (N : ℕ) : Set BrownianPath :=
  {p | ∀ n : ℕ, N ≤ n → -(p ((n + 1 : ℕ) : ℝ≥0)) ≤ c}

variable {ν : ℝ} {P B : Measure BrownianPath} [SFinite B] {c : ℝ≥0} {C : Set (ℚ → ℝ)}

/-- Almost surely, every time strictly after the last visit to `-c` has positive coordinate
strictly above `c`. The proof uses only deterministic-time tails and path continuity. -/
theorem ae_negativeConditionedPath_above_after_lastExit (hP : IsNegativeConditionedBrownianLaw ν P) (hB : IsBrownianReal (fun t p => p t) B) (hν : 0 < ν) (hc : 0 < (c : ℝ)) :
    ∀ᵐ p ∂P, ∀ t ,
      negativeLastExitTime p c < t → c < -(p t) := by
  filter_upwards [ ae_negativeConditionedLevelHitSet_nonempty_bddAbove hP hB hν hc ,  measure_eq_zero_iff_ae_notMem.mp (show P (conditionedPositiveEventuallyBelow c) = 0 by
      let  := hP.2.1
      have hzero N : P (conditionedPositiveBelowAfter c N) = 0 := by
        have hbound : ∀ᶠ n  in atTop, P.real (conditionedPositiveBelowAfter c N) ≤
            P.real {p | - p (n + 1 : ℕ)  ≤ c} := by
          filter_upwards [eventually_ge_atTop N] with n hn
          exact measureReal_mono fun p hp => hp n hn
        exact (measureReal_eq_zero_iff (by simp)).1 (tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le'
                                                                                               tendsto_const_nhds
                                                                                               ((conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop hP hν hc).comp ((tendsto_natCast_atTop_atTop :
                                                                                                                                                                                   Tendsto ..).comp
                                                                                                                                                                                     (tendsto_add_atTop_nat 1)))
                                                                                               (by simp)
                                                                                               hbound))
      have hnull  :=
        measure_iUnion_null hzero
      have heq : conditionedPositiveEventuallyBelow c =
          ⋃ N , conditionedPositiveBelowAfter c N := by
        ext p
        simp [conditionedPositiveEventuallyBelow, conditionedPositiveBelowAfter]
      grind) ] with p hp hpn
  rcases hp with ⟨hnonempty, hbounded⟩
  have hnohit u : negativeLastExitTime p c < u →
      p u ≠ -c := by
    intro hu hpu
    have huL : u ≤ negativeLastExitTime p _ := le_csSup hbounded hpu
    grind
  intro t ht
  by_contra hnot
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hEventually : p ∈ conditionedPositiveEventuallyBelow c := by
    refine ⟨N, fun n hn => ?_⟩
    by_contra hT
    let f (s : ℝ≥0) := - p s 
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc
        (f := f) (by
        apply NNReal.coe_le_coe.mp
        exact hN.le.trans (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))) p.continuous.neg.continuousOn
      ⟨(show - p t  < c by grind).le, (lt_of_not_ge hT).le⟩
    grind
  grind

/-- The event that the last visit to `-c` lies in the deterministic half-open interval `[a,b)`. -/
def negativeConditionedLastExitTimeCell (a b c : ℝ≥0) : Set BrownianPath :=
  {p | negativeLastExitTime p (c : ℝ) ∈ Set.Ico a b}

/-- The last-exit cell event is measurable on continuous path space. -/
theorem measurableSet_negativeConditionedLastExitTimeCell {a b : ℝ≥0} :
    MeasurableSet (negativeConditionedLastExitTimeCell a b c) := by
  have hτ : Measurable  fun p => negativeLastExitTime p (c : ℝ)  :=
    measurable_negativeLastExitTime_joint.comp
      ((measurable_const (a := (c : ℝ))).prodMk measurable_id)
  measurability

/-- Left endpoint of the `k`th cell at dyadic mesh `2⁻ⁿ`. -/
def dyadicLastExitCellStartTime (n k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, div_nonneg (Nat.cast_nonneg k) (by positivity)⟩

/-- Right endpoint of the `k`th cell at dyadic mesh `2⁻ⁿ`. -/
def dyadicLastExitCellEndTime (n k : ℕ) : ℝ≥0 :=
  ⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, div_nonneg (by positivity) (by positivity)⟩

/-- The event that the recentered positive-coordinate future at a deterministic endpoint lies in
a measurable set of rational sequences. -/
def dyadicLastExitCellFutureEvent (n k : ℕ) (c : ℝ≥0)
    (C : Set (ℚ → ℝ)) : Set BrownianPath :=
  {p | lastExitRationalShift (c : ℝ)
      (conditionedPositiveFutureRationalEvals (dyadicLastExitCellEndTime n k) p) ∈ C}

variable (hP : IsNegativeConditionedBrownianLaw ν P) (hC : MeasurableSet C)

include hC

theorem measurableSet_dyadicLastExitCellFutureEvent (n k : ℕ) :
    MeasurableSet (dyadicLastExitCellFutureEvent n k c C) := by
  let b := dyadicLastExitCellEndTime n k
  have hEval  :=
    measurable_conditionedPositiveFutureRationalEvals b
  have hShift : Measurable (lastExitRationalShift c) := by
    apply measurable_pi_iff.mpr
    intro r
    exact (measurable_pi_apply r).sub measurable_const
  change MeasurableSet
    ((fun p => lastExitRationalShift _
      (conditionedPositiveFutureRationalEvals b p)) ⁻¹' C)
  measurability

include hP

/-- The deterministic-time cell identity, converted from an indicator integral to the probability
of the cell and future cylinder event. -/
theorem negativeConditionedDyadicLastExitCell_test_measure [IsFiniteMeasure P] (hB : IsBrownianReal (fun t p => p t) B) (hν : 0 < ν) (hc : 0 < (c : ℝ)) (n k : ℕ) :
    P.real (negativeConditionedLastExitTimeCell
      (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c ∩
      dyadicLastExitCellFutureEvent n k c C) =
      ∫ p in conditionedPositiveHistoryHitsOnInterval
          (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c,
        lastExitAvoidanceFactor ν c (conditionedPositiveStateAt
          (dyadicLastExitCellEndTime n k) p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt (dyadicLastExitCellEndTime n k) p - c)).real C
          ∂P := by
  let a := dyadicLastExitCellStartTime n k
  let b := dyadicLastExitCellEndTime n k
  let L := negativeConditionedLastExitTimeCell a b c
  let E := dyadicLastExitCellFutureEvent n k c C
  have hcell :  ∫ p in negativeConditionedLastExitTimeCell a b c, lastExitShiftedFutureTest c C (conditionedPositiveFutureRationalEvals b p) ∂P  =  ∫ p in conditionedPositiveHistoryHitsOnInterval a b c, lastExitAvoidanceFactor ν c (conditionedPositiveStateAt b p) * (brownianUpperConditionedReferenceFutureKernel B ν hν (conditionedPositiveStateAt b p - c)).real C ∂P  := by
      have hb :=  show 0 <  dyadicLastExitCellEndTime n k  by
          change 0 < _ / (2 : ℝ) ^ n
          positivity 
      exact ((setIntegral_congr_set (show negativeConditionedLastExitTimeCell a b c =ᵐ[P] conditionedPositiveHistoryHitsOnInterval a b c ∩ conditionedPositiveFutureRationalAvoidance b c by
          filter_upwards [ ae_negativeConditionedLevelHitSet_nonempty_bddAbove hP hB hν hc ,  ae_negativeConditionedPath_above_after_lastExit hP hB hν hc ,  ae_conditionedPositiveStateAt_ne hP hb c ,  measure_eq_zero_iff_ae_notMem.mp (conditionedPositiveFutureAvoidanceTouchEvent_measure_zero hP hν hc hB hb) ] with p hp hafter hpneq hpnotouch
          rcases hp with ⟨hnonempty, hbounded⟩
          have hcelliff : negativeLastExitTime p  ↑c  ∈ Set.Ico a b ↔ (∃ u , a ≤ u ∧ p u = -( ↑c  : ℝ)) ∧ ∀ u : ℝ≥0, b ≤ u → p u ≠ -( ↑c  : ℝ) := by
              grind [negativeLastExitTime_mem_of_nonempty_bddAbove]
          have hcellToHitAvoid :
              p ∈ negativeConditionedLastExitTimeCell a b c →
                p ∈ conditionedPositiveHistoryHitsOnInterval a b c ∧
                  p ∈ conditionedPositiveFutureRationalAvoidance b c := by
            intro hcell
            rcases  hcelliff.mp hcell  with ⟨⟨u, hau, hpu⟩, hnohit⟩
            have hhistory : p ∈ conditionedPositiveHistoryHitsOnInterval a b c := by
              refine ⟨u, hau, (lt_of_not_ge fun hbu => hnohit u hbu hpu).le, ?_⟩
              simpa [conditionedPositiveStateAt] using congrArg Neg.neg hpu
            have havoid : p ∈ conditionedPositiveFutureRationalAvoidance b c := by
              simp only [conditionedPositiveFutureRationalAvoidance, Set.mem_iInter]
              intro q
              by_cases hq : 0 < (q : ℝ)
              · rw [conditionedPositiveFutureAvoidanceCoordinate, dite_eq_left hq]
                change _ < _
                let qTime : ℝ≥0 := ⟨(q : ℝ), hq.le⟩
                let t  := b + qTime
                have hstate := hafter t (by
                    have hqpos : 0 < qTime := by
                      assumption
                    grind)
                rw [show conditionedPositiveFutureRationalEvals .. =
                    conditionedPositiveStateAt t p by
                    simp [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath,
                      conditionedPositiveStateAt, t, qTime,
                      max_eq_left hq.le]]
                assumption
              simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
            grind
          have hhitAvoidToCell :
              p ∈ conditionedPositiveHistoryHitsOnInterval a b c ∩
                  conditionedPositiveFutureRationalAvoidance b c →
                p ∈ negativeConditionedLastExitTimeCell a b c := by
            rintro ⟨hhistory, havoid⟩
            rcases hhistory with ⟨u, hau, hub, hu⟩
            exact hcelliff.mpr ⟨⟨u, hau, by
                simpa [conditionedPositiveStateAt] using  congrArg Neg.neg hu ⟩, by
                intro u hub hpu
                by_cases hEq : u = b
                · subst u
                  have hstate : conditionedPositiveStateAt b p = c := by
                    simpa [conditionedPositiveStateAt] using congrArg Neg.neg hpu
                  grind
                · have hHit  :=
                    conditionedPositiveFutureAvoidance_hit_implies_touch havoid ⟨u, lt_of_le_of_ne hub fun hbu => hEq hbu.symm, hpu⟩
                  grind⟩
          grind)).trans (by rw [← setIntegral_indicator (by exact MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate b c))])).trans (conditionedPositiveHistory_avoidance_shift_setIntegral hP hν hc hB hb hC (measurableSet_conditionedPositiveHistoryHitsOnInterval  a b))
  calc
    _ = _ := (show P.real (L ∩ E) = ∫ p in L ∩ E, (1 : ℝ) ∂P by simp).trans (by rw [← setIntegral_indicator (measurableSet_dyadicLastExitCellFutureEvent  hC n k)])
    _ = ∫ p in L, lastExitShiftedFutureTest c C
          (conditionedPositiveFutureRationalEvals b p) ∂P := by
      rfl
    _ = _ := by
      assumption

omit hC

/-- At a deterministic positive time, the one-time marginal of a negative conditioned path is
strictly negative almost surely. -/
theorem ae_negativeConditionedPath_eval_lt_zero {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∀ᵐ p ∂P, p t < 0 := by
  let X : BrownianPath → Fin 1 → ℝ := fun p _ => p t
  let A : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  let ρ : (Fin 1 → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal
    (max 0 (negativeConditionedFDDDensity ν [t] [x 0]))
  have hfdd := hP.2.2.2 1 (by norm_num) _ (fun _ => ht) (by
      intro i j hij
      grind)
  have hlaw : P.map X = (volume : Measure _).withDensity ρ := by
    assumption
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (measurable_pi_apply _)
  have hρzero : ∀ x ∈ A, ρ x = 0 := by
    intro x hx
    have hx0 : 0 ≤ x 0 := hx
    simp [ρ, negativeConditionedFDDDensity, conditionedPositiveEntranceDensity,
      not_lt.mpr hx0]
  have hRHS : (volume.withDensity ρ) A = 0 := by
    rw [withDensity_apply ρ hA]
    calc
      _ =
          ∫⁻ x in A, (fun _  => (0 : ℝ≥0∞)) x
            ∂volume := by
            apply setLIntegral_congr_fun hA
            assumption
      _ = 0 := by simp
  have hbad : P {p  | 0 ≤ p t} = 0 := (Eq.trans (by rfl) (Measure.map_apply (measurable_pi_iff.mpr fun _ =>
                                                     ContinuousMap.measurable_eval t) hA).symm).trans (by grind)
  grind [measure_eq_zero_iff_ae_notMem]

omit hP

/-- The initial positive unit block is retained in the full two-sided mass, including its
endpoint convention. -/
theorem twosided_initial_block_le_mass {Ω : Type*} (γ : ℝ) {B : Ω → BrownianPath × BrownianPath} (Z : Ω → Measure ℝ) (ω : Ω) :
    initialUnitBlockMass γ (B ω).1 (Z ω) ≤ twoSidedReflectionMass γ B Z ω := by
  apply lintegral_mono
  intro t
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · simp [ht, twoSidedConditionedValue]
  simp [ht]

end DOZZ.Proofs
