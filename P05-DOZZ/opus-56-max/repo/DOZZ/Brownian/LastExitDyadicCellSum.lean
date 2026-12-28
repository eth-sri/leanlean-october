module

public import DOZZ.Brownian.TwoSided.InverseMoments
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.LateralTranslation
import Mathlib.Algebra.Order.Floor.Semiring
public import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.LastExitReferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace DOZZ.Proofs

/-- The path at the dyadic right endpoint, with the barrier level added back. -/
def dyadicLastExitPathApproximation (n : ℕ) (c : ℝ) (p : BrownianPath) :
    BrownianPath :=
  shiftPathAddConstant c
    (dyadicLastExitCeilingTime n (negativeLastExitTime p c), p)

/-- The positive-coordinate rational evaluations of the dyadic post-last-exit approximation. -/
def dyadicPositiveLastExitRationalEvals
    (n : ℕ) (c : ℝ) (p : BrownianPath) : ℚ → ℝ :=
  fun r => -brownianPathRationalEvals (dyadicLastExitPathApproximation n c p) r

/-- The test event for the selected dyadic endpoint. -/
def dyadicPositiveLastExitRationalEvent
    (n : ℕ) (c : ℝ) (C : Set (ℚ → ℝ)) : Set BrownianPath :=
  {p | dyadicPositiveLastExitRationalEvals n c p ∈ C}

variable (n k : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) (p : BrownianPath)

/-- The time-cell event is exactly membership of the last-exit time in the corresponding dyadic
floor cell. -/
theorem negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell :
    p ∈ negativeConditionedLastExitTimeCell
        (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c ↔
      negativeLastExitTime p c ∈ dyadicLastExitCell n k := by
  rw [mem_dyadicLastExitCell_iff_interval]
  change  _ ∧
      _  ↔
     _ 
  tauto

/-- On its own dyadic cell, the rational future at the deterministic endpoint equals the selected
dyadic post-exit path evaluation. -/
theorem dyadicLastExitCellFutureEvent_iff_selected (hcell : p ∈ negativeConditionedLastExitTimeCell
      (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c) :
    p ∈ dyadicLastExitCellFutureEvent n k c C ↔
      p ∈ dyadicPositiveLastExitRationalEvent n c C := by
  have hseq : dyadicPositiveLastExitRationalEvals n c p =
      lastExitRationalShift c
        (conditionedPositiveFutureRationalEvals
          (dyadicLastExitCellEndTime n k) p) := by
    funext r
    simp [dyadicPositiveLastExitRationalEvals, dyadicLastExitPathApproximation,
      brownianPathRationalEvals, shiftPathAddConstant, show dyadicLastExitCeilingTime n (negativeLastExitTime p c) =
      dyadicLastExitCellEndTime .. by
        rw [show dyadicLastExitCeilingTime .. = ⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ by
            have hL :=  (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell ..).mp hcell 
            grind [dyadicLastExitCeilingTime, dyadicLastExitCell]]
        rfl,
      lastExitRationalShift, conditionedPositiveFutureRationalEvals,
      conditionedPositiveFuturePath]; ring
  change _ ∈ C ↔ _
  change _ ↔ _ ∈ C
  grind

def dyadicLastExitCellEvent (n : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ))
    (k : ℕ) : Set BrownianPath :=
  negativeConditionedLastExitTimeCell
      (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c ∩
    dyadicLastExitCellFutureEvent n k c C

/-- The selected-endpoint test event is the disjoint union of its dyadic last-exit cell events. -/
theorem iUnion_dyadicLastExitCellEvent :
     ⋃ k, dyadicLastExitCellEvent n c C k  =
      dyadicPositiveLastExitRationalEvent n c C := by
  ext p
  constructor
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
    exact (dyadicLastExitCellFutureEvent_iff_selected n k c C p hk.1).mp hk.2
  · intro hp
    rw [Set.mem_iUnion]
    let k := Nat.floor ( negativeLastExitTime p c  * (2 : ℝ) ^ n)
    refine ⟨k, ?_⟩
    have hcell  :=
      (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell n k ..).mpr (by tauto)
    exact ⟨hcell,
      (dyadicLastExitCellFutureEvent_iff_selected n k c C p hcell).mpr hp⟩

/-- The dyadic last-exit cell events are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicLastExitCellEvent :
    Pairwise (Disjoint on dyadicLastExitCellEvent n c C) := by
  intro k j hne
  change Disjoint ..
  rw [Set.disjoint_left]
  intro p hp hp'
  have hk := (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell
    ..).mp hp.1
  have hj := (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell
    ..).mp hp'.1
  change Nat.floor (_ * (2 : ℝ) ^ n) = k at hk
  change Nat.floor (_ * (2 : ℝ) ^ n) = j at hj
  grind

theorem measurableSet_dyadicLastExitCellEvent
    (n : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) (hC : MeasurableSet C)
    (k : ℕ) : MeasurableSet (dyadicLastExitCellEvent n c C k) := by
  apply (measurableSet_negativeConditionedLastExitTimeCell ).inter
  exact measurableSet_dyadicLastExitCellFutureEvent hC ..

/-- The full dyadic partition turns the last-exit law into a countable sum of deterministic-time
kernel cell integrals. -/
theorem negativeConditionedDyadicLastExitEvent_measure_eq_tsum {ν : ℝ} {P B : Measure BrownianPath} [IsFiniteMeasure P] [SFinite B] (hP : IsNegativeConditionedBrownianLaw ν P) (hB : IsBrownianReal (fun t p => p t) B) (hν : 0 < ν) (hc : 0 < (c : ℝ)) (hC : MeasurableSet C) :
    P.real (dyadicPositiveLastExitRationalEvent n c C) =
      ∑' k, ∫ p in conditionedPositiveHistoryHitsOnInterval
          (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c,
        lastExitAvoidanceFactor ν c (conditionedPositiveStateAt
          (dyadicLastExitCellEndTime n k) p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt (dyadicLastExitCellEndTime n k) p - c)).real C
          ∂P := (Eq.trans (by rw [← iUnion_dyadicLastExitCellEvent n c C, measureReal_def]) (Eq.trans (by rw [measure_iUnion (pairwiseDisjoint_dyadicLastExitCellEvent n c C) (measurableSet_dyadicLastExitCellEvent n c C hC)]) (ENNReal.tsum_toReal_eq fun k => measure_ne_top P _))).trans (by
                  apply tsum_congr
                  intro k
                  apply negativeConditionedDyadicLastExitCell_test_measure <;> assumption)

end DOZZ.Proofs
