/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitCellIdentity

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Finite projections of the Brownian reference kernel

At positive rational offsets, the explicit Brownian reference future kernel has the finite Doob
density. This identifies the kernel probabilities in the last-exit cell formula with the
measurable entrance-density limit proved separately.
-/

/-- Every finite projection of the reference future kernel is the explicit finite Doob law. -/
theorem brownianUpperConditionedReferenceFutureKernel_finite_projection_doob
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν t x : ℝ) (hν : 0 < ν) (ht : 0 < t) (hx : 0 < x)
    (n : ℕ) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν x).map
        (fun y i => y (offsets i)) =
      volume.withDensity (brownianDoobFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i))) x) := by
  classical
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds : Fin n → ℝ≥0 := brownianFirstHitElapsed n ts
  have htsmono : StrictMono ts := by
    intro i j hij
    rw [← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (hoff i).le,
      Real.coe_toNNReal _ (hoff j).le]
    exact_mod_cast hmono hij
  have hds : ∀ i, 0 < ds i := by
    intro i
    exact brownianFirstHitElapsed_pos n ts (by
      intro i
      exact Real.toNNReal_pos.mpr (hoff i)) htsmono i
  have htimes : brownianFirstHitTimes n ds = ts := by
    cases n with
    | zero => funext i; exact Fin.elim0 i
    | succ m => exact brownianFirstHitTimes_elapsed m ts htsmono.monotone
  have hpdf : ∀ y : Fin n → ℝ,
      brownianDoobFinitePDF ν n ds x y =
        conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
          (fun _ => x) y := by
    intro y
    have hchain := brownianDoobFinitePDF_eq_chain_from_elapsed ν 0 x hν n ds hds y
    have hleft : (List.ofFn fun i : Fin n =>
        (0 : ℝ) + (brownianFirstHitTimes n ds i : ℝ)) =
          List.ofFn (fun i => (offsets i : ℝ)) := by
      apply congrArg List.ofFn
      funext i
      simpa using congrFun (by
        funext i
        simpa [ts, Real.coe_toNNReal (offsets i : ℝ) (hoff i).le] using
          congrArg (fun z : ℝ≥0 => (z : ℝ)) (congrFun htimes i)) i
    rw [hleft] at hchain
    change _ =
      ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν t x
        (List.ofFn fun i => t + offsets i) (List.ofFn y)))
    refine Eq.trans hchain.symm ?_
    rw [← show conditionedPositiveTimeChainDensity ν t x
        (List.ofFn fun i => t + offsets i) (List.ofFn y) =
      conditionedPositiveTimeChainDensity ν 0 x
        (List.ofFn fun i => offsets i) (List.ofFn y) by
      simpa using conditionedPositiveTimeChainDensity_translate ν t 0 x
        _ y]
    simp
  have hinput : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      ((fun _ : Fin 1 => z.1), z.2)) := by
    apply Measurable.prodMk
    · fun_prop
    · exact measurable_snd
  have hD : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
        (fun _ => z.1) z.2) := (measurable_conditionedPositiveFutureVectorDensity ν
    (fun _ => t) _).comp hinput
  apply Measure.ext
  intro A hA
  refine Eq.trans (brownianUpperConditionedReferenceFutureKernel_finite_projection
    B hB ν t x hν ht hx n offsets hoff hmono A hA) ?_
  rw [Kernel.withDensity_apply _ hD x, Kernel.const_apply]
  congr 1
  symm
  congr 1
  funext y
  exact hpdf y

/-- Finite rational projections of the Brownian reference future kernel converge on every
measurable event to the conditioned entrance finite-dimensional law as the start decreases to
zero. -/
theorem brownianUpperConditionedReferenceFutureKernel_finite_projection_tendsto_entrance
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (Q : Measure BrownianPath) (ν t : ℝ) (hν : 0 < ν)
    (hQ : IsNegativeConditionedBrownianLaw ν Q) (ht : 0 < t)
    (n : ℕ) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (xs : ℕ → ℝ) (hxs : ∀ k, 0 < xs k) (hxlim : Tendsto xs atTop (𝓝 0))
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    Tendsto
      (fun k => (brownianUpperConditionedReferenceFutureKernel B ν hν (xs k)).map
        (fun y i => y (offsets i)) A)
      atTop
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i))))) A)) := by
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds := brownianFirstHitElapsed n ts
  have hds : ∀ i, 0 < ds i := by
    intro i
    exact brownianFirstHitElapsed_pos n ts (by
      intro i
      exact Real.toNNReal_pos.mpr (hoff i)) (by
      intro i j hij
      rw [← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ (hoff i).le,
        Real.coe_toNNReal _ (hoff j).le]
      exact_mod_cast hmono hij) i
  have heq (k : ℕ) := brownianUpperConditionedReferenceFutureKernel_finite_projection_doob
      B hB ν t (xs k) hν ht (hxs k) n offsets hoff hmono
  have hdsEq : ds = brownianFirstHitElapsed n
      (fun i => Real.toNNReal (offsets i)) := rfl
  rw [show (fun k =>
    (brownianUpperConditionedReferenceFutureKernel B ν hν (xs k)).map
      (fun y i => y (offsets i)) A) =
    fun k => (volume.withDensity (brownianDoobFinitePDF ν n ds (xs k))) A by
    funext k
    rw [heq k],
    hdsEq]
  /- The finite Doob probability measures converge on every measurable set to the entrance
finite-dimensional law. -/
  change Tendsto
    (fun k => (volume.withDensity (brownianDoobFinitePDF ν n ds (xs k))) A)
    atTop
    (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν n ds)) A))
  have hleft (k : ℕ) :
      (volume.withDensity (brownianDoobFinitePDF ν n ds (xs k))) A =
        ∫⁻ ys, brownianDoobFinitePDF ν n ds (xs k) ys *
          A.indicator (fun _ => 1) ys ∂volume := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    apply lintegral_congr
    intro ys
    by_cases hy : ys ∈ A <;> simp [hy]
  have hright :
      (volume.withDensity (brownianEntranceFinitePDF ν n ds)) A =
        ∫⁻ ys, brownianEntranceFinitePDF ν n ds ys *
          A.indicator (fun _ => 1) ys ∂volume := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    apply lintegral_congr
    intro ys
    by_cases hy : ys ∈ A <;> simp [hy]
  simpa [hleft, hright] using brownianDoobFinitePDF_lintegral_tendsto_entrance_test
    B Q hB ν hν hQ n ds hds xs hxs hxlim
    _
    (measurable_const.indicator hA) 1 ENNReal.one_ne_top
    (fun ys => by
      by_cases hy : ys ∈ A <;> simp [hy])

/-!
# The dyadic cell formula for rational-future events

On a dyadic last-exit cell, the shifted rational future is evaluated at its deterministic right
endpoint. The deterministic-time avoidance identity then expresses the cell probability with a
finite-dimensional reference-kernel test.
-/

/-- Left endpoint of the `k`th cell at dyadic mesh `2⁻ⁿ`. -/
def dyadicLastExitCellStartTime (n k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, div_nonneg (Nat.cast_nonneg k) (by positivity)⟩

/-- Right endpoint of the `k`th cell at dyadic mesh `2⁻ⁿ`. -/
def dyadicLastExitCellEndTime (n k : ℕ) : ℝ≥0 :=
  ⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, div_nonneg (by positivity) (by positivity)⟩

theorem dyadicLastExitCellEndTime_pos (n k : ℕ) :
    0 < dyadicLastExitCellEndTime n k := by
  change 0 < ((k + 1 : ℕ) : ℝ) / 2 ^ n
  positivity

/-- The event that the recentered positive-coordinate future at a deterministic endpoint lies in
a measurable set of rational sequences. -/
def dyadicLastExitCellFutureEvent (n k : ℕ) (c : ℝ≥0)
    (C : Set (ℚ → ℝ)) : Set BrownianPath :=
  {p | lastExitRationalShift (c : ℝ)
      (conditionedPositiveFutureRationalEvals (dyadicLastExitCellEndTime n k) p) ∈ C}

theorem measurableSet_dyadicLastExitCellFutureEvent
    (n k : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    MeasurableSet (dyadicLastExitCellFutureEvent n k c C) := by
  have hShift : Measurable (lastExitRationalShift (c : ℝ)) := by
    apply measurable_pi_iff.mpr
    intro r
    exact (measurable_pi_apply r).sub measurable_const
  exact hC.preimage (hShift.comp (measurable_conditionedPositiveFutureRationalEvals (dyadicLastExitCellEndTime n k)))

/-- The test integrand in the last-exit cell formula is the indicator of the corresponding
rational-future event. -/
theorem lastExitShiftedFutureTest_eq_dyadicCellEventIndicator
    (n k : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) (p : BrownianPath) :
    lastExitShiftedFutureTest c C
        (conditionedPositiveFutureRationalEvals (dyadicLastExitCellEndTime n k) p) =
      (dyadicLastExitCellFutureEvent n k c C).indicator (fun _ => 1) p := by
  rfl

/-- The deterministic-time cell identity, converted from an indicator integral to the probability
of the cell and future cylinder event. -/
theorem negativeConditionedDyadicLastExitCell_test_measure
    {ν : ℝ} {P B : Measure BrownianPath} [IsFiniteMeasure P] [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (c : ℝ≥0) (hc : 0 < c)
    (n k : ℕ) (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    P.real (negativeConditionedLastExitTimeCell
      (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c ∩
      dyadicLastExitCellFutureEvent n k c C) =
      ∫ p in conditionedPositiveHistoryHitsOnInterval
          (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c,
        lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt
          (dyadicLastExitCellEndTime n k) p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt (dyadicLastExitCellEndTime n k) p - c)).real C
          ∂P := by
  let a := dyadicLastExitCellStartTime n k
  let b := dyadicLastExitCellEndTime n k
  let L := negativeConditionedLastExitTimeCell a b c
  let E := dyadicLastExitCellFutureEvent n k c C
  /- The deterministic-time avoidance identity on a last-exit cell. Its right endpoint is the
deterministic time at which the past/future factorization is applied. -/
  have hcell :
      (∫ p in negativeConditionedLastExitTimeCell a b c,
        lastExitShiftedFutureTest (c : ℝ) C
          (conditionedPositiveFutureRationalEvals b p) ∂P) =
        (∫ p in conditionedPositiveHistoryHitsOnInterval a b c,
          lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt b p) *
            (brownianUpperConditionedReferenceFutureKernel B ν hν
              (conditionedPositiveStateAt b p - c)).real C ∂P) := by
    let H := conditionedPositiveHistoryHitsOnInterval a b c
    let E := conditionedPositiveFutureRationalAvoidance b c
    let T : BrownianPath → ℝ := fun p => lastExitShiftedFutureTest c C
      (conditionedPositiveFutureRationalEvals b p)
    rw [setIntegral_congr_set (negativeConditionedLastExitTimeCell_ae_eq_historyAvoidance
      hP hB hν a b c (dyadicLastExitCellEndTime_pos n k) hc)]
    rw [← setIntegral_indicator (by
      exact MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate b c))]
    exact conditionedPositiveHistory_intervalHit_avoidance_shift_setIntegral
      hP B hB a b (dyadicLastExitCellEndTime_pos n k) hν c hc C hC
  have hE := measurableSet_dyadicLastExitCellFutureEvent n k c C hC
  have hL := measurableSet_negativeConditionedLastExitTimeCell a b c
  trans ∫ p in L, E.indicator (fun _ => 1) p ∂P
  · calc
      P.real (L ∩ E) = ∫ p in L ∩ E, 1 ∂P := (Eq.trans (integral_indicator_one (hL.inter hE)).symm (integral_indicator (hL.inter hE)))
      _ = ∫ p in L, E.indicator (fun _ => (1 : ℝ)) p ∂P := by
        rw [← setIntegral_indicator hE]
  assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open Function MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.NNReal

/-!
# Summing the deterministic dyadic last-exit cells

The dyadic cells partition the last-exit time. On each cell, the selected endpoint is deterministic,
so the measurable rational-future event is the corresponding cell event. This module sums the
cell formula over the countable partition.
-/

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

theorem measurable_dyadicLastExitPathApproximation (n : ℕ) (c : ℝ) :
    Measurable (dyadicLastExitPathApproximation n c) := by
  exact (continuous_shiftPathAddConstant c).measurable.comp
    (((measurable_dyadicLastExitCeilingTime n).comp (measurable_negativeLastExitTime_joint.comp
      ((measurable_const (a := c)).prodMk measurable_id))).prodMk measurable_id)

theorem measurable_dyadicPositiveLastExitRationalEvals (n : ℕ) (c : ℝ) :
    Measurable (dyadicPositiveLastExitRationalEvals n c) := by
  apply measurable_pi_iff.mpr
  intro r
  exact ((measurable_pi_apply r).comp (measurable_brownianPathRationalEvals.comp (measurable_dyadicLastExitPathApproximation n c))).neg

/-- The time-cell event is exactly membership of the last-exit time in the corresponding dyadic
floor cell. -/
theorem negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell
    (n k : ℕ) (c : ℝ≥0) (p : BrownianPath) :
    p ∈ negativeConditionedLastExitTimeCell
        (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c ↔
      negativeLastExitTime p c ∈ dyadicLastExitCell n k := by
  rw [mem_dyadicLastExitCell_iff_interval]
  rfl

/-- On its own dyadic cell, the rational future at the deterministic endpoint equals the selected
dyadic post-exit path evaluation. -/
theorem dyadicLastExitCellFutureEvent_iff_selected
    (n k : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) (p : BrownianPath)
    (hcell : p ∈ negativeConditionedLastExitTimeCell
      (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c) :
    p ∈ dyadicLastExitCellFutureEvent n k c C ↔
      p ∈ dyadicPositiveLastExitRationalEvent n c C := by
  have hceil : dyadicLastExitCeilingTime n (negativeLastExitTime p c) =
      dyadicLastExitCellEndTime n k := by
    rw [dyadicLastExitCeilingTime_eq_of_mem_cell n k _ ((negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell n k c p).mp hcell)]
    rfl
  have hseq : dyadicPositiveLastExitRationalEvals n c p =
      lastExitRationalShift c
        (conditionedPositiveFutureRationalEvals
          (dyadicLastExitCellEndTime n k) p) := by
    funext r
    simp [dyadicPositiveLastExitRationalEvals, dyadicLastExitPathApproximation,
      brownianPathRationalEvals, shiftPathAddConstant, hceil,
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
theorem iUnion_dyadicLastExitCellEvent
    (n : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) :
    (⋃ k, dyadicLastExitCellEvent n c C k) =
      dyadicPositiveLastExitRationalEvent n c C := by
  ext p
  constructor
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
    exact (dyadicLastExitCellFutureEvent_iff_selected n k c C p hk.1).mp hk.2
  · intro hp
    rw [Set.mem_iUnion]
    let L := negativeLastExitTime p c
    let k := Nat.floor (L * (2 : ℝ) ^ n)
    refine ⟨k, ?_⟩
    have hcell :=
      (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell n k c p).mpr (by simp [L, k, dyadicLastExitCell])
    exact ⟨hcell,
      (dyadicLastExitCellFutureEvent_iff_selected n k c C p hcell).mpr hp⟩

/-- The dyadic last-exit cell events are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicLastExitCellEvent
    (n : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) :
    Pairwise (Disjoint on dyadicLastExitCellEvent n c C) := by
  intro k j hne
  unfold Function.onFun
  rw [Set.disjoint_left]
  intro p hp hp'
  have hk := (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell
    n k c p).mp hp.1
  have hj := (negativeConditionedLastExitTimeCell_iff_dyadicLastExitCell
    n j c p).mp hp'.1
  exact hne (hk.symm.trans hj)

theorem measurableSet_dyadicLastExitCellEvent
    (n : ℕ) (c : ℝ≥0) (C : Set (ℚ → ℝ)) (hC : MeasurableSet C)
    (k : ℕ) : MeasurableSet (dyadicLastExitCellEvent n c C k) := by
  apply (measurableSet_negativeConditionedLastExitTimeCell
    _ _ c).inter
  exact measurableSet_dyadicLastExitCellFutureEvent n k c C hC

/-- The full dyadic partition turns the last-exit law into a countable sum of deterministic-time
kernel cell integrals. -/
theorem negativeConditionedDyadicLastExitEvent_measure_eq_tsum
    {ν : ℝ} {P B : Measure BrownianPath} [IsFiniteMeasure P] [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (c : ℝ≥0) (hc : 0 < c)
    (n : ℕ) (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    P.real (dyadicPositiveLastExitRationalEvent n (c : ℝ) C) =
      ∑' k, ∫ p in conditionedPositiveHistoryHitsOnInterval
          (dyadicLastExitCellStartTime n k) (dyadicLastExitCellEndTime n k) c,
        lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt
          (dyadicLastExitCellEndTime n k) p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt (dyadicLastExitCellEndTime n k) p - c)).real C
          ∂P := by
  let E := dyadicLastExitCellEvent n c C
  rw [← iUnion_dyadicLastExitCellEvent, measureReal_def,
    measure_iUnion (pairwiseDisjoint_dyadicLastExitCellEvent n c C) (fun k => measurableSet_dyadicLastExitCellEvent n c C hC k),
    ENNReal.tsum_toReal_eq (fun k => measure_ne_top P (E k))]
  apply tsum_congr
  intro k
  exact negativeConditionedDyadicLastExitCell_test_measure
    hP hB hν c hc n k C hC

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Concentration of the dyadic endpoint state

The selected dyadic endpoint state converges to the barrier almost surely. Hence its positive
excess over the barrier vanishes in probability. The dyadic cell sum uses exactly this tail bound
to pass reference-kernel tests to their entrance limit.
-/

/-- The selected dyadic endpoint state above the barrier. -/
def dyadicLastExitEndpointExcess
    (n : ℕ) (c : ℝ≥0) (p : BrownianPath) : ℝ :=
  conditionedPositiveStateAt
    (dyadicLastExitCeilingTime n (negativeLastExitTime p (c : ℝ))) p - (c : ℝ)

/-- The selected endpoint's positive excess over the barrier tends to zero in probability. -/
theorem tendsto_measureReal_dyadicLastExitEndpointExcess_ge
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (c : ℝ≥0) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto
      (P.real {p | δ ≤ dyadicLastExitEndpointExcess · c p})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hP.2.1
  let E : ℕ → Set BrownianPath := fun n =>
    {p | δ ≤ dyadicLastExitEndpointExcess n c p}
  have hY (n : ℕ) : Measurable (dyadicLastExitEndpointExcess n c) := by
    exact ((Measurable.neg measurable_brownianPath_evaluation).comp
      (((measurable_dyadicLastExitCeilingTime n).comp
        (measurable_negativeLastExitTime_joint.comp
          ((measurable_const).prodMk measurable_id))).prodMk
            measurable_id)).sub measurable_const
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le measurable_const (hY n)
  have hYlim : ∀ᵐ p ∂P, Tendsto
      (dyadicLastExitEndpointExcess · c p) atTop (𝓝 0) := by
    simpa [dyadicLastExitEndpointExcess] using
      (by
          filter_upwards [(ae_negativeConditionedLevelHitSet_nonempty_bddAbove hP hB hν c hc)] with p hp
          exact conditionedPositiveStateAt_dyadicLastExit_sub_tendsto_zero
            p _ hp.1 hp.2)
  have hflim : ∀ᵐ p ∂P, Tendsto
      (fun n => (E n).indicator (fun _ => (1 : ℝ)) p) atTop (𝓝 0) := by
    filter_upwards [hYlim] with p hp
    have hlt :=
      hp.eventually (Iio_mem_nhds hδ)
    have heq : (fun n => (E n).indicator (fun _ => (1 : ℝ)) p) =ᶠ[atTop]
        fun _ => 0 := by
      filter_upwards [hlt] with n hn
      simp [E, not_le_of_gt hn]
    exact tendsto_const_nhds.congr' heq.symm
  have hbound : ∀ n, ∀ᵐ p ∂P,
      ‖(E n).indicator (fun _ => (1 : ℝ)) p‖ ≤ 1 := by
    intro n
    filter_upwards [] with p
    by_cases hp : p ∈ E n <;> simp [hp]
  have hIntegral : Tendsto
      (fun n => ∫ p, (E n).indicator (fun _ => (1 : ℝ)) p ∂P)
      atTop (𝓝 0) :=
    by
      simpa using (tendsto_integral_filter_of_norm_le_const
        (Filter.Eventually.of_forall (by
          intro n
          exact (measurable_const.indicator (hE n)).aestronglyMeasurable))
        ⟨1, Filter.Eventually.of_forall hbound⟩ hflim)
  have hmass (n : ℕ) :
      (∫ p, (E n).indicator (fun _ => 1) p ∂P) = P.real (E n) :=
    integral_indicator_one (hE n)
  conv at hIntegral => arg 1; equals fun n => P.real (E n) =>
    funext n
    exact hmass n
  assumption

/-- The selected positive rational endpoint evaluation has the same tail as the state excess. -/
theorem dyadicPositiveLastExitRationalEvent_zero_eval_eq_endpoint_excess
    (n : ℕ) (c : ℝ≥0) (p : BrownianPath) :
    dyadicPositiveLastExitRationalEvals n c p 0 =
      dyadicLastExitEndpointExcess n c p := by
  let T := dyadicLastExitCeilingTime n (negativeLastExitTime p c)
  have hEval : dyadicPositiveLastExitRationalEvals n c p 0 =
      -dyadicLastExitPathApproximation n c p 0 := by
    simp only [dyadicPositiveLastExitRationalEvals, brownianPathRationalEvals]
    apply congrArg Neg.neg
    apply congrArg (dyadicLastExitPathApproximation n c p)
    apply Subtype.ext
    norm_num
  have hpath : dyadicLastExitPathApproximation n c p 0 = p T + c := by
    simp [dyadicLastExitPathApproximation, shiftPathAddConstant, T]
  simp only [hEval, hpath, dyadicLastExitEndpointExcess, conditionedPositiveStateAt]
  ring

/-!
# Initial coordinate of the reference entrance kernel

The reference kernel is a conditioned Brownian path reflected from its prescribed initial state.
Its rational evaluation at zero is therefore deterministic. This identifies the endpoint-tail test
in the dyadic cell formula with its state-space tail.
-/

/-- The reference kernel's time-zero coordinate is its starting state, in the sense of measures. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_initialIci
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν z δ : ℝ) (hν : 0 < ν) (hz : 0 < z) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real
      {y | δ ≤ y 0} = if δ ≤ z then 1 else 0 := by
  let K := brownianUpperConditionedReferenceFutureKernel B ν hν z
  have : IsProbabilityMeasure (brownianBelowConditionedLaw B ν z) :=
    isProbabilityMeasure_brownianBelowConditionedLaw B hB ν z hν hz
  have : IsProbabilityMeasure K := by
    simp [K, brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
    infer_instance
  /- The deterministic-time reference future starts at its prescribed positive state. -/
  have hzero : ∀ᵐ y ∂brownianUpperConditionedReferenceFutureKernel B ν hν z, y 0 = z := by
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
    have hEval : Measurable (brownianUpperConditionedPositiveRationalEvals z) :=
      measurable_brownianUpperConditionedPositiveRationalEvals.comp
        (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hEval.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    filter_upwards [brownianBelowConditionedLaw_eval_zero_ae B hB ν z hν hz]
      with q hq
    simp only [brownianUpperConditionedPositiveRationalEvals,
      brownianUpperConditionedPositivePath]
    conv_lhs => rhs; equals 0 =>
      apply Subtype.ext
      norm_num
    change z - q 0 = z
    rw [hq]
    ring
  by_cases hδz : δ ≤ z
  · have hset : {y : ℚ → ℝ | δ ≤ y 0} =ᵐ[K] Set.univ := by
      filter_upwards [hzero] with y hy
      simp [hy, hδz]
    rw [measureReal_def, measure_congr hset]
    simp [hδz]
  · have hset : {y : ℚ → ℝ | δ ≤ y 0} =ᵐ[K] (∅) := by
      filter_upwards [hzero] with y hy
      simp [hy, hδz]
    rw [measureReal_def]
    conv_lhs => rhs; rw [measure_congr hset]; simp
    simp [hδz]

/-!
# Real-valued finite projection limit of the reference kernel

The entrance-density convergence for the reference kernel is stated in `ℝ≥0∞`. This module
records its real-measure form and the corresponding one-sided filter limit at zero.
-/

/-- For every measurable finite-dimensional event on positive rational offsets, the real
probability under the reference kernel converges to its entrance probability as the start tends to
zero through positive values. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_projection_tendsto_entrance
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (Q : Measure BrownianPath) (ν : ℝ) (hν : 0 < ν)
    (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (n : ℕ) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    Tendsto
      (fun z => (brownianUpperConditionedReferenceFutureKernel B ν hν z).real
        {y | (fun i => y (offsets i)) ∈ A})
      (𝓝[>] (0 : ℝ))
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i))))) A).toReal) := by
  classical
  let project : (ℚ → ℝ) → (Fin n → ℝ) := fun y i => y (offsets i)
  let C : Set (ℚ → ℝ) := project ⁻¹' A
  have hproject : Measurable project :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  have hC : MeasurableSet C := hA.preimage hproject
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds : Fin n → ℝ≥0 := brownianFirstHitElapsed n ts
  have hds : ∀ i, 0 < ds i := by
    intro i
    exact brownianFirstHitElapsed_pos n ts (by
      intro i
      exact Real.toNNReal_pos.mpr (hoff i)) (by
      intro i j hij
      rw [← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ (hoff i).le,
        Real.coe_toNNReal _ (hoff j).le]
      exact_mod_cast hmono hij) i
  let M := volume.withDensity
    (brownianEntranceFinitePDF ν n ds)
  have hMprob : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa only [setLIntegral_univ] using
      lintegral_brownianEntranceFinitePDF_one Q ν hν hQ n ds hds
  have hMfinite : M A ≠ ∞ := measure_ne_top M A
  rw [Filter.tendsto_iff_seq_tendsto]
  intro xs hxs
  rcases tendsto_nhdsWithin_iff.mp hxs with ⟨hxlim, hxpos⟩
  let ys : ℕ → ℝ := fun k => if 0 < xs k then xs k else 1
  have hyspos : ∀ k, 0 < ys k := by
    intro k
    by_cases hk : 0 < xs k <;> simp [ys, hk]
  have hysEq : ys =ᶠ[atTop] xs := by
    filter_upwards [hxpos] with k hk
    have hk' : 0 < xs k := hk
    simp [ys, hk']
  have hkernel := brownianUpperConditionedReferenceFutureKernel_finite_projection_tendsto_entrance
    B hB Q ν 1 hν hQ (by norm_num) n offsets hoff hmono ys hyspos (hxlim.congr' hysEq.symm) A hA
  have hreal := (ENNReal.continuousAt_toReal hMfinite).tendsto.comp hkernel
  have hfun : (fun k =>
      (brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).real C) =
      fun k => ((brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).map
        project A).toReal := by
    funext k
    rw [measureReal_def, Measure.map_apply hproject hA]
  have hreal' : Tendsto
      (fun k => (brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).real C)
      atTop (𝓝 (M A).toReal) := by
    exact hfun ▸ hreal
  have hxy : (fun k =>
      (brownianUpperConditionedReferenceFutureKernel B ν hν (xs k)).real C) =ᶠ[atTop]
      fun k => (brownianUpperConditionedReferenceFutureKernel B ν hν (ys k)).real C := by
    filter_upwards [hxpos] with k hk
    have hk' : 0 < xs k := hk
    simp [ys, hk']
  have hseq := hreal'.congr' hxy.symm
  assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter Function MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Weighted mixture estimates for the dyadic last-exit cells

The deterministic-time cell formula is a mixture of reference kernels, weighted by the probability
of avoiding the barrier after the cell endpoint. This file supplies the elementary bounds used to
pass that mixture to the entrance kernel.
-/

private theorem exists_pos_radius_mem_nhdsWithin_zero
    {S : Set ℝ} (hS : S ∈ 𝓝[>] 0) :
    ∃ δ > 0, ∀ z, 0 < z → z < δ → z ∈ S := by
  rcases Metric.mem_nhdsWithin_iff.mp hS with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzd
  apply hball
  constructor
  · simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hz] using hzd
  · exact hz

private theorem conditionedH_positive_for_mixture {ν x : ℝ}
    (hν : 0 < ν) (hx : 0 < x) : 0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  linarith only [mul_pos hν hx]

/-- The avoidance weight is a subprobability weight, and it is positive precisely above the
barrier. -/
theorem lastExitAvoidanceFactor_bounds
    {ν c x : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    0 ≤ lastExitAvoidanceFactor ν c x ∧ lastExitAvoidanceFactor ν c x ≤ 1 := by
  by_cases hcx : c < x
  · rw [lastExitAvoidanceFactor, ite_eq_left hcx]
    have hden := conditionedH_positive_for_mixture hν (lt_trans hc hcx)
    constructor
    · exact div_nonneg (conditionedH_positive_for_mixture hν (sub_pos.mpr hcx)).le hden.le
    · rw [div_le_iff₀ hden]
      simpa using (by
          simp only [conditionedH, ite_eq_right hν.ne']
          apply sub_le_sub_left
          apply Real.exp_le_exp.mpr
          nlinarith)
  · simp [lastExitAvoidanceFactor, hcx]

/-- The avoidance weight is measurable as a function of the endpoint state. -/
theorem measurable_lastExitAvoidanceFactor (ν c : ℝ) :
    Measurable (lastExitAvoidanceFactor ν c) := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_conditionedH_ref ν).comp (measurable_id.sub measurable_const)).div
      (measurable_conditionedH_ref ν)) measurable_const

/-- A positive-start reference-kernel event has probability between zero and one. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_bounds
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν z : ℝ) (hν : 0 < ν) (hz : 0 < z)
    (C : Set (ℚ → ℝ)) :
    0 ≤ (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C ∧
      (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C ≤ 1 := by
  have : IsProbabilityMeasure
      (brownianBelowConditionedLaw B ν z) :=
    isProbabilityMeasure_brownianBelowConditionedLaw B hB ν z hν hz
  have : IsProbabilityMeasure
      (brownianUpperConditionedReferenceFutureKernel B ν hν z) := by
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
    infer_instance
  simp

/-- The positive-start reference kernel is a probability measure. -/
theorem brownianUpperConditionedReferenceFutureKernel_real_univ
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν z : ℝ) (hν : 0 < ν) (hz : 0 < z) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real Set.univ = 1 := by
  have : IsProbabilityMeasure
      (brownianBelowConditionedLaw B ν z) :=
    isProbabilityMeasure_brownianBelowConditionedLaw B hB ν z hν hz
  have : IsProbabilityMeasure
      (brownianUpperConditionedReferenceFutureKernel B ν hν z) := by
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
    infer_instance
  simp

/-- The finite-dimensional laws of the shifted path at the dyadic ceiling converge to the
entrance finite-dimensional law. The proof is a weighted-mixture estimate: near the barrier the
reference kernel is close to its entrance limit, while the total weight of endpoints away from the
barrier is the endpoint tail proved in `LastExitDyadicEndpointTail`. -/
theorem negativeConditionedDyadicLastExit_finiteProjection_tendsto_entrance
    {ν : ℝ} {P B Q : Measure BrownianPath} [IsFiniteMeasure P] [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (c : ℝ≥0) (hc : 0 < c)
    (ncoord : ℕ) (offsets : Fin ncoord → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (A : Set (Fin ncoord → ℝ)) (hA : MeasurableSet A) :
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
  let C : Set (ℚ → ℝ) := project ⁻¹' A
  have hCeq : C = {y | (fun i => y (offsets i)) ∈ A} := rfl
  have hproject : Measurable project :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  have hC : MeasurableSet C := hA.preimage hproject
  let ts : Fin ncoord → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds : Fin ncoord → ℝ≥0 := brownianFirstHitElapsed ncoord ts
  have hts0 : ∀ i, 0 < ts i := fun i => Real.toNNReal_pos.mpr (hoff i)
  have htsmono : StrictMono ts := by
    intro i j hij
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le,
      Real.coe_toNNReal _ (hoff j).le]
    exact_mod_cast hmono hij
  have hds : ∀ i, 0 < ds i := brownianFirstHitElapsed_pos ncoord ts hts0 htsmono
  let M : Measure (Fin ncoord → ℝ) :=
    volume.withDensity (brownianEntranceFinitePDF ν ncoord ds)
  have hMprob : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa only [setLIntegral_univ] using
      lintegral_brownianEntranceFinitePDF_one Q ν hν hQ ncoord ds hds
  let := hMprob
  let q : ℝ := M.real A
  have hq0 : 0 ≤ q := by exact measureReal_nonneg
  have hq1 : q ≤ 1 := by
    refine le_of_le_of_eq (measureReal_mono (subset_univ A)
      (measure_ne_top M Set.univ)) ?_
    simp
  let cell : ℕ → ℕ → Set BrownianPath := fun m => dyadicLastExitCellEvent m c Set.univ
  let hit : ℕ → ℕ → Set BrownianPath := fun m k =>
    conditionedPositiveHistoryHitsOnInterval
      (dyadicLastExitCellStartTime m k) (dyadicLastExitCellEndTime m k) c
  let endpoint : ℕ → ℕ → BrownianPath → ℝ := fun m k => conditionedPositiveStateAt (dyadicLastExitCellEndTime m k)
  let weight : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
    lastExitAvoidanceFactor ν c (endpoint m k p)
  let kernelProb : ℝ → ℝ := fun z =>
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real C
  let w : ℕ → ℕ → ℝ := fun m k => P.real (cell m k)
  let r : ℕ → ℕ → ℝ := fun m k =>
    ∫ p in hit m k, weight m k p * kernelProb (endpoint m k p - c) ∂P
  have hcellMeas (m k : ℕ) : MeasurableSet (cell m k) := by
    exact measurableSet_dyadicLastExitCellEvent m c Set.univ MeasurableSet.univ k
  have hcellDisj (m : ℕ) : Pairwise (Disjoint on cell m) := by
    intro k j hne
    exact pairwiseDisjoint_dyadicLastExitCellEvent m c Set.univ hne
  have hcellUnion (m : ℕ) : (⋃ k, cell m k) = Set.univ := by
    rw [iUnion_dyadicLastExitCellEvent]
    simp [dyadicPositiveLastExitRationalEvent]
  have hfilLe (t : ℝ≥0) :
      conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := by
    refine iSup_le fun s => iSup_le fun _ => ?_
    exact (measurable_conditionedPositiveProcessValue s).comap_le
  have hHitMeas (m k : ℕ) : MeasurableSet (hit m k) := by
    exact hfilLe (dyadicLastExitCellEndTime m k) _
      (measurableSet_conditionedPositiveHistoryHitsOnInterval _ _ _)
  have hcellMeasureTsum (m : ℕ) :
      (∑' k, P (cell m k)) = P Set.univ := by
    rw [← measure_iUnion (hcellDisj m) (hcellMeas m), hcellUnion]
  have hwSummable (m : ℕ) : Summable (w m) := by
    apply ENNReal.summable_toReal
    rw [hcellMeasureTsum]
    exact measure_ne_top P Set.univ
  have hwTsum (m : ℕ) : ∑' k, w m k = 1 := by
    refine Eq.trans (ENNReal.tsum_toReal_eq (fun k => measure_ne_top P _)).symm ?_
    simp [hcellMeasureTsum]
  have hweightIntegral (m k : ℕ) :
      w m k = ∫ p in hit m k, weight m k p ∂P := by
    have hformula := negativeConditionedDyadicLastExitCell_test_measure
      hP hB hν c hc m k Set.univ MeasurableSet.univ
    have hpoint : ∀ p ∈ hit m k,
        weight m k p *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (endpoint m k p - c)).real Set.univ = weight m k p := by
      intro p hp
      by_cases hx : c < endpoint m k p
      · have hz : 0 < endpoint m k p - c := sub_pos.mpr hx
        rw [brownianUpperConditionedReferenceFutureKernel_real_univ B hB ν
          (endpoint m k p - c) hν hz]
        simp
      · have hzero : weight m k p = 0 := by
          simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
        simp [hzero]
    have hH : MeasurableSet (hit m k) := by
      exact hHitMeas m k
    trans P.real (cell m k)
    · exact rfl
    trans ∫ p in hit m k, weight m k p *
      (brownianUpperConditionedReferenceFutureKernel B ν hν
        (endpoint m k p - c)).real Set.univ ∂P
    · assumption
    exact setIntegral_congr_fun hH hpoint
  have hkernelMeas : Measurable kernelProb := by
    /- The real mass of a measurable event under the reference kernel is measurable in its start. -/
    exact ENNReal.measurable_toReal.comp
      (Kernel.measurable_coe _ hC)
  have hweightMeas (m k : ℕ) : Measurable (weight m k) := by
    exact (measurable_lastExitAvoidanceFactor ν c).comp
      (measurable_conditionedPositiveStateAt _)
  have hkernelAtMeas (m k : ℕ) :
      Measurable (fun p => kernelProb (endpoint m k p - c)) := by
    fun_prop
  have hweightBound (m k : ℕ) (p : BrownianPath) :
      0 ≤ weight m k p ∧ weight m k p ≤ 1 := by
    exact lastExitAvoidanceFactor_bounds hν hc
  have hrIntegrable (m k : ℕ) :
      Integrable (fun p => weight m k p * kernelProb (endpoint m k p - c)) P := by
    apply Integrable.of_bound ((hweightMeas m k).mul (hkernelAtMeas m k)).aestronglyMeasurable 1
    filter_upwards [] with p
    by_cases hx : c < endpoint m k p
    · have hz : 0 < endpoint m k p - c := sub_pos.mpr hx
      have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds
        B hB ν (endpoint m k p - c) hν hz C
      have ha := hweightBound m k p
      change ‖weight m k p * kernelProb (endpoint m k p - c)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 hg.1)]
      bound
    · have ha : weight m k p = 0 := by
        simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
      simp [ha]
  have hwIntegrable (m k : ℕ) : Integrable (weight m k) P := by
    apply Integrable.of_bound (hweightMeas m k).aestronglyMeasurable 1
    filter_upwards [] with p
    have ha := hweightBound m k p
    change ‖weight m k p‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact ha.2
  have hrLeW (m k : ℕ) : r m k ≤ w m k := by
    rw [hweightIntegral]
    exact setIntegral_mono_on (hrIntegrable m k).integrableOn
      (hwIntegrable m k).integrableOn
      (hHitMeas m k)
      (fun p _ => by
        by_cases hx : c < endpoint m k p
        · have hz : 0 < endpoint m k p - c := sub_pos.mpr hx
          have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds
            B hB ν (endpoint m k p - c) hν hz C
          exact mul_le_of_le_one_right (hweightBound m k p).1 hg.2
        · have ha : weight m k p = 0 := by
            simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
          simp [ha])
  have hrNonneg (m k : ℕ) : 0 ≤ r m k := by
    have hmeasure := negativeConditionedDyadicLastExitCell_test_measure
      hP hB hν c hc m k C hC
    have hset : negativeConditionedLastExitTimeCell
        (dyadicLastExitCellStartTime m k) (dyadicLastExitCellEndTime m k) c ∩
          dyadicLastExitCellFutureEvent m k c C =
        dyadicLastExitCellEvent m c C k := by
      rfl
    rw [hset] at hmeasure
    conv_rhs => unfold r
    convert measureReal_nonneg using 1
    symm
    assumption
  have hrSummable (m : ℕ) : Summable (r m) := by
    refine Summable.of_nonneg_of_le (hrNonneg m) (hrLeW m) (hwSummable m)
  have hrTsumEq (m : ℕ) :
      (∑' k, r m k) =
        P.real (dyadicPositiveLastExitRationalEvent m c C) := by
    symm
    exact negativeConditionedDyadicLastExitEvent_measure_eq_tsum
      hP hB hν c hc m C hC
  have hkernelLimit :=
    brownianUpperConditionedReferenceFutureKernel_real_projection_tendsto_entrance
      B hB Q ν hν hQ ncoord offsets hoff hmono A hA
  have htailLimit (δ : ℝ) (hδ : 0 < δ) :
      Tendsto
        (fun m => P.real (dyadicPositiveLastExitRationalEvent m c
          {y | δ ≤ y 0})) atTop (𝓝 0) := by
    /- The cell-sum event that the selected future starts at least `δ` above the barrier has
probability tending to zero. -/
    have hset (n : ℕ) :
        dyadicPositiveLastExitRationalEvent n c {y | δ ≤ y 0} =
          {p | δ ≤ dyadicLastExitEndpointExcess n c p} := by
      ext p
      simp [dyadicPositiveLastExitRationalEvent, Set.mem_ofPred_eq,
        dyadicPositiveLastExitRationalEvent_zero_eval_eq_endpoint_excess]
    simpa only [hset] using
      tendsto_measureReal_dyadicLastExitEndpointExcess_ge hP hB hν c hc δ hδ
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε : ℝ := (q - a) / 4
    have hε : 0 < ε := by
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
        ((measurable_conditionedPositiveStateAt (dyadicLastExitCellEndTime m k)).sub
          measurable_const))
      · exact measurable_const
      · exact measurable_const
    have htailWeightInt (m k : ℕ) : Integrable (tailWeight m k) P := by
      apply Integrable.of_bound (htailWeightMeas m k).aestronglyMeasurable 1
      filter_upwards [] with p
      have ha := hweightBound m k p
      by_cases hz : δ ≤ endpoint m k p - c <;>
        simp [tailWeight, hz, Real.norm_eq_abs, abs_of_nonneg ha.1, ha.2]
    have htailCellEq (m k : ℕ) :
        tail m k = P.real (dyadicLastExitCellEvent m c {y | δ ≤ y 0} k) := by
      let D : Set (ℚ → ℝ) := {y | δ ≤ y 0}
      have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_pi_apply 0)
      have hformula := negativeConditionedDyadicLastExitCell_test_measure
        hP hB hν c hc m k D hD
      have hpoint : ∀ p ∈ hit m k,
          weight m k p *
            (brownianUpperConditionedReferenceFutureKernel B ν hν
              (endpoint m k p - c)).real D = tailWeight m k p := by
        intro p hp
        by_cases hx : c < endpoint m k p
        · have hz : 0 < endpoint m k p - c := sub_pos.mpr hx
          rw [brownianUpperConditionedReferenceFutureKernel_real_initialIci
            B hB ν (endpoint m k p - c) δ hν hz]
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
          unfold dyadicLastExitCellEvent at hp
          exact ⟨hp.1, Set.mem_univ _⟩)
        (measure_ne_top P (cell m k))
    have htailSummable (m : ℕ) : Summable (tail m) :=
      Summable.of_nonneg_of_le (htailNonneg m) (htailLeW m) (hwSummable m)
    have htailTsumEq (m : ℕ) :
        (∑' k, tail m k) =
          P.real (dyadicPositiveLastExitRationalEvent m c
            {y | δ ≤ y 0}) := by
      have hglobal := negativeConditionedDyadicLastExitEvent_measure_eq_tsum
        hP hB hν c hc m {y | δ ≤ y 0}
          (measurableSet_le measurable_const (measurable_pi_apply 0))
      refine Eq.trans ?_ hglobal.symm
      apply tsum_congr
      intro k
      have hformula := negativeConditionedDyadicLastExitCell_test_measure
        hP hB hν c hc m k {y | δ ≤ y 0}
          (measurableSet_le measurable_const (measurable_pi_apply 0))
      have hformula' :
          P.real (dyadicLastExitCellEvent m c {y | δ ≤ y 0} k) =
            ∫ p in hit m k,
              weight m k p *
                (brownianUpperConditionedReferenceFutureKernel B ν hν
                  (endpoint m k p - c)).real {y | δ ≤ y 0} ∂P := by
        assumption
      exact (htailCellEq m k).trans hformula'
    have htailTendsto : Tendsto (fun m => ∑' k, tail m k) atTop (𝓝 0) := by
      simpa [htailTsumEq] using htailLimit δ hδ
    have hlocal (m k : ℕ) :
        (q - ε) * w m k - tail m k ≤ r m k := by
      have hpoint : ∀ p ∈ hit m k,
          (q - ε) * weight m k p - tailWeight m k p ≤
            weight m k p * kernelProb (endpoint m k p - c) := by
        intro p hp
        have ha := hweightBound m k p
        by_cases hx : c < endpoint m k p
        · let z := endpoint m k p - c
          have hz : 0 < z := by exact sub_pos.mpr hx
          by_cases hzd : z < δ
          · have hval := hnear z hz hzd
            have hval' : q - ε < kernelProb z ∧ kernelProb z < q + ε := by
              simp only [Set.mem_ofPred_eq] at hval
              simpa only [kernelProb, hCeq] using hval
            have hbounds := hweightBound m k p
            have hlt : q - ε < kernelProb z := hval.1
            have hle : 0 ≤ tailWeight m k p := by
              dsimp [tailWeight]
              split_ifs <;> exact mul_nonneg ha.1 (by norm_num)
            have hzero : tailWeight m k p = 0 := by
              simp [tailWeight, z, not_le_of_gt hzd]
            nlinarith
          · have hdz : δ ≤ z := le_of_not_gt hzd
            have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds
              B hB ν z hν hz C
            have hq : 0 ≤ q := hq0
            have hqle : q ≤ 1 := hq1
            have ht : tailWeight m k p = weight m k p := by
              simp [tailWeight, z, hdz]
            nlinarith
        · have hzero : weight m k p = 0 := by
            simp [weight, lastExitAvoidanceFactor, endpoint, le_of_not_gt hx]
          have htailzero : tailWeight m k p = 0 := by
            have hnot : ¬ δ ≤ endpoint m k p - c := by
              intro hbad
              have hnonpos : endpoint m k p - c ≤ 0 :=
                sub_nonpos.mpr (le_of_not_gt hx)
              linarith
            simp [tailWeight, hnot]
          simp [hzero, htailzero]
      have hlin := setIntegral_mono_on
        (((hwIntegrable m k).const_mul (q - ε)).sub (htailWeightInt m k)).integrableOn
        (hrIntegrable m k).integrableOn
        (hHitMeas m k)
        hpoint
      have hrewrite :
          (∫ p in hit m k, (q - ε) * weight m k p - tailWeight m k p ∂P) =
            (q - ε) * w m k - tail m k := by
        rw [integral_sub (((hwIntegrable m k).const_mul (q - ε)).integrableOn)
                  (htailWeightInt m k).integrableOn,
          integral_const_mul]
        rw [hweightIntegral]
      simpa [hrewrite, r, tail] using hlin
    have hlocalUpper (m k : ℕ) :
        r m k ≤ (q + ε) * w m k + tail m k := by
      have hpoint : ∀ p ∈ hit m k,
          weight m k p * kernelProb (endpoint m k p - c) ≤
            (q + ε) * weight m k p + tailWeight m k p := by
        intro p hp
        have ha := hweightBound m k p
        by_cases hx : c < endpoint m k p
        · let z := endpoint m k p - c
          have hz : 0 < z := by exact sub_pos.mpr hx
          by_cases hzd : z < δ
          · have hval := hnear z hz hzd
            have hval' : q - ε < kernelProb z ∧ kernelProb z < q + ε := by
              simp only [Set.mem_ofPred_eq] at hval
              simpa only [kernelProb, hCeq] using hval
            have hlt : kernelProb z < q + ε := hval'.2
            have hzero : tailWeight m k p = 0 := by
              simp [tailWeight, z, not_le_of_gt hzd]
            nlinarith
          · have hdz : δ ≤ z := le_of_not_gt hzd
            have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds
              B hB ν z hν hz C
            have ht : tailWeight m k p = weight m k p := by
              simp [tailWeight, z, hdz]
            nlinarith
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
          (htailWeightInt m k)).integrableOn
        (hHitMeas m k)
        hpoint
      have hrewrite :
          (∫ p in hit m k,
            (q + ε) * weight m k p + tailWeight m k p ∂P) =
              (q + ε) * w m k + tail m k := by
        rw [integral_add (((hwIntegrable m k).const_mul (q + ε)).integrableOn)
                  (htailWeightInt m k).integrableOn,
          integral_const_mul]
        rw [hweightIntegral]
      simpa [hrewrite, r, tail] using hlin
    have hsumLower (m : ℕ) :
        q - ε - (∑' k, tail m k) ≤ ∑' k, r m k := by
      have hpoint : ∀ k, (q - ε) * w m k - tail m k ≤ r m k := hlocal m
      have hscaled : Summable ((q - ε) * w m ·) :=
        (hwSummable m).mul_left (q - ε)
      have hleftSummable : Summable (fun k => (q - ε) * w m k - tail m k) :=
        hscaled.sub (htailSummable m)
      have hsum := hleftSummable.tsum_le_tsum hpoint (hrSummable m)
      rw [hscaled.tsum_sub (htailSummable m), (hwSummable m).tsum_mul_left,
        hwTsum m] at hsum
      linarith
    have hsumUpper (m : ℕ) :
        (∑' k, r m k) ≤ q + ε + (∑' k, tail m k) := by
      have hpoint : ∀ k, r m k ≤ (q + ε) * w m k + tail m k := hlocalUpper m
      have hscaled : Summable ((q + ε) * w m ·) :=
        (hwSummable m).mul_left (q + ε)
      have hrightSummable : Summable (fun k => (q + ε) * w m k + tail m k) :=
        hscaled.add (htailSummable m)
      have hsum := (hrSummable m).tsum_le_tsum hpoint hrightSummable
      rw [hscaled.tsum_add (htailSummable m), (hwSummable m).tsum_mul_left,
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
    let ε : ℝ := (a - q) / 4
    have hε : 0 < ε := by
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
        ((measurable_conditionedPositiveStateAt (dyadicLastExitCellEndTime m k)).sub
          measurable_const)) <;> exact measurable_const
    have htailWeightInt (m k : ℕ) : Integrable (tailWeight m k) P := by
      apply Integrable.of_bound (htailWeightMeas m k).aestronglyMeasurable 1
      filter_upwards [] with p
      have ha := hweightBound m k p
      by_cases hz : δ ≤ endpoint m k p - c <;>
        simp [tailWeight, hz, Real.norm_eq_abs, abs_of_nonneg ha.1, ha.2]
    have htailCellEq (m k : ℕ) :
        tail m k = P.real (dyadicLastExitCellEvent m c {y | δ ≤ y 0} k) := by
      let D : Set (ℚ → ℝ) := {y | δ ≤ y 0}
      have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_pi_apply 0)
      have hformula := negativeConditionedDyadicLastExitCell_test_measure
        hP hB hν c hc m k D hD
      have hpoint : ∀ p ∈ hit m k,
          weight m k p *
            (brownianUpperConditionedReferenceFutureKernel B ν hν
              (endpoint m k p - c)).real D = tailWeight m k p := by
        intro p hp
        by_cases hx : c < endpoint m k p
        · have hz : 0 < endpoint m k p - c := sub_pos.mpr hx
          rw [brownianUpperConditionedReferenceFutureKernel_real_initialIci
            B hB ν (endpoint m k p - c) δ hν hz]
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
          unfold dyadicLastExitCellEvent at hp
          exact ⟨hp.1, Set.mem_univ _⟩)
        (measure_ne_top P (cell m k))
    have htailSummable (m : ℕ) : Summable (tail m) :=
      Summable.of_nonneg_of_le (htailNonneg m) (htailLeW m) (hwSummable m)
    have htailTsumEq (m : ℕ) :
        (∑' k, tail m k) =
          P.real (dyadicPositiveLastExitRationalEvent m c
            {y | δ ≤ y 0}) := by
      have hglobal := negativeConditionedDyadicLastExitEvent_measure_eq_tsum
        hP hB hν c hc m {y | δ ≤ y 0}
          (measurableSet_le measurable_const (measurable_pi_apply 0))
      refine Eq.trans ?_ hglobal.symm
      apply tsum_congr
      intro k
      have hformula := negativeConditionedDyadicLastExitCell_test_measure
        hP hB hν c hc m k {y | δ ≤ y 0}
          (measurableSet_le measurable_const (measurable_pi_apply 0))
      exact (htailCellEq m k).trans (by assumption)
    have htailTendsto : Tendsto (fun m => ∑' k, tail m k) atTop (𝓝 0) := by
      simpa [htailTsumEq] using htailLimit δ hδ
    have hlocalUpper (m k : ℕ) :
        r m k ≤ (q + ε) * w m k + tail m k := by
      have hpoint : ∀ p ∈ hit m k,
          weight m k p * kernelProb (endpoint m k p - c) ≤
            (q + ε) * weight m k p + tailWeight m k p := by
        intro p hp
        have ha := hweightBound m k p
        by_cases hx : c < endpoint m k p
        · let z := endpoint m k p - c
          have hz : 0 < z := by exact sub_pos.mpr hx
          by_cases hzd : z < δ
          · have hval := hnear z hz hzd
            have hval' : q - ε < kernelProb z ∧ kernelProb z < q + ε := by
              simp only [Set.mem_ofPred_eq] at hval
              simpa only [kernelProb, hCeq] using hval
            have hzero : tailWeight m k p = 0 := by
              simp [tailWeight, z, not_le_of_gt hzd]
            nlinarith
          · have hdz : δ ≤ z := le_of_not_gt hzd
            have hg := brownianUpperConditionedReferenceFutureKernel_real_bounds
              B hB ν z hν hz C
            have ht : tailWeight m k p = weight m k p := by
              simp [tailWeight, z, hdz]
            nlinarith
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
          (htailWeightInt m k)).integrableOn
        (hHitMeas m k)
        hpoint
      have hrewrite :
          (∫ p in hit m k,
            (q + ε) * weight m k p + tailWeight m k p ∂P) =
              (q + ε) * w m k + tail m k := by
        rw [integral_add (((hwIntegrable m k).const_mul (q + ε)).integrableOn)
                  (htailWeightInt m k).integrableOn,
          integral_const_mul]
        rw [hweightIntegral]
      simpa [hrewrite, r, tail] using hlin
    have hsumUpper (m : ℕ) :
        (∑' k, r m k) ≤ q + ε + (∑' k, tail m k) := by
      have hscaled : Summable ((q + ε) * w m ·) :=
        (hwSummable m).mul_left (q + ε)
      have hrightSummable : Summable (fun k => (q + ε) * w m k + tail m k) :=
        hscaled.add (htailSummable m)
      have hsum := (hrSummable m).tsum_le_tsum (hlocalUpper m) hrightSummable
      rw [hscaled.tsum_add (htailSummable m), (hwSummable m).tsum_mul_left,
        hwTsum m] at hsum
      linarith
    have heventuallyTail : ∀ᶠ m : ℕ in atTop, (∑' k, tail m k) < ε := by
      exact htailTendsto.eventually (Iio_mem_nhds hε)
    have heventuallyR : ∀ᶠ m : ℕ in atTop,
        P.real (dyadicPositiveLastExitRationalEvent m c C) < a := by
      filter_upwards [heventuallyTail] with m hm
      rw [← hrTsumEq m]
      have h := hsumUpper m
      dsimp [ε] at hε hm h ⊢
      linarith only [h, hm, hε]
    assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Path support from the conditioned entrance FDDs

The explicit entrance density is supported on the strictly negative half-line at every positive
time. Countably many rational evaluations and continuity then imply that a conditioned path stays
in the closed negative half-line for all times. This argument does not assert that the path cannot
touch zero at an irrational time.
-/

/-- At a deterministic positive time, the one-time marginal of a negative conditioned path is
strictly negative almost surely. -/
theorem ae_negativeConditionedPath_eval_lt_zero
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ p ∂P, p t < 0 := by
  let times : Fin 1 → ℝ≥0 := fun _ => t
  let X : BrownianPath → Fin 1 → ℝ := fun p _ => p t
  let A : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}
  let ρ : (Fin 1 → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal
    (max 0 (negativeConditionedFDDDensity ν [t] [x 0]))
  have htimes : ∀ i, 0 < times i := fun _ => ht
  have hmono : StrictMono times := by
    intro i j hij
    have hij' : i = j := Subsingleton.elim _ _
    subst j
    exact False.elim (lt_irrefl i hij)
  have hfdd := hP.2.2.2 1 (by norm_num) times htimes hmono
  have hlaw : P.map X = volume.withDensity ρ := by
    assumption
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (measurable_pi_apply 0)
  have hρzero : ∀ x ∈ A, ρ x = 0 := by
    intro x hx
    have hx0 : 0 ≤ x 0 := hx
    simp [ρ, negativeConditionedFDDDensity, conditionedPositiveEntranceDensity,
      not_lt.mpr hx0]
  have hRHS : (volume.withDensity ρ) A = 0 := by
    rw [withDensity_apply ρ hA]
    trans ∫⁻ x in A, (fun _ => 0) x
      ∂volume
    · apply setLIntegral_congr_fun hA
      assumption
    simp
  have hX : Measurable X := measurable_pi_iff.mpr fun _ =>
    ContinuousMap.measurable_eval t
  have hbad : P {p : BrownianPath | 0 ≤ p t} = 0 := by
    refine Eq.trans (Measure.map_apply hX hA).symm ?_
    exact hlaw ▸ hRHS
  rw [measure_eq_zero_iff_ae_notMem] at hbad
  filter_upwards [hbad] with p hp
  exact lt_of_not_ge (by exact hp)

/-- A negative conditioned path is nonpositive at every time, almost surely. The proof uses
strict negativity at each positive rational time and continuity; it allows a possible zero touch at
an irrational time. -/
theorem ae_negativeConditionedPath_nonpos_all_times
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P) :
    ∀ᵐ p ∂P, ∀ t : ℝ≥0, p t ≤ 0 := by
  have hrat : ∀ᵐ p ∂P, ∀ q : ({q : ℚ // 0 < (q : ℝ)}),
      p ⟨q, q.property.le⟩ < 0 := by
    rw [ae_all_iff]
    intro q
    exact ae_negativeConditionedPath_eval_lt_zero hP
      ⟨q, q.property.le⟩ q.property
  filter_upwards [hrat, hP.2.2.1] with p hpRat hp0
  intro t
  by_cases ht : t = 0
  · subst t
    simp [hp0]
  · have hpositive : ∀ q : ℚ, ∀ hq : 0 < (q : ℝ),
        0 ≤ (-p) ⟨q, hq.le⟩ := by
      intro q hq
      exact neg_nonneg.mpr (hpRat ⟨q, hq⟩).le
    have hval := (continuous_path_ge_iff_rational_ge _ 0 0 (by norm_num)).2
      (by
        assumption) t (by positivity)
    exact neg_nonneg.mp hval

end DOZZ.Proofs
