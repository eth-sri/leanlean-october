/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitFDDMarkov
public import DOZZ.Brownian.ConditionedKernelProbability
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Positive-coordinate finite-dimensional laws
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DOZZ.Proofs

/-- Coordinatewise reflection on a finite-dimensional real vector. -/
def conditionedCoordinateNegEquiv (ι : Type*) [Fintype ι] : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.neg ℝ

/-- Coordinatewise reflection preserves finite-dimensional Lebesgue measure. -/
theorem map_conditionedCoordinateNegEquiv_volume (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).map (conditionedCoordinateNegEquiv ι) = volume := by
  have : SigmaFinite ((volume : Measure ℝ).map Neg.neg) := by rw [Measure.map_neg_eq_self]; infer_instance
  rw [volume_pi]
  change (Measure.pi (fun _ : ι => (volume : Measure ℝ))).map (fun x i => -x i) = _
  rw [Measure.pi_map_pi (f := fun _ => Neg.neg) (fun _ => measurable_neg.aemeasurable)]
  simp only [Measure.map_neg_eq_self]

/-- Transport a density through a measure-preserving measurable equivalence. -/
theorem map_withDensity_of_measurePreserving_equiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (ν : Measure β)
    (hμ : MeasurePreserving e μ ν) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) :=
  Measure.ext fun s hs => by
    rw [Measure.map_apply e.measurable hs, withDensity_apply f (hs.preimage e.measurable),
      withDensity_apply (f ∘ e.symm) hs,
      setLIntegral_congr_fun (hs.preimage e.measurable) (fun x _ => by simp : ∀ x ∈ e ⁻¹' s, f x = f (e.symm (e x)))]
    conv_rhs => rw [← hμ.map_eq]
    exact (setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable).symm

theorem measurable_conditionedPositiveEntranceDensity_arg (ν t : ℝ) :
    Measurable (fun y : ℝ => conditionedPositiveEntranceDensity ν t y) := by
  classical
  by_cases hν : 0 ≤ ν
  · by_cases ht : 0 < t
    · have hset : MeasurableSet {y : ℝ | 0 < y} := measurableSet_lt measurable_const measurable_id
      have hform : Measurable (fun y : ℝ =>
          if ν = 0 then Real.sqrt (2 / Real.pi) * y ^ 2 / t ^ (3 / 2 : ℝ) * Real.exp (-y ^ 2 / (2 * t))
          else Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * (y * Real.sinh (ν * y) / ν) *
            Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2)) := by
        by_cases hν0 : ν = 0 <;> (simp [hν0]; fun_prop)
      let d : DecidablePred (fun y : ℝ => 0 < y) := fun _ => Classical.propDecidable _
      simpa [conditionedPositiveEntranceDensity, hν, ht] using
        @Measurable.ite ℝ ℝ _ _ _ _ (fun y : ℝ => 0 < y) d hset hform measurable_const
    · simp [conditionedPositiveEntranceDensity, hν, ht]
  · simp [conditionedPositiveEntranceDensity, hν]

/-- Joint measurability of the explicit positive Doob transition density in start and endpoint. -/
theorem measurable_conditionedPositiveTransitionDensity_pair (ν dt : ℝ) :
    Measurable (fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν dt z.1 z.2) := by
  classical
  by_cases hν : 0 ≤ ν
  · by_cases hdt : 0 < dt
    · have hset : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
      have hform : Measurable (fun z : ℝ × ℝ =>
          Real.exp (ν * (z.2 - z.1) - ν ^ 2 * dt / 2) *
            (brownianHeatDensity dt (z.2 - z.1) - brownianHeatDensity dt (z.2 + z.1)) *
            conditionedH ν z.2 / conditionedH ν z.1) := by
        by_cases hν0 : ν = 0 <;> (simp [brownianHeatDensity, hdt, conditionedH, hν0]; fun_prop)
      simpa [conditionedPositiveTransitionDensity, hν, hdt] using Measurable.ite hset hform measurable_const
    · simp [conditionedPositiveTransitionDensity, hν, hdt]
  · simp [conditionedPositiveTransitionDensity, hν]

/-- The entrance density is nonnegative everywhere for nonnegative drift and positive time. -/
theorem conditionedPositiveEntranceDensity_nonneg {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (y : ℝ) :
    0 ≤ conditionedPositiveEntranceDensity ν t y := by
  by_cases hy : 0 < y
  · by_cases hν0 : ν = 0
    · simp [conditionedPositiveEntranceDensity, ht, hy, hν0]; positivity
    · have hsinh : 0 < Real.sinh (ν * y) := Real.sinh_pos_iff.2 (mul_pos (lt_of_le_of_ne hν (Ne.symm hν0)) hy)
      simp only [conditionedPositiveEntranceDensity, hν, ht, hy, and_self, ite_true, hν0]; positivity
  · simp [conditionedPositiveEntranceDensity, hν, ht, hy]

/-- A finite transition chain has nonnegative density when its observation times are strictly
increasing after the starting time. -/
theorem conditionedPositiveTimeChainDensity_nonneg
    {ν t₀ x₀ : ℝ} (hν : 0 ≤ ν) (times values : List ℝ)
    (hlen : times.length = values.length) :
    0 ≤ conditionedPositiveTimeChainDensity ν t₀ x₀ times values := by
  induction times generalizing t₀ x₀ values with
  | nil => cases values <;> simp [conditionedPositiveTimeChainDensity]
  | cons t ts ih =>
    cases values with
    | nil => simp at hlen
    | cons x xs =>
      have hstep : 0 ≤ conditionedPositiveTransitionDensity ν (t - t₀) x₀ x := by
        by_cases ht : 0 < t - t₀
        · by_cases hx : 0 < x₀
          · exact conditionedPositiveTransitionDensity_nonneg hν ht hx x
          · simp [conditionedPositiveTransitionDensity, hν, ht, hx]
        · simp [conditionedPositiveTransitionDensity, hν, ht]
      simpa [conditionedPositiveTimeChainDensity] using mul_nonneg hstep (ih xs (by simpa using hlen))

/-- The positive entrance finite-dimensional density is pointwise nonnegative at positive,
strictly increasing observation times. -/
theorem conditionedPositiveFDDDensity_nonneg
    {ν : ℝ} (hν : 0 ≤ ν) (times values : List ℝ)
    (hlen : times.length = values.length) :
    0 ≤ conditionedPositiveFDDDensity ν times values := by
  cases times with
  | nil => cases values <;> simp [conditionedPositiveFDDDensity]
  | cons t ts =>
    cases values with
    | nil => simp at hlen
    | cons x xs =>
      have hent : 0 ≤ conditionedPositiveEntranceDensity ν t x := by
        by_cases ht : 0 < t
        · exact conditionedPositiveEntranceDensity_nonneg hν ht x
        · simp [conditionedPositiveEntranceDensity, hν, ht]
      simpa [conditionedPositiveFDDDensity] using
        mul_nonneg hent (conditionedPositiveTimeChainDensity_nonneg hν ts xs (by simpa using hlen))

/-- The entrance FDD density splits at the final coordinate of any nonempty finite past block.
This form is convenient when the FDD is reindexed as a past vector and a future vector. -/
theorem conditionedPositiveFDDDensity_append_split
    (ν t₀ x₀ : ℝ) (pastTimes pastValues futureTimes futureValues : List ℝ)
    (hpast : pastTimes.length = pastValues.length) :
    conditionedPositiveFDDDensity ν (t₀ :: (pastTimes ++ futureTimes))
        (x₀ :: (pastValues ++ futureValues)) =
      conditionedPositiveFDDDensity ν (t₀ :: pastTimes) (x₀ :: pastValues) *
        conditionedPositiveTimeChainDensity ν
          (conditionedPositiveLastTime t₀ pastTimes)
          (conditionedPositiveLastState x₀ pastValues) futureTimes futureValues := by
  rw [conditionedPositiveFDDDensity_split ν t₀ x₀ pastTimes pastValues futureTimes futureValues hpast,
    conditionedPositiveFDDDensity_cons]

theorem conditionedPositiveLastTime_ofFn_tail {k : ℕ} (f : Fin (k + 1) → ℝ) :
    conditionedPositiveLastTime (f 0) (List.ofFn fun i : Fin k => f i.succ) = f (Fin.last k) := by
  induction k with
  | zero => simp [conditionedPositiveLastTime]
  | succ k ih => rw [List.ofFn_succ, conditionedPositiveLastTime]; simpa [Fin.last] using ih fun i => f i.succ

theorem conditionedPositiveLastState_ofFn_tail {k : ℕ} (f : Fin (k + 1) → ℝ) :
    conditionedPositiveLastState (f 0) (List.ofFn fun i : Fin k => f i.succ) = f (Fin.last k) := by
  induction k with
  | zero => simp [conditionedPositiveLastState]
  | succ k ih => rw [List.ofFn_succ, conditionedPositiveLastState]; simpa [Fin.last] using ih fun i => f i.succ

/-- The explicit positive entrance FDD density on a finite vector, in the `max 0` convention of
`DOZZ.IsNegativeConditionedBrownianLaw`. -/
noncomputable def conditionedPositiveFDDVectorDensity (ν : ℝ) {n : ℕ}
    (times : Fin n → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x)))

/-- The finite future transition-chain density on a vector of future observations. -/
noncomputable def conditionedPositiveFutureVectorDensity (ν : ℝ) {k n : ℕ}
    (times : Fin (k + 1) → ℝ) (futureTimes : Fin n → ℝ)
    (x : Fin (k + 1) → ℝ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν
    (times (Fin.last k)) (x (Fin.last k)) (List.ofFn futureTimes) (List.ofFn y)))

private lemma measurable_posTimeChain (ν : ℝ) : ∀ (n : ℕ) (t₀ : ℝ) (times : Fin n → ℝ),
    Measurable (fun z : ℝ × (Fin n → ℝ) =>
      conditionedPositiveTimeChainDensity ν t₀ z.1 (List.ofFn times) (List.ofFn z.2))
  | 0, _, _ => by simp [conditionedPositiveTimeChainDensity]
  | n + 1, t₀, times => by
    simp only [List.ofFn_succ, conditionedPositiveTimeChainDensity]
    have htail : Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) => (z.2 0, fun i : Fin n => z.2 i.succ)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk
        (measurable_pi_iff.2 fun i : Fin n => (measurable_pi_apply i.succ).comp measurable_snd)
    exact ((measurable_conditionedPositiveTransitionDensity_pair ν (times 0 - t₀)).comp
        (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul
      ((measurable_posTimeChain ν n (times 0) (fun i : Fin n => times i.succ)).comp htail)

private lemma measurable_posFDD (ν : ℝ) : ∀ (n : ℕ) (times : Fin n → ℝ),
    Measurable (fun x : Fin n → ℝ => conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x))
  | 0, _ => by simp [conditionedPositiveFDDDensity]
  | n + 1, times => by
    simp only [List.ofFn_succ, conditionedPositiveFDDDensity]
    have htail : Measurable (fun x : Fin (n + 1) → ℝ => (x 0, fun i : Fin n => x i.succ)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply i.succ)
    exact ((measurable_conditionedPositiveEntranceDensity_arg ν (times 0)).comp (measurable_pi_apply 0)).mul
      ((measurable_posTimeChain ν n (times 0) (fun i : Fin n => times i.succ)).comp htail)

theorem measurable_conditionedPositiveFDDVectorDensity (ν : ℝ) {n : ℕ} (times : Fin n → ℝ) :
    Measurable (conditionedPositiveFDDVectorDensity ν times) :=
  ENNReal.measurable_ofReal.comp (Measurable.max measurable_const (measurable_posFDD ν n times))

theorem measurable_conditionedPositiveFutureVectorDensity (ν : ℝ) {k n : ℕ}
    (times : Fin (k + 1) → ℝ) (futureTimes : Fin n → ℝ) :
    Measurable (Function.uncurry (conditionedPositiveFutureVectorDensity ν times futureTimes)) := by
  have hin : Measurable (fun z : (Fin (k + 1) → ℝ) × (Fin n → ℝ) => (z.1 (Fin.last k), z.2)) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd
  have hval : Measurable (fun z : (Fin (k + 1) → ℝ) × (Fin n → ℝ) =>
      conditionedPositiveTimeChainDensity ν (times (Fin.last k)) (z.1 (Fin.last k))
        (List.ofFn futureTimes) (List.ofFn z.2)) :=
    (measurable_posTimeChain ν n (times (Fin.last k)) futureTimes).comp hin
  exact ENNReal.measurable_ofReal.comp (Measurable.max measurable_const hval)

/-- The positive-coordinate FDD of any law satisfying the negative FDD characterization
`DOZZ.IsNegativeConditionedBrownianLaw`. The density is kept in `max 0` form, exactly as in
that characterization. -/
theorem negativeConditionedLaw_positiveFDD
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (n : ℕ) (hn : 0 < n) (times : Fin n → NNReal)
    (htimes : ∀ i, 0 < (times i : ℝ)) (hmono : StrictMono times) :
    P.map (fun p i => -(p (times i))) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
          (List.ofFn fun i => (times i : ℝ)) (List.ofFn fun i => x i)))) := by
  set neg := conditionedCoordinateNegEquiv (Fin n)
  have hvol : MeasurePreserving neg (volume : Measure (Fin n → ℝ)) volume :=
    ⟨neg.measurable, map_conditionedCoordinateNegEquiv_volume (Fin n)⟩
  have heval : Measurable (fun p : BrownianPath => fun i => p (times i)) :=
    measurable_pi_iff.2 fun i => ContinuousMap.measurable_eval (times i)
  have hneg_eq : (fun x : Fin n → ℝ => negativeConditionedFDDDensity ν (List.ofFn fun i => (times i : ℝ)) (List.ofFn x)) =
      fun x => conditionedPositiveFDDDensity ν (List.ofFn fun i => (times i : ℝ)) (List.ofFn (neg x)) := funext fun x => by
    have hv : List.ofFn x = (List.ofFn (neg x)).map Neg.neg := by
      change List.ofFn x = (List.ofFn fun i => -x i).map Neg.neg
      rw [List.map_ofFn]; congr 1; funext i; simp
    rw [hv, negativeConditionedFDDDensity_reflect]
  have hdensity : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (max 0
      (negativeConditionedFDDDensity ν (List.ofFn fun i => (times i : ℝ)) (List.ofFn fun i => x i)))) := by
    have hfun : (fun x : Fin n → ℝ => ENNReal.ofReal (max 0
        (negativeConditionedFDDDensity ν (List.ofFn fun i => (times i : ℝ)) (List.ofFn fun i => x i)))) =
      fun x => ENNReal.ofReal (max 0
        (conditionedPositiveFDDDensity ν (List.ofFn fun i => (times i : ℝ)) (List.ofFn (neg x)))) :=
      funext fun x => congrArg (fun r => ENNReal.ofReal (max 0 r)) (congrFun hneg_eq x)
    rw [hfun]
    exact ENNReal.measurable_ofReal.comp (Measurable.max measurable_const ((measurable_posFDD ν n _).comp neg.measurable))
  rw [show P.map (fun p i => -(p (times i))) = (P.map (fun p i => p (times i))).map neg by
        rw [Measure.map_map neg.measurable heval]; rfl,
    hP.2.2.2 n hn times htimes hmono,
    map_withDensity_of_measurePreserving_equiv neg volume volume hvol _ hdensity]
  congr 1; funext x; dsimp only [Function.comp_apply]
  have hv : List.ofFn (fun i => neg.symm x i) = (List.ofFn fun i => x i).map Neg.neg := by
    change List.ofFn (fun i => -x i) = _; rw [List.map_ofFn]; rfl
  rw [hv, negativeConditionedFDDDensity_reflect]

/-- At every strictly increasing finite observation grid, splitting immediately after the final
past coordinate turns the path FDD into the past density followed by the explicit future
transition-chain kernel. This is the finite past/future cylinder measure factorization. -/
theorem negativeConditionedLaw_finitePastFuture_compProd
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    {k n : ℕ} (pastTimes : Fin (k + 1) → NNReal) (futureTimes : Fin n → NNReal)
    (hPastPos : ∀ i, 0 < (pastTimes i : ℝ))
    (hFuturePos : ∀ i, 0 < (futureTimes i : ℝ))
    (hmono : StrictMono (Fin.append pastTimes futureTimes)) :
    P.map (fun p =>
      (fun i => -(p (pastTimes i)), fun j => -(p (futureTimes j))) :
        BrownianPath → (Fin (k + 1) → ℝ) × (Fin n → ℝ)) =
      ((volume : Measure (Fin (k + 1) → ℝ)).withDensity
        (conditionedPositiveFDDVectorDensity ν (fun i => (pastTimes i : ℝ)))) ⊗ₘ
        (Kernel.const (Fin (k + 1) → ℝ) (volume : Measure (Fin n → ℝ))).withDensity
          (conditionedPositiveFutureVectorDensity ν
            (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))) := by
  set totalTimes : Fin ((k + 1) + n) → NNReal := Fin.append pastTimes futureTimes
  set e : (Fin ((k + 1) + n) → ℝ) ≃ᵐ ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin ((k + 1) + n) => ℝ) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (k + 1) ⊕ Fin n => ℝ))
  have heappend (x : Fin (k + 1) → ℝ) (y : Fin n → ℝ) : e (Fin.append x y) = (x, y) := by
    change Equiv.sumPiEquivProdPi (fun _ : Fin (k + 1) ⊕ Fin n => ℝ)
      ((Equiv.piCongrLeft (fun _ : Fin ((k + 1) + n) => ℝ) finSumFinEquiv).symm (Fin.append x y)) = (x, y)
    ext i <;> simp [Equiv.sumPiEquivProdPi_apply, Equiv.piCongrLeft_symm_apply, Fin.append_left, Fin.append_right]
  have hvol : MeasurePreserving e (volume : Measure (Fin ((k + 1) + n) → ℝ))
      (volume : Measure ((Fin (k + 1) → ℝ) × (Fin n → ℝ))) :=
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin ((k + 1) + n) => ℝ)
      (finSumFinEquiv : Fin (k + 1) ⊕ Fin n ≃ Fin ((k + 1) + n))).symm).trans
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (k + 1) ⊕ Fin n => ℝ))
  set f := conditionedPositiveFDDVectorDensity ν (fun i => (pastTimes i : ℝ))
  set g := conditionedPositiveFutureVectorDensity ν (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
  have hf := measurable_conditionedPositiveFDDVectorDensity ν (fun i => (pastTimes i : ℝ))
  have hg := measurable_conditionedPositiveFutureVectorDensity ν (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
  have htotalPos : ∀ i, 0 < (totalTimes i : ℝ) :=
    Fin.addCases (fun j => by simpa [totalTimes] using hPastPos j) (fun j => by simpa [totalTimes] using hFuturePos j)
  have hevalTotal : Measurable (fun p : BrownianPath => fun i => -(p (totalTimes i))) :=
    measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval (totalTimes i)).neg
  have hmapPair : (fun p : BrownianPath => (fun i => -(p (pastTimes i)), fun j => -(p (futureTimes j)))) =
      e ∘ (fun p i => -(p (totalTimes i))) := funext fun p => by
    dsimp only [Function.comp_def]
    rw [show (fun i => -(p (totalTimes i))) = Fin.append (fun i => -(p (pastTimes i))) (fun j => -(p (futureTimes j))) from
      funext (Fin.addCases (fun j => by simp [totalTimes, Fin.append_left]) (fun j => by simp [totalTimes, Fin.append_right]))]
    exact (heappend _ _).symm
  have hfactor : conditionedPositiveFDDVectorDensity ν (fun i => (totalTimes i : ℝ)) =
      fun z => f (e z).1 * g (e z).1 (e z).2 := funext fun z => by
    set x := (e z).1; set y := (e z).2
    have hz : z = Fin.append x y := e.injective (by simp [x, y, heappend])
    rw [hz]
    have hTimes : List.ofFn (fun i : Fin ((k + 1) + n) => (totalTimes i : ℝ)) =
        List.ofFn (fun i : Fin (k + 1) => (pastTimes i : ℝ)) ++ List.ofFn (fun i : Fin n => (futureTimes i : ℝ)) := by
      rw [show (fun i : Fin ((k + 1) + n) => (totalTimes i : ℝ)) =
        Fin.append (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ)) from
        funext (Fin.addCases (fun j => by simp [totalTimes, Fin.append_left]) (fun j => by simp [totalTimes, Fin.append_right])),
        List.ofFn_fin_append]
    have hpNN := conditionedPositiveFDDDensity_nonneg hP.1
      (List.ofFn fun i : Fin (k + 1) => (pastTimes i : ℝ)) (List.ofFn x) (by simp)
    have hfNN := conditionedPositiveTimeChainDensity_nonneg (t₀ := (pastTimes (Fin.last k) : ℝ)) (x₀ := x (Fin.last k))
      hP.1 (List.ofFn fun i : Fin n => (futureTimes i : ℝ)) (List.ofFn y) (by simp)
    dsimp only [f, g, conditionedPositiveFDDVectorDensity, conditionedPositiveFutureVectorDensity]
    rw [hTimes, List.ofFn_fin_append, List.ofFn_succ, List.ofFn_succ (f := x), List.cons_append, List.cons_append,
      conditionedPositiveFDDDensity_append_split _ _ _ _ _ _ _ (by simp),
      conditionedPositiveLastTime_ofFn_tail (fun i : Fin (k + 1) => (pastTimes i : ℝ)),
      conditionedPositiveLastState_ofFn_tail x]
    rw [List.ofFn_succ, List.ofFn_succ (f := x)] at hpNN
    rw [max_eq_right (mul_nonneg hpNN hfNN), max_eq_right hpNN, max_eq_right hfNN, ENNReal.ofReal_mul hpNN]
  have hcomp : ((volume : Measure (Fin (k + 1) → ℝ)).withDensity f) ⊗ₘ
      (Kernel.const (Fin (k + 1) → ℝ) (volume : Measure (Fin n → ℝ))).withDensity g =
      (volume : Measure ((Fin (k + 1) → ℝ) × (Fin n → ℝ))).withDensity (fun z => f z.1 * g z.1 z.2) := by
    have : IsSFiniteKernel ((Kernel.const (Fin (k + 1) → ℝ) (volume : Measure (Fin n → ℝ))).withDensity g) :=
      Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
    rw [Measure.withDensity_compProd_withDensity hf hg, Measure.compProd_const, ← Measure.volume_eq_prod]
  rw [hmapPair, ← Measure.map_map e.measurable hevalTotal,
    negativeConditionedLaw_positiveFDD hP ((k + 1) + n) (by omega) totalTimes htotalPos hmono]
  change ((volume : Measure (Fin ((k + 1) + n) → ℝ)).withDensity
      (conditionedPositiveFDDVectorDensity ν (fun i => (totalTimes i : ℝ)))).map e =
    ((volume : Measure (Fin (k + 1) → ℝ)).withDensity f) ⊗ₘ
      (Kernel.const (Fin (k + 1) → ℝ) (volume : Measure (Fin n → ℝ))).withDensity g
  have hdm : Measurable (fun z : Fin ((k + 1) + n) → ℝ => f (e z).1 * g (e z).1 (e z).2) :=
    ((hf.comp measurable_fst).mul (hg.comp (measurable_fst.prodMk measurable_snd))).comp e.measurable
  rw [hfactor, map_withDensity_of_measurePreserving_equiv e volume volume hvol _ hdm, hcomp]
  congr 1; funext z; simp

/-- The two-time positive-coordinate law factors into the entrance density and one Doob
transition density. This is the first finite-dimensional deterministic-time Markov split used
to identify the future kernel. -/
theorem negativeConditionedLaw_twoTime_positiveFDD
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (t₀ dt : NNReal) (ht₀ : 0 < (t₀ : ℝ)) (hdt : 0 < (dt : ℝ)) :
    P.map (fun p => (-(p t₀), -(p (t₀ + dt)))) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun z =>
        ENNReal.ofReal (max 0 (conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1 *
          conditionedPositiveTransitionDensity ν (dt : ℝ) z.1 z.2))) := by
  set times : Fin 2 → NNReal := ![t₀, t₀ + dt]
  have htime : ∀ i, 0 < (times i : ℝ) := fun i => by
    fin_cases i
    · exact ht₀
    · exact add_pos_of_pos_of_nonneg ht₀ dt.2
  have hmono : StrictMono times := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [times]
  set e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  set g : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (max 0
    (conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1 * conditionedPositiveTransitionDensity ν (dt : ℝ) z.1 z.2))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (Measurable.max measurable_const
    (((measurable_conditionedPositiveEntranceDensity_arg ν (t₀ : ℝ)).comp measurable_fst).mul
      (measurable_conditionedPositiveTransitionDensity_pair ν (dt : ℝ))))
  have heval : Measurable (fun p : BrownianPath => fun i => -(p (times i))) :=
    measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval (times i)).neg
  have hdensity : (fun x : Fin 2 → ℝ => ENNReal.ofReal (max 0
      (conditionedPositiveFDDDensity ν (List.ofFn fun i => (times i : ℝ)) (List.ofFn fun i => x i)))) =
      fun x => g (e x) := funext fun x => by
    simp [g, e, times, NNReal.coe_add, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity]
  have hge : Measurable (fun x : Fin 2 → ℝ => g (e x)) := hg.comp e.measurable
  rw [show (fun p : BrownianPath => (-(p t₀), -(p (t₀ + dt)))) = e ∘ (fun p i => -(p (times i))) from
        funext fun p => by ext <;> simp [e, times],
    ← Measure.map_map e.measurable heval,
    negativeConditionedLaw_positiveFDD hP 2 (by norm_num) times htime hmono,
    hdensity, map_withDensity_of_measurePreserving_equiv e volume volume (volume_preserving_finTwoArrow ℝ) _ hge]
  exact congrArg volume.withDensity (funext fun z => by simp)

end DOZZ.Proofs
