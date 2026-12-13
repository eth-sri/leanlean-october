/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedEntranceProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-!
# Deterministic last-exit kernel cancellation

This is the kernel algebra in the post-last-exit part of `thm:reversal`. Conditioning the
positive Doob process to avoid `c` changes its killed kernel to the same Doob kernel shifted by
`c`. The probabilistic conditioning itself is at a deterministic time.
-/

/-- The avoidance probability, conditional on the current positive state. -/
def lastExitAvoidanceFactor (ν c y : ℝ) : ℝ :=
  if c < y then conditionedH ν (y - c) / conditionedH ν y else 0

/-!
# Positive-coordinate factorization of conditioned entrance FDDs

The characterization `DOZZ.IsNegativeConditionedBrownianLaw` is stated for negative paths.
Reflecting every coordinate gives the positive entrance law, whose finite-dimensional density is
an entrance density followed by the positive Doob transition chain. This is the explicit density
factorization used in deterministic-time Markov calculations.
-/

/-- The positive conditioned transition chain over an ordered list of absolute observation times.
The initial state is observed at time `t₀`; each later factor uses the elapsed time since the
preceding observation. -/
def conditionedPositiveTimeChainDensity (ν t₀ x₀ : ℝ) :
    List ℝ → List ℝ → ℝ
  | [], [] => 1
  | t :: ts, x :: xs =>
      conditionedPositiveTransitionDensity ν (t - t₀) x₀ x *
        conditionedPositiveTimeChainDensity ν t x ts xs
  | _, _ => 0
termination_by times _ => times.length

/-- The positive-coordinate form of the entrance finite-dimensional density. -/
def conditionedPositiveFDDDensity (ν : ℝ) : List ℝ → List ℝ → ℝ
  | [], [] => 1
  | t :: ts, x :: xs =>
      conditionedPositiveEntranceDensity ν t x *
        conditionedPositiveTimeChainDensity ν t x ts xs
  | _, _ => 0

/-- Reflecting the state and every later coordinate in the negative transition chain gives
exactly the positive Doob transition chain. -/
theorem negativeConditionedTransitionChainDensity_reflect
    (ν t x : ℝ) (times values : List ℝ) :
    negativeConditionedTransitionChainDensity ν t (-x) times (values.map fun y => -y) =
      conditionedPositiveTimeChainDensity ν t x times values := by
  induction times generalizing t x values with
  | nil =>
      cases values <;>
        simp [negativeConditionedTransitionChainDensity,
          conditionedPositiveTimeChainDensity]
  | cons s ss ih =>
      cases values with
      | nil =>
          simp [negativeConditionedTransitionChainDensity,
            conditionedPositiveTimeChainDensity]
      | cons y ys =>
          simp [negativeConditionedTransitionChainDensity,
            conditionedPositiveTimeChainDensity, negativeConditionedTransitionDensity, ih]

/-- The negative entrance density, after reflecting its coordinates, is the explicit
positive entrance density and transition chain. -/
theorem negativeConditionedFDDDensity_reflect
    (ν : ℝ) (times values : List ℝ) :
    negativeConditionedFDDDensity ν times (values.map fun y => -y) =
      conditionedPositiveFDDDensity ν times values := by
  cases times with
  | nil =>
      cases values <;>
        simp [negativeConditionedFDDDensity, conditionedPositiveFDDDensity]
  | cons t ts =>
      cases values with
      | nil =>
          rfl
      | cons x xs =>
          simp [negativeConditionedFDDDensity, conditionedPositiveFDDDensity, List.map_cons, negativeConditionedTransitionChainDensity_reflect]

/-- The positive finite-dimensional density factors at its first observation into the entrance
density and the successive transition densities. -/
theorem conditionedPositiveFDDDensity_cons
    (ν t : ℝ) (x : ℝ) (times values : List ℝ) :
    conditionedPositiveFDDDensity ν (t :: times) (x :: values) =
      conditionedPositiveEntranceDensity ν t x *
        conditionedPositiveTimeChainDensity ν t x times values := by
  rfl

/-- The final observation time after appending a finite ordered history to a starting time. -/
def conditionedPositiveLastTime (t₀ : ℝ) : List ℝ → ℝ
  | [] => t₀
  | t :: ts => conditionedPositiveLastTime t ts

/-- The final state after appending a finite state history to a starting state. -/
def conditionedPositiveLastState (x₀ : ℝ) : List ℝ → ℝ
  | [] => x₀
  | x :: xs => conditionedPositiveLastState x xs

/-- A continuous path stays in the closed half-line `[c,∞)` after `t` exactly when it does so at
all rational times after `t`. For strict avoidance of the boundary, a separate no-tangency result
is needed; continuity alone only gives this closed-barrier statement. -/
theorem continuous_path_ge_iff_rational_ge
    (p : BrownianPath) (t c : ℝ) (ht : 0 ≤ t) :
    (∀ s : ℝ≥0, t < s → c ≤ p s) ↔
      ∀ q : ℚ, ∀ hq : t < q,
        c ≤ p ⟨q, le_trans ht hq.le⟩ := by
  constructor
  · intro h q hq
    bound
  · intro h s hts
    by_contra hnot
    let F : ℝ → ℝ := fun x => p ⟨max x 0, le_max_right _ _⟩
    have hmax : Continuous (fun x : ℝ => max x 0) :=
      continuous_max.comp (continuous_id.prodMk continuous_const)
    have hF := p.continuous.comp (hmax.subtype_mk (fun x => le_max_right x 0))
    have hFs : F s = p s := by
      unfold F
      congr 1
      exact Subtype.ext (max_eq_left (by norm_num))
    let U := {x | t < x ∧ F x < c}
    have hUnonempty : U.Nonempty := ⟨s, hts, by simpa [hFs] using lt_of_not_ge hnot⟩
    obtain ⟨q, hqU⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioi.inter (isOpen_Iio.preimage hF)) hUnonempty
    have hqU' : t < q ∧ F q < c := hqU
    have hq0 : (0 : ℝ) ≤ q := le_trans ht (le_of_lt hqU'.1)
    have hqF : F q = p ⟨q, hq0⟩ := by
      unfold F
      congr 1
      exact Subtype.ext (max_eq_left hq0)
    have hqbound := h q hqU'.1
    apply (not_lt_of_ge hqbound)
    simpa [hqF] using hqU'.2

/-!
# Positive-coordinate finite-dimensional laws

The path-law characterization `DOZZ.IsNegativeConditionedBrownianLaw` is stated for negative
coordinates. This file transports each of its finite-dimensional laws through coordinatewise
reflection, preserving the Lebesgue density and exposing the positive entrance density used in
the deterministic-time Markov split.
-/

/-- Coordinatewise reflection on a finite-dimensional real vector. -/
def conditionedCoordinateNegEquiv (ι : Type*) [Fintype ι] : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.neg ℝ

/-- Coordinatewise reflection preserves finite-dimensional Lebesgue measure. -/
theorem map_conditionedCoordinateNegEquiv_volume (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).map (conditionedCoordinateNegEquiv ι) = volume := by
  let : SigmaFinite ((volume : Measure ℝ).map Neg.neg) := by
    rw [Measure.map_neg_eq_self]
    infer_instance
  trans (Measure.pi (fun _ : ι => (volume : Measure ℝ))).map (fun x i => -x i)
  · rfl
  trans Measure.pi (fun _ : ι => (volume : Measure ℝ))
  · rw [Measure.pi_map_pi (f := fun _ => Neg.neg) (fun _ => measurable_neg.aemeasurable)]
    simp only [Measure.map_neg_eq_self]
  rfl

/-- Transport a density through a measure-preserving measurable equivalence. -/
theorem map_withDensity_of_measurePreserving_equiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (ν : Measure β)
    (hμ : MeasurePreserving e μ ν) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply f (hs.preimage e.measurable),
    withDensity_apply (f ∘ e.symm) hs]
  trans ∫⁻ x in e ⁻¹' s, f (e.symm (e x)) ∂μ
  · simp
  conv_rhs => rw [← hμ.map_eq]
  exact (setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable).symm

/-- Reindex a finite vector into its past and future coordinate blocks. -/
def conditionedFiniteVectorSplitEquiv (m n : ℕ) :
    (Fin (m + n) → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

@[simp]
theorem conditionedFiniteVectorSplitEquiv_append (m n : ℕ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    conditionedFiniteVectorSplitEquiv m n (Fin.append x y) = (x, y) := by
  change Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)
      ((Equiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv).symm
        (Fin.append x y)) = (x, y)
  ext i <;> simp [Equiv.sumPiEquivProdPi_apply,
    Equiv.piCongrLeft_symm_apply, Fin.append_left, Fin.append_right]

/-- If a finite-dimensional density splits into a past factor and a future factor depending on
the past endpoint, its law is the composition product of the past law and the future density
kernel. This is the measure-level form of finite-cylinder Markov factorization. -/
theorem map_withDensity_conditionedFiniteVectorSplit
    (m n : ℕ) (f : (Fin m → ℝ) → ℝ≥0∞)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable (Function.uncurry g))
    (hgtop : ∀ x y, g x y ≠ ∞) :
    (volume.withDensity
      (fun z => f (conditionedFiniteVectorSplitEquiv m n z).1 *
        g (conditionedFiniteVectorSplitEquiv m n z).1
          (conditionedFiniteVectorSplitEquiv m n z).2)).map
        (conditionedFiniteVectorSplitEquiv m n) =
      (volume.withDensity f) ⊗ₘ
        (Kernel.const (Fin m → ℝ) volume).withDensity g := by
  let e := conditionedFiniteVectorSplitEquiv m n
  have hdensity : Measurable (fun z =>
      f (e z).1 * g (e z).1 (e z).2) := by
    fun_prop
  rw [map_withDensity_of_measurePreserving_equiv e volume volume (by
      exact
        ((volume_measurePreserving_piCongrLeft _
          finSumFinEquiv).symm).trans
          (volume_measurePreserving_sumPiEquivProdPi
            _)) _ hdensity]
  rw [show (volume.withDensity f) ⊗ₘ
      (Kernel.const _ volume).withDensity g =
    volume.withDensity
      (fun z => f z.1 * g z.1 z.2) by
    let : IsSFiniteKernel
        ((Kernel.const _ volume).withDensity g) :=
      Kernel.IsSFiniteKernel.withDensity _ hgtop
    rw [Measure.withDensity_compProd_withDensity hf hg,
      Measure.compProd_const, ← Measure.volume_eq_prod]]
  congr 1
  funext z
  simp

private theorem measurable_negativeConditionedTransitionDensity_pair
    (ν dt : ℝ) :
    Measurable (fun z : ℝ × ℝ => negativeConditionedTransitionDensity ν dt z.1 z.2) := by
  classical
  by_cases hν : 0 ≤ ν
  · by_cases hdt : 0 < dt
    · have hset : MeasurableSet {z : ℝ × ℝ | 0 < -z.1 ∧ 0 < -z.2} := by
        measurability
      let : DecidablePred (fun z : ℝ × ℝ => 0 < -z.1 ∧ 0 < -z.2) :=
        fun z => Classical.propDecidable _
      simpa [negativeConditionedTransitionDensity, conditionedPositiveTransitionDensity,
        hν, hdt] using
        @Measurable.ite (ℝ × ℝ) ℝ _ _ _ _
          (fun z => 0 < -z.1 ∧ 0 < -z.2) this hset (by
            by_cases hν0 : ν = 0
            · simp [brownianHeatDensity, hdt, conditionedH, hν0]
              fun_prop
            · simp [brownianHeatDensity, hdt, conditionedH, hν0]
              fun_prop) measurable_const
    · simp [negativeConditionedTransitionDensity, conditionedPositiveTransitionDensity, hν, hdt]
  · simp [negativeConditionedTransitionDensity, conditionedPositiveTransitionDensity, hν]

theorem measurable_conditionedPositiveEntranceDensity_arg
    (ν t : ℝ) : Measurable (fun y : ℝ => conditionedPositiveEntranceDensity ν t y) := by
  classical
  by_cases hν : 0 ≤ ν
  · by_cases ht : 0 < t
    · let : DecidablePred (fun y : ℝ => 0 < y) := fun y => Classical.propDecidable _
      simpa [conditionedPositiveEntranceDensity, hν, ht] using
        @Measurable.ite ℝ ℝ _ _ _ _ (fun y : ℝ => 0 < y) this (measurableSet_lt measurable_const measurable_id) (by
          by_cases hν0 : ν = 0
          · simp [hν0]
            fun_prop
          · simp [hν0]
            fun_prop) measurable_const
    · simp [conditionedPositiveEntranceDensity, hν, ht]
  · simp [conditionedPositiveEntranceDensity, hν]

/-- Joint measurability of the explicit positive Doob transition density in start and endpoint. -/
theorem measurable_conditionedPositiveTransitionDensity_pair
    (ν dt : ℝ) :
    Measurable (fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν dt z.1 z.2) := by
  have hneg := measurable_negativeConditionedTransitionDensity_pair ν dt
  have hreflect :=
    measurable_fst.neg.prodMk measurable_snd.neg
  have hfun : (fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν dt z.1 z.2) =
      (fun z => negativeConditionedTransitionDensity ν dt (-z.1) (-z.2)) := by
    funext z
    simp [negativeConditionedTransitionDensity]
  measurability

/-- The entrance density is nonnegative everywhere for nonnegative drift and positive time. -/
theorem conditionedPositiveEntranceDensity_nonneg
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (y : ℝ) :
    0 ≤ conditionedPositiveEntranceDensity ν t y := by
  by_cases hy : 0 < y
  · by_cases hν0 : ν = 0
    · simp [conditionedPositiveEntranceDensity, ht, hy, hν0]
      positivity
    · simp only [conditionedPositiveEntranceDensity, hν, ht, hy, and_self, ite_true, hν0]
      positivity
  · simp [conditionedPositiveEntranceDensity, hν, ht, not_lt.mpr (le_of_not_gt hy)]

/-- A finite transition chain has nonnegative density when its observation times are strictly
increasing after the starting time. -/
theorem conditionedPositiveTimeChainDensity_nonneg
    {ν t₀ x₀ : ℝ} (hν : 0 ≤ ν) (times values : List ℝ)
    (hlen : times.length = values.length) :
    0 ≤ conditionedPositiveTimeChainDensity ν t₀ x₀ times values := by
  induction times generalizing t₀ x₀ values with
  | nil =>
      cases values <;> simp [conditionedPositiveTimeChainDensity]
  | cons t ts ih =>
      cases values with
      | nil => simp at hlen
      | cons x xs =>
          have conditionedPositiveTransitionDensity_nonneg_any :
              0 ≤ conditionedPositiveTransitionDensity ν (t - t₀) x₀ x := by
            by_cases ht : 0 < (t - t₀)
            · by_cases hx : 0 < x₀
              · exact conditionedPositiveTransitionDensity_nonneg hν ht hx x
              · simp [conditionedPositiveTransitionDensity, hν, ht, not_lt.mpr (le_of_not_gt hx)]
            · simp [conditionedPositiveTransitionDensity, hν, not_lt.mpr (le_of_not_gt ht)]
          simpa [conditionedPositiveTimeChainDensity] using mul_nonneg (conditionedPositiveTransitionDensity_nonneg_any) (ih (t₀ := t) (x₀ := x) xs (by simpa using hlen))

/-- The positive entrance finite-dimensional density is pointwise nonnegative at positive,
strictly increasing observation times. -/
theorem conditionedPositiveFDDDensity_nonneg
    {ν : ℝ} (hν : 0 ≤ ν) (times values : List ℝ)
    (hlen : times.length = values.length) :
    0 ≤ conditionedPositiveFDDDensity ν times values := by
  cases times with
  | nil =>
      cases values <;> simp [conditionedPositiveFDDDensity]
  | cons t ts =>
      cases values with
      | nil => simp at hlen
      | cons x xs =>
          refine mul_nonneg (by
              by_cases ht : 0 < t
              · exact conditionedPositiveEntranceDensity_nonneg hν ht x
              · simp [conditionedPositiveEntranceDensity, hν, not_lt.mpr (le_of_not_gt ht)]) (conditionedPositiveTimeChainDensity_nonneg hν ts xs ?_)
          simpa using hlen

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
  /- The explicit entrance FDD density splits at the state reached after any finite ordered past.
The right factor is exactly the finite transition density started at that deterministic state. -/
  have conditionedPositiveFDDDensity_split :
      conditionedPositiveFDDDensity ν (t₀ :: (pastTimes ++ futureTimes))
          (x₀ :: (pastValues ++ futureValues)) =
        (conditionedPositiveEntranceDensity ν t₀ x₀ *
          conditionedPositiveTimeChainDensity ν t₀ x₀ pastTimes pastValues) *
          conditionedPositiveTimeChainDensity ν
            (conditionedPositiveLastTime t₀ pastTimes)
            (conditionedPositiveLastState x₀ pastValues) futureTimes futureValues := by
    rw [conditionedPositiveFDDDensity_cons,
      show conditionedPositiveTimeChainDensity ν t₀ x₀
            (pastTimes ++ futureTimes) (pastValues ++ futureValues) =
          conditionedPositiveTimeChainDensity ν t₀ x₀ pastTimes pastValues *
            conditionedPositiveTimeChainDensity ν
              (conditionedPositiveLastTime t₀ pastTimes)
              (conditionedPositiveLastState x₀ pastValues) futureTimes futureValues by
          induction pastTimes generalizing t₀ x₀ pastValues with
          | nil =>
              cases pastValues with
              | nil => simp [conditionedPositiveTimeChainDensity,
                  conditionedPositiveLastTime, conditionedPositiveLastState]
              | cons x xs => simp at hpast
          | cons t ts ih =>
              cases pastValues with
              | nil => simp at hpast
              | cons x xs =>
                  simp only [List.cons_append, conditionedPositiveTimeChainDensity,
                    conditionedPositiveLastTime, conditionedPositiveLastState]
                  grind]
    ring
  rw [conditionedPositiveFDDDensity_split,
    conditionedPositiveFDDDensity_cons]

theorem conditionedPositiveLastTime_ofFn_tail {k : ℕ} (f : Fin (k + 1) → ℝ) :
    conditionedPositiveLastTime (f 0) (List.ofFn (f ·.succ)) =
      f (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.ofFn_succ, conditionedPositiveLastTime]
      exact ih (f ·.succ)

theorem conditionedPositiveLastState_ofFn_tail {k : ℕ} (f : Fin (k + 1) → ℝ) :
    conditionedPositiveLastState (f 0) (List.ofFn (f ·.succ)) =
      f (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.ofFn_succ, conditionedPositiveLastState]
      exact ih (f ·.succ)

private theorem measurable_negativeConditionedTransitionChainDensity_ofFn
    (ν : ℝ) : ∀ (n : ℕ) (t₀ : ℝ) (times : Fin n → ℝ),
      Measurable (fun z : ℝ × (Fin n → ℝ) =>
          negativeConditionedTransitionChainDensity ν t₀ z.1
          (List.ofFn times) (List.ofFn z.2)) := by
  intro n
  induction n with
  | zero =>
      intro t₀ times
      simp [negativeConditionedTransitionChainDensity]
  | succ n ih =>
      intro t₀ times
      have hinput : Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) =>
          (z.2 0, fun i : Fin n => z.2 i.succ)) := by
        fun_prop
      simp only [List.ofFn_succ, negativeConditionedTransitionChainDensity]
      exact ((measurable_negativeConditionedTransitionDensity_pair ν
        _).comp
          (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul ((ih (times 0) (times ·.succ)).comp hinput)

private theorem measurable_negativeConditionedFDDDensity_ofFn
    (ν : ℝ) : ∀ (n : ℕ) (times : Fin n → ℝ),
      Measurable (fun x : Fin n → ℝ =>
        negativeConditionedFDDDensity ν (List.ofFn times) (List.ofFn x)) := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      intro times
      have hinput : Measurable (fun x : Fin (n + 1) → ℝ =>
          (x 0, fun i : Fin n => x i.succ)) := by
        fun_prop
      have hentrance : Measurable (fun x : Fin (n + 1) → ℝ =>
          conditionedPositiveEntranceDensity ν (times 0) (-x 0)) := (measurable_conditionedPositiveEntranceDensity_arg ν (times 0)).comp
          (measurable_pi_apply 0).neg
      have hchain := (measurable_negativeConditionedTransitionChainDensity_ofFn ν n
          (times 0) (fun i : Fin n => times i.succ)).comp hinput
      simp only [List.ofFn_succ, negativeConditionedFDDDensity]
      fun_prop

/-- The explicit positive entrance FDD density on a finite vector, in the `max 0` convention of
`DOZZ.IsNegativeConditionedBrownianLaw`. -/
def conditionedPositiveFDDVectorDensity (ν : ℝ) {n : ℕ}
    (times : Fin n → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x)))

/-- The finite future transition-chain density on a vector of future observations. -/
def conditionedPositiveFutureVectorDensity (ν : ℝ) {k n : ℕ}
    (times : Fin (k + 1) → ℝ) (futureTimes : Fin n → ℝ)
    (x : Fin (k + 1) → ℝ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν
    (times (Fin.last k)) (x (Fin.last k))
    (List.ofFn futureTimes) (List.ofFn y)))

private theorem measurable_conditionedPositiveTimeChainDensity_ofFn
    (ν : ℝ) : ∀ (n : ℕ) (t₀ : ℝ) (times : Fin n → ℝ),
      Measurable (fun z : ℝ × (Fin n → ℝ) =>
        conditionedPositiveTimeChainDensity ν t₀ z.1
          (List.ofFn times) (List.ofFn z.2)) := by
  intro n
  induction n with
  | zero =>
      intro t₀ times
      simp [conditionedPositiveTimeChainDensity]
  | succ n ih =>
      intro t₀ times
      have hinput : Measurable (fun z : ℝ × (Fin (n + 1) → ℝ) =>
          (z.2 0, fun i : Fin n => z.2 i.succ)) := by
        fun_prop
      simp only [List.ofFn_succ, conditionedPositiveTimeChainDensity]
      exact ((measurable_conditionedPositiveTransitionDensity_pair ν
        _).comp
          (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul ((ih (times 0) (times ·.succ)).comp hinput)

theorem measurable_conditionedPositiveFDDVectorDensity (ν : ℝ) {n : ℕ}
    (times : Fin n → ℝ) :
    Measurable (conditionedPositiveFDDVectorDensity ν times) := by
  have hneg := (measurable_negativeConditionedFDDDensity_ofFn ν n times).comp
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).neg)
  have hEq : (fun x : Fin n → ℝ =>
      conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x)) =
      fun x => negativeConditionedFDDDensity ν (List.ofFn times)
        (List.ofFn fun i => -x i) := by
    funext x
    have hvals : List.ofFn (fun i => -x i) =
        (List.ofFn x).map Neg.neg := by
      simp [Function.comp_def]
    exact hvals ▸ (negativeConditionedFDDDensity_reflect ν _
      (List.ofFn x)).symm
  conv => rhs; unfold conditionedPositiveFDDVectorDensity
  have hfun : (fun x : Fin n → ℝ => ENNReal.ofReal (max 0
      (conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x)))) =
    (fun x => ENNReal.ofReal (max 0
        (negativeConditionedFDDDensity ν (List.ofFn times)
        (List.ofFn fun i => -x i)))) := by
    funext x
    exact congrArg (fun z => ENNReal.ofReal (max 0 z)) (congrFun hEq x)
  measurability

theorem measurable_conditionedPositiveFutureVectorDensity (ν : ℝ) {k n : ℕ}
    (times : Fin (k + 1) → ℝ) (futureTimes : Fin n → ℝ) :
    Measurable (Function.uncurry (conditionedPositiveFutureVectorDensity ν times futureTimes)) := by
  let last := Fin.last k
  have hinput : Measurable (fun z : (Fin (k + 1) → ℝ) × (Fin n → ℝ) =>
      (z.1 last, z.2)) := by
    fun_prop
  have hval := (measurable_conditionedPositiveTimeChainDensity_ofFn ν n
      (times last) futureTimes).comp ((measurable_fst.comp hinput).prodMk
      (measurable_snd.comp hinput))
  have hEq : Function.uncurry (conditionedPositiveFutureVectorDensity ν times futureTimes) =
      fun z => ENNReal.ofReal (max 0
        (conditionedPositiveTimeChainDensity ν (times last) (z.1 last)
          (List.ofFn futureTimes) (List.ofFn z.2))) := by
    funext z
    rfl
  measurability

/-- The positive-coordinate FDD of any law satisfying the negative FDD characterization
`DOZZ.IsNegativeConditionedBrownianLaw`. The density is kept in `max 0` form, exactly as in
that characterization. -/
theorem negativeConditionedLaw_positiveFDD
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (n : ℕ) (hn : 0 < n) (times : Fin n → NNReal)
    (htimes : ∀ i, 0 < times i) (hmono : StrictMono times) :
    P.map (fun p i => -p (times i)) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
          (List.ofFn fun i => (times i : ℝ)) (List.ofFn fun i => x i)))) := by
  let neg := conditionedCoordinateNegEquiv (Fin n)
  have hnegmeas : Measurable neg := neg.measurable
  have hfd := hP.2.2.2 n hn times htimes hmono
  have heval : Measurable (fun p : BrownianPath => fun i => p (times i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact ContinuousMap.measurable_eval _
  have hdensity : Measurable (fun x : Fin n → ℝ =>
      ENNReal.ofReal (max 0 (negativeConditionedFDDDensity ν
        (List.ofFn fun i => times i) (List.ofFn x)))) := ENNReal.measurable_ofReal.comp (Measurable.max measurable_const
    (measurable_negativeConditionedFDDDensity_ofFn ν n
      _))
  conv_lhs => equals (P.map (fun p i => p (times i))).map neg =>
    rw [Measure.map_map neg.measurable heval]
    rfl
  rw [hfd,
    map_withDensity_of_measurePreserving_equiv neg volume volume ⟨hnegmeas, map_conditionedCoordinateNegEquiv_volume (Fin n)⟩ _ hdensity]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [show List.ofFn (neg.symm x) =
    (List.ofFn x).map Neg.neg by
    rw [List.map_ofFn]
    rfl,
    negativeConditionedFDDDensity_reflect]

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
        (conditionedPositiveFDDVectorDensity ν
          (fun i => (pastTimes i : ℝ)))) ⊗ₘ
        (Kernel.const (Fin (k + 1) → ℝ) (volume : Measure (Fin n → ℝ))).withDensity
          (conditionedPositiveFutureVectorDensity ν
            (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))) := by
  let totalTimes : Fin ((k + 1) + n) → NNReal := Fin.append pastTimes futureTimes
  let e := conditionedFiniteVectorSplitEquiv (k + 1) n
  let evalTotal : BrownianPath → Fin ((k + 1) + n) → ℝ :=
    fun p i => -(p (totalTimes i))
  let evalPast : BrownianPath → Fin (k + 1) → ℝ :=
    fun p i => -(p (pastTimes i))
  let evalFuture : BrownianPath → Fin n → ℝ :=
    fun p i => -(p (futureTimes i))
  let f :=
    conditionedPositiveFDDVectorDensity ν (fun i => (pastTimes i : ℝ))
  let g :=
    conditionedPositiveFutureVectorDensity ν
      (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
  have hevalTotal : Measurable evalTotal := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval (totalTimes i)).neg
  have hfd := negativeConditionedLaw_positiveFDD hP ((k + 1) + n) (by omega)
    totalTimes (by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [totalTimes] using hPastPos j
      · intro j
        simpa [totalTimes] using hFuturePos j) hmono
  have hf := measurable_conditionedPositiveFDDVectorDensity ν
      (fun i => (pastTimes i : ℝ))
  have hg := measurable_conditionedPositiveFutureVectorDensity ν
      (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
  have hgtop : ∀ x y, g x y ≠ ∞ := by
    intro x y
    exact ENNReal.ofReal_ne_top
  have heappend (x : Fin (k + 1) → ℝ) (y : Fin n → ℝ) :
      e (Fin.append x y) = (x, y) :=
    conditionedFiniteVectorSplitEquiv_append (k + 1) n x y
  have heval : evalTotal = fun p => Fin.append (evalPast p) (evalFuture p) := by
    funext p
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [evalTotal, evalPast, totalTimes, Fin.append_left]
    · intro j
      simp [evalTotal, evalFuture, totalTimes, Fin.append_right]
  have hmapPair : (fun p => (evalPast p, evalFuture p)) = e ∘ evalTotal := by
    funext p
    exact heval ▸ (heappend (evalPast p) (evalFuture p)).symm
  have hPastListValues (x : Fin (k + 1) → ℝ) :
      List.ofFn x = x 0 :: List.ofFn (fun i : Fin k => x i.succ) :=
    List.ofFn_succ
  have hfactor : (fun z : Fin ((k + 1) + n) → ℝ =>
      conditionedPositiveFDDVectorDensity ν
        (fun i => (totalTimes i : ℝ)) z) =
      fun z => f (e z).1 * g (e z).1 (e z).2 := by
    funext z
    let x := (e z).1
    let y := (e z).2
    rw [show z = Fin.append x y by
      apply e.injective
      simp [x, y, heappend]]
    have hTimesVec :
        (fun i : Fin ((k + 1) + n) => (totalTimes i : ℝ)) =
          Fin.append (fun i : Fin (k + 1) => (pastTimes i : ℝ))
            (fun i : Fin n => (futureTimes i : ℝ)) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [totalTimes, Fin.append_left]
      · intro j
        simp [totalTimes, Fin.append_right]
    have hsplit := conditionedPositiveFDDDensity_append_split ν
      (pastTimes 0 : ℝ) (x 0)
      (List.ofFn fun i : Fin k => (pastTimes i.succ : ℝ))
      (List.ofFn fun i : Fin k => x i.succ)
      (List.ofFn fun i : Fin n => (futureTimes i : ℝ)) (List.ofFn y) (by simp)
    have hpastNonneg' : 0 ≤ conditionedPositiveFDDDensity ν
        ((pastTimes 0 : ℝ) :: List.ofFn (fun i : Fin k => (pastTimes i.succ : ℝ)))
        (x 0 :: List.ofFn (fun i : Fin k => x i.succ)) := by
      simpa using conditionedPositiveFDDDensity_nonneg hP.1
        (List.ofFn fun i : Fin (k + 1) => (pastTimes i : ℝ)) (List.ofFn x) (by simp)
    have hfutureNonneg := conditionedPositiveTimeChainDensity_nonneg (t₀ := pastTimes (Fin.last k))
        (x₀ := x (Fin.last k)) hP.1
        (List.ofFn fun i : Fin n => (futureTimes i : ℝ)) (List.ofFn y) (by simp)
    change ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
        (List.ofFn fun i : Fin ((k + 1) + n) => (totalTimes i : ℝ))
        (List.ofFn (Fin.append x y)))) =
      conditionedPositiveFDDVectorDensity ν (fun i => (pastTimes i : ℝ))
          (e (Fin.append x y)).1 *
        conditionedPositiveFutureVectorDensity ν
          (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
          (e (Fin.append x y)).1 (e (Fin.append x y)).2
    rw [heappend]
    dsimp [conditionedPositiveFutureVectorDensity, conditionedPositiveFDDVectorDensity]
    rw [hTimesVec, List.ofFn_fin_append, List.ofFn_fin_append x y, List.ofFn_succ,
      hPastListValues, List.cons_append, List.cons_append]
    rw [hsplit, conditionedPositiveLastTime_ofFn_tail
          (fun i : Fin (k + 1) => (pastTimes i : ℝ)),
      conditionedPositiveLastState_ofFn_tail x,
      max_eq_right (mul_nonneg hpastNonneg' hfutureNonneg), max_eq_right hpastNonneg',
      max_eq_right hfutureNonneg, ENNReal.ofReal_mul hpastNonneg']
  trans (P.map evalTotal).map e
  · rw [hmapPair, Measure.map_map e.measurable hevalTotal]
  trans ((volume : Measure (Fin ((k + 1) + n) → ℝ)).withDensity
    (conditionedPositiveFDDVectorDensity ν
      (fun i => (totalTimes i : ℝ)))).map e
  · rw [hfd]; rfl
  have hwd := congrArg
    (fun d : (Fin ((k + 1) + n) → ℝ) → ℝ≥0∞ =>
      (volume : Measure (Fin ((k + 1) + n) → ℝ)).withDensity d) hfactor
  exact congrArg (fun μ : Measure (Fin ((k + 1) + n) → ℝ) => μ.map e) hwd ▸ map_withDensity_conditionedFiniteVectorSplit (k + 1) n f g hf hg hgtop

/-- The two-time positive-coordinate law factors into the entrance density and one Doob
transition density. This is the first finite-dimensional deterministic-time Markov split used
to identify the future kernel. -/
theorem negativeConditionedLaw_twoTime_positiveFDD
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (t₀ dt : NNReal) (ht₀ : 0 < t₀) (hdt : 0 < dt) :
    P.map (fun p => (-p t₀, -p (t₀ + dt))) =
      volume.withDensity (fun z =>
        ENNReal.ofReal (max 0 (conditionedPositiveEntranceDensity ν t₀ z.1 *
          conditionedPositiveTransitionDensity ν dt z.1 z.2))) := by
  let times := ![t₀, t₀ + dt]
  have hmono : StrictMono times := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [times]
  have hfd := negativeConditionedLaw_positiveFDD hP 2 (by norm_num) times (by
    intro i
    fin_cases i <;> simp only [times]
    · exact ht₀
    · exact add_pos_of_pos_of_nonneg ht₀ dt.2) hmono
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let d : (Fin 2 → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (max 0
    (conditionedPositiveFDDDensity ν (List.ofFn fun i => times i)
      (List.ofFn x)))
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (max 0
    (conditionedPositiveEntranceDensity ν t₀ z.1 *
      conditionedPositiveTransitionDensity ν dt z.1 z.2))
  have hg : Measurable g := by
    exact ENNReal.measurable_ofReal.comp
      (Measurable.max measurable_const (((measurable_conditionedPositiveEntranceDensity_arg ν t₀).comp measurable_fst).mul (measurable_conditionedPositiveTransitionDensity_pair ν dt)))
  have hdensity : (fun x => g (e x)) = d := by
    funext x
    have he : e x = (x 0, x 1) := rfl
    have hvaluesList : List.ofFn x = [x 0, x 1] := by
      simp
    change g (e x) = ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
      (List.ofFn fun i => times i) (List.ofFn fun i => x i)))
    rw [he, show List.ofFn (fun i : Fin 2 => (times i : ℝ)) =
      [(t₀ : ℝ), (t₀ : ℝ) + (dt : ℝ)] by
      rfl,
      hvaluesList]
    unfold g
    simp [conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity,
      add_sub_cancel_left]
  calc
    P.map (fun p => (-p t₀, -p (t₀ + dt))) =
        (P.map (fun p i => -p (times i))).map e := by
          rw [Measure.map_map e.measurable (by
            apply measurable_pi_iff.mpr
            intro i
            exact (ContinuousMap.measurable_eval (times i)).neg)]
          rfl
    _ = (volume.withDensity d).map e := by
          rw [hfd]
    _ = volume.withDensity (d ∘ e.symm) := map_withDensity_of_measurePreserving_equiv e volume volume (volume_preserving_finTwoArrow ℝ) _
            (hdensity ▸ hg.comp e.measurable)
  congr 1
  funext z
  exact (congrFun hdensity _).symm

/-!
# Real-state transition kernel for the conditioned entrance process

The positive-state transition density is extended to a Markov kernel on all real states. The
extension below zero is chosen only to make the kernel total; the conditioned entrance law is
supported on positive states.
-/

/-- A total real-state transition kernel. On positive states it is the explicit conditioned
Doob transition law; on nonpositive states it uses the positive entrance law at time one. -/
def conditionedPositiveTransitionKernelOnReal (ν dt : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ)) (fun x y =>
    if 0 < x then ENNReal.ofReal (conditionedPositiveTransitionDensity ν dt x y)
    else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y))

instance isSFiniteKernel_conditionedPositiveTransitionKernelDensity (ν dt : ℝ) :
    IsSFiniteKernel ((Kernel.const ℝ volume).withDensity
      (fun x y => if 0 < x then
        ENNReal.ofReal (conditionedPositiveTransitionDensity ν dt x y)
      else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y))) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  split_ifs <;> simp

theorem measurable_conditionedPositiveTransitionKernelOnReal_density (ν dt : ℝ) :
    Measurable (Function.uncurry (fun x y =>
      if 0 < x then ENNReal.ofReal (conditionedPositiveTransitionDensity ν dt x y)
      else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y))) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_const measurable_fst
  · exact ENNReal.measurable_ofReal.comp
      (measurable_conditionedPositiveTransitionDensity_pair ν dt)
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_conditionedPositiveEntranceDensity_arg ν 1).comp measurable_snd)

theorem conditionedPositiveTransitionKernelOnReal_apply_of_pos
    {ν dt x : ℝ} (hx : 0 < x) :
    conditionedPositiveTransitionKernelOnReal ν dt x =
      conditionedPositiveTransitionMeasure ν dt x := by
  rw [conditionedPositiveTransitionKernelOnReal, Kernel.withDensity_apply
    (Kernel.const ℝ volume)
    (measurable_conditionedPositiveTransitionKernelOnReal_density ν dt), Kernel.const_apply]
  simp [conditionedPositiveTransitionMeasure, hx]

theorem conditionedPositiveTransitionKernelOnReal_apply_of_nonpos
    {ν dt x : ℝ} (hx : x ≤ 0) :
    conditionedPositiveTransitionKernelOnReal ν dt x =
      conditionedPositiveEntranceMeasure ν 1 := by
  rw [conditionedPositiveTransitionKernelOnReal, Kernel.withDensity_apply
    (Kernel.const ℝ volume)
    (measurable_conditionedPositiveTransitionKernelOnReal_density ν dt), Kernel.const_apply]
  simp [conditionedPositiveEntranceMeasure, not_lt.mpr hx]

/-- The two-time law is the entrance marginal followed by the total real-state transition kernel.
This identifies the explicit FDD factorization with a composition product, the measure identity
needed for conditional-distribution uniqueness. -/
theorem negativeConditionedLaw_twoTime_compProd
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (t₀ dt : NNReal) (ht₀ : 0 < (t₀ : ℝ)) (hdt : 0 < (dt : ℝ)) :
    P.map (fun p => (-(p t₀), -(p (t₀ + dt)))) =
      conditionedPositiveEntranceMeasure ν (t₀ : ℝ) ⊗ₘ
        conditionedPositiveTransitionKernelOnReal ν (dt : ℝ) := by
  have hentrance : Measurable (fun x : ℝ =>
      ENNReal.ofReal (conditionedPositiveEntranceDensity ν (t₀ : ℝ) x)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_conditionedPositiveEntranceDensity_arg ν (t₀ : ℝ))
  have htransition := measurable_conditionedPositiveTransitionKernelOnReal_density
    ν (dt : ℝ)
  have hdensity : (fun z : ℝ × ℝ =>
      ENNReal.ofReal (conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1) *
        (if 0 < z.1 then
          ENNReal.ofReal (conditionedPositiveTransitionDensity ν (dt : ℝ) z.1 z.2)
        else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 z.2))) =
      (fun z => ENNReal.ofReal (max 0
        (conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1 *
          conditionedPositiveTransitionDensity ν (dt : ℝ) z.1 z.2))) := by
    funext z
    by_cases hx : 0 < z.1
    · have he : 0 ≤ conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1 :=
        conditionedPositiveEntranceDensity_nonneg hP.1 ht₀ z.1
      simp [hx,
        max_eq_right (mul_nonneg he (conditionedPositiveTransitionDensity_nonneg hP.1 hdt hx z.2)),
        ← ENNReal.ofReal_mul he]
    · have hx' : z.1 ≤ 0 := le_of_not_gt hx
      have he : conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1 = 0 := by
        simp [conditionedPositiveEntranceDensity, not_lt.mpr hx']
      simp [hx, he]
  rw [negativeConditionedLaw_twoTime_positiveFDD hP t₀ dt ht₀ hdt]
  conv_rhs => rw [conditionedPositiveEntranceMeasure, conditionedPositiveTransitionKernelOnReal, Measure.withDensity_compProd_withDensity
       
        hentrance htransition,
    Measure.compProd_const, ← Measure.volume_eq_prod ℝ ℝ]
  congr 1
  funext z
  exact (congrFun hdensity z).symm

/-!
# Deterministic-time finite-future Markov factorization

The explicit entrance FDD density disintegrates each finite future vector against the state at a
deterministic time. This is the finite-coordinate input to the full-history cylinder argument.
-/

/-- Strict monotonicity is preserved by concatenating two finite schedules when every value in
the first block precedes every value in the second. -/
theorem strictMono_finAppend_of_cross
    {α : Type*} [LinearOrder α] {m n : ℕ}
    (a : Fin m → α) (b : Fin n → α)
    (ha : StrictMono a) (hb : StrictMono b)
    (hcross : ∀ i j, a i < b j) : StrictMono (Fin.append a b) := by
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      apply ha
      assumption
    | right j =>
      simpa using hcross i j
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      grind
    | right j =>
      simp only [Fin.append_right]
      apply hb
      grind

/-- Every finite rational projection of the future kernel, conditioned on the current state,
is the explicit finite Doob transition-chain density. This statement is eventwise, which is the
form needed for measurable future cylinders. -/
theorem conditionedPositiveFutureKernel_finite_projection_eq_density
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) (n : ℕ) (offsets : Fin n → ℚ)
    (hOffsetsPos : ∀ i, 0 < (offsets i : ℝ))
    (hMono : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal)))
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    ∀ᵐ x ∂P.map (fun p => -p t),
      ((conditionedPositiveFutureKernel t P).map
        (fun y i => y (offsets i))) x B =
        ((Kernel.const ℝ volume).withDensity
          (fun x y => conditionedPositiveFutureVectorDensity ν
            (fun _ : Fin 1 => t) (fun i => t + offsets i)
            (fun _ => x) y)) x B := by
  let pastTimes : Fin 1 → ℝ≥0 := fun _ => t
  let offsetTime : Fin n → NNReal := fun i => (offsets i : ℝ).toNNReal
  let futureTimes := (t + offsetTime ·)
  let pastVec : BrownianPath → Fin 1 → ℝ := fun p _ => -p t
  let futureVec : BrownianPath → Fin n → ℝ := fun p i => -p (futureTimes i)
  let X : BrownianPath → ℝ := fun p => -p t
  let Y : BrownianPath → Fin n → ℝ := fun p i =>
    conditionedPositiveFutureRationalEvals t p (offsets i)
  let pastDensity :=
    conditionedPositiveFDDVectorDensity ν (fun i => pastTimes i)
  let futureDensity :=
    conditionedPositiveFutureVectorDensity ν (fun i => pastTimes i)
      (fun i => futureTimes i)
  let pastMeasure :=
    volume.withDensity pastDensity
  let pastKernel :=
    (Kernel.const _ volume).withDensity futureDensity
  let stateKernel :=
    (Kernel.const ℝ volume).withDensity
      (fun x => futureDensity (fun _ => x))
  let project : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
  have hFuturePos : ∀ i, t < futureTimes i := by
    intro i
    have hq := Real.coe_toNNReal _ (hOffsetsPos i).le ▸ hOffsetsPos i
    exact lt_add_of_pos_right _ hq
  have htimePos : ∀ i, 0 < pastTimes i := by
    intro i
    fin_cases i
    exact ht
  have hmonoPast : StrictMono pastTimes := by
    intro i j hij
    fin_cases i
    fin_cases j
    norm_num at hij
  have hsplit := negativeConditionedLaw_finitePastFuture_compProd hP
    pastTimes futureTimes htimePos (fun i =>
      lt_of_le_of_lt t.property (hFuturePos i)) hMono
  have hstateMeas : Measurable X := (ContinuousMap.measurable_eval t).neg
  have hpastVecMeas : Measurable pastVec := by
    apply measurable_pi_iff.mpr
    intro i
    exact hstateMeas
  have hfutureVecMeas : Measurable futureVec := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval (futureTimes i)).neg
  have hYMeas : Measurable Y := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (offsets i)).comp
      (measurable_conditionedPositiveFutureRationalEvals t)
  have hproject : Measurable project := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hPastFDD : P.map pastVec = pastMeasure := by
    have hfd := negativeConditionedLaw_positiveFDD hP 1 (by norm_num)
      _ (by assumption)
      (by grind)
    have hden : (fun x => ENNReal.ofReal (max 0
        (conditionedPositiveFDDDensity ν [t] [x 0]))) = pastDensity := by
      funext x
      simp [pastDensity, pastTimes, conditionedPositiveFDDVectorDensity]
    conv_rhs => unfold pastMeasure
    assumption
  have hpastKernelEq : ∀ z, pastKernel z = stateKernel (z 0) := by
    intro z
    unfold stateKernel pastKernel
    rw [Kernel.withDensity_apply (Kernel.const (Fin 1 → ℝ)
        volume)
        (measurable_conditionedPositiveFutureVectorDensity ν
          (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))) z,
      Kernel.withDensity_apply (Kernel.const ℝ (volume : Measure (Fin n → ℝ)))
        (by
          have hinput : Measurable (fun w : ℝ × (Fin n → ℝ) =>
              ((fun _ : Fin 1 => w.1), w.2)) := by
            apply Measurable.prodMk
            · fun_prop
            · exact measurable_snd
          exact (measurable_conditionedPositiveFutureVectorDensity ν
            (fun i => pastTimes i) _).comp hinput) (z 0)]
    simpa [Kernel.const_apply] using congrArg
      _ (by rfl)
  have : IsSFiniteKernel pastKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro z y
    exact ENNReal.ofReal_ne_top
  have : IsSFiniteKernel stateKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top
  have hpairMap :
      (P.map (fun p => (pastVec p, futureVec p))).map
          (fun z => (z.1 0, z.2)) = P.map (fun p => (X p, futureVec p)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    apply congrArg P.map
    funext p
    apply Prod.ext
    · rfl
    · rfl
  have : IsSFiniteKernel stateKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top
  have hcond : ∀ᵐ x ∂P.map X, condDistrib Y X P x B = stateKernel x B := by
    have hfst : (P.map (fun p => (X p, Y p))).fst = P.map X := Measure.fst_map_prodMk hstateMeas hYMeas
    have hpairCond : P.map (fun p => (X p, Y p)) =
        (P.map (fun p => (X p, Y p))).fst ⊗ₘ stateKernel := by
      rw [hfst]
      conv_lhs => arg 1; equals (fun p => (X p, futureVec p)) =>
        funext p
        apply Prod.ext
        · rfl
        · rfl
      refine Eq.trans hpairMap.symm ?_
      rw [hsplit, show P.map X = pastMeasure.map (· 0) by
        rw [← hPastFDD, Measure.map_map (measurable_pi_apply 0) hpastVecMeas]
        rfl]
      /- Mapping the unique-coordinate past in a composition product to its real value preserves the
product disintegration when the future kernel only depends on that value. -/
      let C : Set (Set (ℝ × (Fin n → ℝ))) :=
        Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {u | MeasurableSet u}
      have hpi : IsPiSystem C := by
        intro a ha b hb hab
        rcases ha with ⟨s, hs, u, hu, rfl⟩
        rcases hb with ⟨s', hs', u', hu', rfl⟩
        change MeasurableSet s at hs
        change MeasurableSet s' at hs'
        change MeasurableSet u at hu
        change MeasurableSet u' at hu'
        refine ⟨s ∩ s', MeasurableSet.inter hs hs', u ∩ u', MeasurableSet.inter hu hu', ?_⟩
        ext z
        simp [and_assoc, and_left_comm]
      have hrect : ∀ (A : Set ℝ), MeasurableSet A → ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
          (pastMeasure ⊗ₘ pastKernel).map (fun z => (z.1 0, z.2)) (A ×ˢ B) =
            ((pastMeasure.map fun x => x 0) ⊗ₘ stateKernel) (A ×ˢ B) := by
        intro A hA B hB
        have hEval : Measurable (fun x : Fin 1 → ℝ => x 0) := measurable_pi_apply 0
        have hPair : Measurable (fun z : (Fin 1 → ℝ) × (Fin n → ℝ) => (z.1 0, z.2)) :=
          hEval.comp measurable_fst |>.prodMk measurable_snd
        rw [Measure.map_apply hPair (MeasurableSet.prod hA hB)]
        conv_lhs => rhs; equals ((fun x : Fin 1 → ℝ => x 0) ⁻¹' A) ×ˢ B =>
          ext z
          simp
        rw [Measure.compProd_apply_prod (hA.preimage hEval) hB, Measure.compProd_apply_prod hA hB,
          MeasureTheory.setLIntegral_map hA (Kernel.measurable_coe stateKernel hB) hEval]
        exact MeasureTheory.setLIntegral_congr_fun (hA.preimage hEval) (fun x _ => by
          rw [hpastKernelEq])
      let : IsFiniteMeasure ((pastMeasure ⊗ₘ pastKernel).map (fun z => (z.1 0, z.2))) := ⟨(by
            rw [← hsplit, hpairMap]
            simp)⟩
      apply MeasureTheory.ext_of_generate_finite C (generateFrom_prod).symm hpi ?_ (by
        simpa using hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)
      grind
    have huniq := eq_condKernel_of_measure_eq_compProd' stateKernel hpairCond hB
    rw [hfst] at huniq
    filter_upwards [huniq] with x hx
    simpa [condDistrib] using hx.symm
  /- A finite rational-time vector of the future, conditioned on the current state, is the
corresponding projection of the rational-sequence conditional kernel. -/
  have hproj : condDistrib Y X P =ᵐ[P.map X]
      (conditionedPositiveFutureKernel t P).map project := by
    have h := condDistrib_comp (μ := P)
      (hX := (measurable_conditionedPositiveStateAt t).aemeasurable)
      (hY := (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable)
      (f := fun x i => x (offsets i)) (by
        apply measurable_pi_iff.mpr
        intro i
        exact measurable_pi_apply _)
    assumption
  have hfutureTimesReal : (fun i => (futureTimes i : ℝ)) =
      (fun i => (t : ℝ) + (offsets i : ℝ)) := by
    funext i
    simp [futureTimes, offsetTime, Real.coe_toNNReal _ (hOffsetsPos i).le]
  filter_upwards [hcond, hproj] with x hxcond hxproj
  rw [hxproj] at hxcond
  rw [show stateKernel =
      (Kernel.const ℝ volume).withDensity
        (fun x y => conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + offsets i)
          (fun _ => x) y) by
    unfold stateKernel
    congr 1
    funext x y
    simp [futureDensity, pastTimes, hfutureTimesReal]] at hxcond
  assumption

/-- Finite measures on a product are equal once their values agree on measurable rectangles. -/
theorem measure_eq_of_prod_rectangles
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β))
    (hfinite : μ Set.univ < ∞)
    (hrect : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      μ (A ×ˢ B) = ν (A ×ˢ B))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  let C : Set (Set (α × β)) :=
    Set.image2 (· ×ˢ ·) {A | MeasurableSet A} {B | MeasurableSet B}
  have hpi : IsPiSystem C := by
    intro s hs t ht hst
    rcases hs with ⟨A, hA, B, hB, rfl⟩
    rcases ht with ⟨A', hA', B', hB', rfl⟩
    change MeasurableSet A at hA
    change MeasurableSet A' at hA'
    change MeasurableSet B at hB
    change MeasurableSet B' at hB'
    refine ⟨A ∩ A', MeasurableSet.inter hA hA', B ∩ B',
      MeasurableSet.inter hB hB', ?_⟩
    ext z
    simp [and_assoc, and_left_comm]
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  apply MeasureTheory.ext_of_generate_finite C (generateFrom_prod).symm hpi ?_ huniv
  grind

/-- After projecting the stopped history and rational future to any finite ordered schedule, the
joint law factors through the endpoint state. This is the product-rectangle finite-cylinder
factorization that will be extended to the full path history. -/
theorem conditionedPositiveFutureHistory_finite_projection_compProd
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) {k n : ℕ}
    (pastTimes : Fin (k + 1) → ℝ≥0)
    (hPastPos : ∀ i, 0 < pastTimes i)
    (hPastBound : ∀ i, pastTimes i ≤ t)
    (hPastMono : StrictMono pastTimes)
    (hLast : pastTimes (Fin.last k) = t)
    (offsets : Fin n → ℚ) (hOffsetsPos : ∀ i, 0 < (offsets i : ℝ))
    (hMonoTotal : StrictMono (Fin.append pastTimes
      (fun i => t + (offsets i : ℝ).toNNReal)))
    (hMonoEndpoint : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal))) :
    ((P.map (conditionedPositiveHistory t)) ⊗ₘ
        conditionedPositiveEndpointFutureKernel t P).map
        (fun z => ((fun i => z.1 ⟨pastTimes i, hPastBound i⟩),
          (fun i => z.2 (offsets i))) ) =
      P.map (fun p => ((fun i => -p (pastTimes i)),
        (fun i => -p (t + (offsets i : ℝ).toNNReal)))) := by
  classical
  let pastVector : BrownianPath → Fin (k + 1) → ℝ :=
    fun p i => -p (pastTimes i)
  let futureTimes : Fin n → ℝ≥0 := fun i => t + (offsets i : ℝ).toNNReal
  let futureVector : BrownianPath → Fin n → ℝ := fun p i => -p (futureTimes i)
  let historyProject : (Set.Iic t → ℝ) → Fin (k + 1) → ℝ :=
    fun h i => h ⟨pastTimes i, hPastBound i⟩
  let futureProject : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
  let pairProject : ((Set.Iic t → ℝ) × (ℚ → ℝ)) →
      ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) :=
    fun z => (historyProject z.1, futureProject z.2)
  let f : (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
    conditionedPositiveFDDVectorDensity ν (fun i => pastTimes i)
  let g : (Fin (k + 1) → ℝ) → (Fin n → ℝ) → ℝ≥0∞ :=
    conditionedPositiveFutureVectorDensity ν (fun i => pastTimes i)
      (fun i => futureTimes i)
  let pastMeasure : Measure (Fin (k + 1) → ℝ) :=
    volume.withDensity f
  let pastKernel : Kernel (Fin (k + 1) → ℝ) (Fin n → ℝ) :=
    (Kernel.const _ volume).withDensity g
  let stateKernel : Kernel ℝ (Fin n → ℝ) :=
    (Kernel.const ℝ volume).withDensity
      (fun x y => conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => t) (fun i => t + offsets i)
        (fun _ => x) y)
  have hpastVectorMeas : Measurable pastVector := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval (pastTimes i)).neg
  have hfutureVectorMeas : Measurable futureVector := by
    apply measurable_pi_iff.mpr
    intro i
    exact (ContinuousMap.measurable_eval (futureTimes i)).neg
  have hhistoryProjectMeas : Measurable historyProject := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hfutureProjectMeas : Measurable futureProject := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  have hpairProjectMeas : Measurable pairProject :=
    hhistoryProjectMeas.comp measurable_fst |>.prodMk
      (hfutureProjectMeas.comp measurable_snd)
  have hfuturePosition : ∀ i, t < (futureTimes i : ℝ) := by
    intro i
    have hq : 0 < ((offsets i : ℝ).toNNReal : ℝ) := by
      simpa using hOffsetsPos i
    exact lt_add_of_pos_right _ hq
  have hfuturePos : ∀ i, 0 < futureTimes i := by
    intro i
    exact lt_of_le_of_lt t.property (hfuturePosition i)
  have hsplit := negativeConditionedLaw_finitePastFuture_compProd hP
    pastTimes futureTimes hPastPos hfuturePos hMonoTotal
  have hPastFDD : P.map pastVector = pastMeasure := by
    exact negativeConditionedLaw_positiveFDD hP _ (by omega)
      pastTimes hPastPos hPastMono
  have hPastKernelLast : ∀ x,
      pastKernel x = stateKernel (x (Fin.last k)) := by
    intro x
    have htimes : (fun i : Fin n => (futureTimes i : ℝ)) =
        (fun i => (t : ℝ) + (offsets i : ℝ)) := by
      funext i
      simp [futureTimes, Real.coe_toNNReal _ (hOffsetsPos i).le]
    have hden : g x = (fun y => conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => (t : ℝ)) (fun i => (t : ℝ) + (offsets i : ℝ))
        (fun _ => x (Fin.last k)) y) := by
      funext y
      simp [g, conditionedPositiveFutureVectorDensity, hLast, htimes]
    have hgMeas := measurable_conditionedPositiveFutureVectorDensity ν
      (fun i => (pastTimes i : ℝ)) (fun i => (futureTimes i : ℝ))
    have hsMeas : Measurable (Function.uncurry
        (fun z y => conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + offsets i)
          (fun _ => z) y)) := by
      have hinput : Measurable (fun w : ℝ × (Fin n → ℝ) =>
          ((fun _ : Fin 1 => w.1), w.2)) := by
        apply Measurable.prodMk
        · fun_prop
        · exact measurable_snd
      exact (measurable_conditionedPositiveFutureVectorDensity ν
        _ _).comp hinput
    rw [Kernel.withDensity_apply _ hgMeas x, Kernel.withDensity_apply _ hsMeas
      (x (Fin.last k))]
    simpa [Kernel.const_apply] using congrArg
      _ hden
  have : IsSFiniteKernel pastKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top
  have hprojCondB (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
      ∀ᵐ x ∂P.map (fun p => -(p t)),
        ((conditionedPositiveFutureKernel t P).map futureProject) x B =
          stateKernel x B := by
    have h := conditionedPositiveFutureKernel_finite_projection_eq_density
      hP t ht n offsets hOffsetsPos hMonoEndpoint B hB
    simpa [futureProject] using h
  have hX : Measurable (fun p : BrownianPath => -p t) :=
    (ContinuousMap.measurable_eval t).neg
  have hpastProjPath : (historyProject ∘ conditionedPositiveHistory t) = pastVector := by
    funext p i
    rfl
  have hfutureProjPath : (futureProject ∘ conditionedPositiveFutureRationalEvals t) =
      futureVector := by
    funext p i
    have hoffset : ⟨max (offsets i) 0, le_max_right _ _⟩ =
        (offsets i : ℝ).toNNReal := by
      apply Subtype.ext
      simp [max_eq_left (le_of_lt (hOffsetsPos i)),
        Real.coe_toNNReal _ (hOffsetsPos i).le]
    simp [futureProject, conditionedPositiveFutureRationalEvals,
      conditionedPositiveFuturePath, futureVector, futureTimes, hoffset]
  have hrectangle : ∀ D, MeasurableSet D → ∀ B, MeasurableSet B →
      (((P.map (conditionedPositiveHistory t)) ⊗ₘ
        conditionedPositiveEndpointFutureKernel t P).map pairProject) (D ×ˢ B) =
      (P.map (fun p => (pastVector p, futureVector p))) (D ×ˢ B) := by
    intro D hD B hB
    rw [Measure.map_apply hpairProjectMeas (MeasurableSet.prod hD hB)]
    conv_lhs => rhs; equals (historyProject ⁻¹' D) ×ˢ (futureProject ⁻¹' B) =>
      ext z
      simp [pairProject]
    rw [Measure.compProd_apply_prod
      (hD.preimage hhistoryProjectMeas) (hB.preimage hfutureProjectMeas)]
    have hfutureKernelMeas : Measurable (fun h : Set.Iic t → ℝ =>
        conditionedPositiveEndpointFutureKernel t P h (futureProject ⁻¹' B)) :=
      (Kernel.measurable_coe _ (hB.preimage hfutureProjectMeas)).comp measurable_id
    rw [MeasureTheory.setLIntegral_map
      (hD.preimage hhistoryProjectMeas) hfutureKernelMeas
      (measurable_conditionedPositiveHistory t)]
    have hcondAE : ∀ᵐ p ∂P,
        conditionedPositiveEndpointFutureKernel t P
          (conditionedPositiveHistory t p) (futureProject ⁻¹' B) =
          stateKernel (-(p t)) B := by
      have hA := hprojCondB B hB
      have hmapAE : ∀ᵐ p ∂P,
          ((conditionedPositiveFutureKernel t P).map futureProject) (-(p t)) B =
            stateKernel (-(p t)) B :=
        Filter.Eventually.filter_mono (P.tendsto_ae_map hX.aemeasurable) hA
      filter_upwards [hmapAE] with p hp
      simp [conditionedPositiveEndpointFutureKernel,
        Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
        conditionedPositiveStateAt]
      rw [← Kernel.map_apply' _ hfutureProjectMeas _ hB]
      exact hp
    have hleft : (historyProject ∘ conditionedPositiveHistory t) = pastVector :=
      hpastProjPath
    have hright : (futureProject ∘ conditionedPositiveFutureRationalEvals t) = futureVector :=
      hfutureProjPath
    have hpathEval : (fun p => (historyProject (conditionedPositiveHistory t p),
        futureProject (conditionedPositiveFutureRationalEvals t p))) =
        fun p => (pastVector p, futureVector p) := by
      funext p
      exact Prod.ext (congrFun hleft p) (congrFun hright p)
    have hstateEnd : ∀ᵐ p ∂P,
        conditionedPositiveEndpointFutureKernel t P
          (conditionedPositiveHistory t p) (futureProject ⁻¹' B) =
          stateKernel (pastVector p (Fin.last k)) B := by
      filter_upwards [hcondAE] with p hp
      have hendpoint : pastVector p (Fin.last k) = -p t := by
        simp [pastVector, hLast]
      simpa [hendpoint] using hp
    trans ∫⁻ p in pastVector ⁻¹' D,
      stateKernel (pastVector p (Fin.last k)) B ∂P
    · conv_lhs => arg 1; arg 2; equals pastVector ⁻¹' D =>
        ext p
        change _ ∈ D ↔ pastVector p ∈ D
        have heval : historyProject (conditionedPositiveHistory t p) = pastVector p := by
          change (historyProject ∘ conditionedPositiveHistory t) p = pastVector p
          exact congrFun hpastProjPath p
        exact Iff.of_eq (congrArg _ heval)
      exact MeasureTheory.setLIntegral_congr_fun_ae
        (hD.preimage hpastVectorMeas) (hstateEnd.mono fun _ hp _ => hp)
    trans ∫⁻ p in pastVector ⁻¹' D, pastKernel (pastVector p) B ∂P
    · apply MeasureTheory.setLIntegral_congr_fun (hD.preimage hpastVectorMeas)
      intro p hp
      exact (congrArg (· B)
        (hPastKernelLast _)).symm
    conv_rhs => lhs; equals pastMeasure ⊗ₘ pastKernel => assumption
    rw [Measure.compProd_apply_prod hD hB, ← hPastFDD, MeasureTheory.setLIntegral_map hD
      (Kernel.measurable_coe pastKernel hB) hpastVectorMeas]
  have hfin : (((P.map (conditionedPositiveHistory t)) ⊗ₘ
      conditionedPositiveEndpointFutureKernel t P).map pairProject) Set.univ < ∞ := by
    simp
  exact measure_eq_of_prod_rectangles _ _ hfin hrectangle (by
    simpa using hrectangle Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)

end DOZZ.Proofs
