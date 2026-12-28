module

public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedKernelProbability
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.Pi
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DOZZ.Proofs

/-- Coordinatewise reflection on a finite-dimensional real vector. -/
def conditionedCoordinateNegEquiv (ι : Type*) [Fintype ι] : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.neg ℝ

variable (ι : Type*) {ν : ℝ} {P : Measure BrownianPath} {k : ℕ}
  (hP : IsNegativeConditionedBrownianLaw ν P) (hν : 0 ≤ ν) (t : ℝ) {n : ℕ} [Fintype ι]
  (times : List ℝ) (f : Fin (k + 1) → ℝ) (dt : ℝ) (values : List ℝ)
  (hlen : times.length = values.length)

@[simp]
theorem conditionedCoordinateNegEquiv_apply (x : ι → ℝ) (i : ι) :
    conditionedCoordinateNegEquiv ι x i = -x i := rfl

/-- Coordinatewise reflection preserves finite-dimensional Lebesgue measure. -/
theorem map_conditionedCoordinateNegEquiv_volume :
    volume.map (conditionedCoordinateNegEquiv ι) = volume := by
  let : SigmaFinite ((volume : Measure ℝ).map Neg.neg) := by
    rw [Measure.map_neg_eq_self]
    infer_instance
  have hpi :
      (Measure.pi fun _ : ι => (volume : Measure ℝ)).map
          (fun x i => -x i) = Measure.pi  fun _ : ι => (volume : Measure ℝ)  := by
    rw [Measure.pi_map_pi (f := fun _ => Neg.neg) fun _ => measurable_neg.aemeasurable]
    simp
  assumption

/-- Transport a density through a measure-preserving measurable equivalence. -/
theorem map_withDensity_of_measurePreserving_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) {μ : Measure α} {ν : Measure β} (hμ : MeasurePreserving e μ ν) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply f (hs.preimage e.measurable),
    withDensity_apply _ hs]
  calc
    _ =
        ∫⁻ x in e ⁻¹' s, f (e.symm (e x)) ∂μ := by
          simp
    _ = _ := by
          conv_rhs => rw [← hμ.map_eq]
          exact (setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable).symm

/-- Reindex a finite vector into its past and future coordinate blocks. -/
def conditionedFiniteVectorSplitEquiv (m n : ℕ) :
    (Fin (m + n) → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

@[simp]
theorem conditionedFiniteVectorSplitEquiv_append (m : ℕ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    conditionedFiniteVectorSplitEquiv m n (Fin.append x y) = (x, y) := by
  change Equiv.sumPiEquivProdPi _
      ((Equiv.piCongrLeft ..).symm
        (Fin.append x y)) = _
  ext i <;> simp [Equiv.sumPiEquivProdPi_apply,
    Equiv.piCongrLeft_symm_apply, Fin.append_left, Fin.append_right]

theorem measurable_negativeConditionedTransitionDensity_pair :
    Measurable  fun z : ℝ × ℝ => negativeConditionedTransitionDensity ν dt z.1 z.2  := by
  classical
  by_cases hν : 0 ≤ ν
  · by_cases hdt : 0 < dt
    · simpa [negativeConditionedTransitionDensity, conditionedPositiveTransitionDensity,
        hν, hdt] using
        @Measurable.ite (ℝ × ℝ) ℝ _ _ _ _
          (fun z  => 0 < -z.1 ∧ 0 < -z.2) (fun z => Classical.propDecidable _) (by measurability) (by
          by_cases hν0 : ν = 0
          · fun_prop
          · fun_prop) measurable_const
    simp [negativeConditionedTransitionDensity, conditionedPositiveTransitionDensity, hdt]
  simp [negativeConditionedTransitionDensity, conditionedPositiveTransitionDensity, hν]

theorem measurable_conditionedPositiveEntranceDensity_arg : Measurable  fun y  => conditionedPositiveEntranceDensity ν t y  := by
  classical
  by_cases hν : 0 ≤ ν
  · by_cases ht : 0 < t
    · simpa [conditionedPositiveEntranceDensity, hν, ht] using
        @Measurable.ite ℝ ℝ _ _ _ _ (fun y  => 0 < y) (fun y => Classical.propDecidable _) (by measurability) (by measurability) measurable_const
    simp [conditionedPositiveEntranceDensity, ht]
  simp [conditionedPositiveEntranceDensity, hν]

/-- Joint measurability of the explicit positive Doob transition density in start and endpoint. -/
theorem measurable_conditionedPositiveTransitionDensity_pair :
    Measurable  fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν dt z.1 z.2  := by
  have hneg := measurable_negativeConditionedTransitionDensity_pair (ν := ν) dt
  rw [show (fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν dt z.1 z.2) =
       fun z => negativeConditionedTransitionDensity ν dt (-z.1) (-z.2)  by
      funext z
      simp [negativeConditionedTransitionDensity]]
  fun_prop

include hν

/-- The entrance density is nonnegative everywhere for nonnegative drift and positive time. -/
theorem conditionedPositiveEntranceDensity_nonneg (ht : 0 < t) (y : ℝ) :
    0 ≤ conditionedPositiveEntranceDensity ν t y := by
  by_cases hy : 0 < y
  · by_cases hν0 : ν = 0
    · simp [conditionedPositiveEntranceDensity, ht, hy, hν0]
      positivity
    · simp only [conditionedPositiveEntranceDensity, hν, ht, hy, and_self, ite_true, hν0]
      positivity
  simp [conditionedPositiveEntranceDensity, not_lt.mpr (le_of_not_gt hy)]

include hlen

/-- A finite transition chain has nonnegative density when its observation times are strictly
increasing after the starting time. -/
theorem conditionedPositiveTimeChainDensity_nonneg {t₀ x₀ : ℝ} :
    0 ≤ conditionedPositiveTimeChainDensity ν t₀ x₀ times values := by
  induction times generalizing t₀ x₀ values with
  | nil =>
      grind [conditionedPositiveTimeChainDensity]
  | cons t ts ih =>
      cases values with
      | nil => grind
      | cons x xs =>
          grind [conditionedPositiveTimeChainDensity, conditionedPositiveTransitionDensity, mul_nonneg, conditionedPositiveTransitionDensity_nonneg]

/-- The positive entrance finite-dimensional density is pointwise nonnegative at positive,
strictly increasing observation times. -/
theorem conditionedPositiveFDDDensity_nonneg :
    0 ≤ conditionedPositiveFDDDensity ν times values := by
  cases times with
  | nil =>
      grind [conditionedPositiveFDDDensity]
  | cons t ts =>
      cases values with
      | nil => grind
      | cons x xs =>
          exact mul_nonneg (by
              grind [conditionedPositiveEntranceDensity, conditionedPositiveEntranceDensity_nonneg]) (conditionedPositiveTimeChainDensity_nonneg hν ts xs (by grind))

omit hν hlen

/-- The entrance FDD density splits at the final coordinate of any nonempty finite past block.
This form is convenient when the FDD is reindexed as a past vector and a future vector. -/
theorem conditionedPositiveFDDDensity_append_split (t₀ x₀ : ℝ) (pastTimes pastValues futureTimes futureValues : List ℝ) (hpast : pastTimes.length = pastValues.length) :
    conditionedPositiveFDDDensity ν (t₀ :: (pastTimes ++ futureTimes))
        (x₀ :: (pastValues ++ futureValues)) =
      conditionedPositiveFDDDensity ν (t₀ :: pastTimes) (x₀ :: pastValues) *
        conditionedPositiveTimeChainDensity ν
          (conditionedPositiveLastTime t₀ pastTimes)
          (conditionedPositiveLastState x₀ pastValues) futureTimes futureValues := by
  rw [show conditionedPositiveFDDDensity ν (t₀ :: (pastTimes ++ futureTimes)) (x₀ :: (pastValues ++ futureValues)) =  conditionedPositiveEntranceDensity ν t₀ x₀ * conditionedPositiveTimeChainDensity ν t₀ x₀ pastTimes pastValues  * conditionedPositiveTimeChainDensity ν (conditionedPositiveLastTime t₀ pastTimes) (conditionedPositiveLastState x₀ pastValues) futureTimes futureValues by
      rw [conditionedPositiveFDDDensity_cons,
        show conditionedPositiveTimeChainDensity .. = conditionedPositiveTimeChainDensity ν t₀ x₀ pastTimes pastValues * conditionedPositiveTimeChainDensity ν (conditionedPositiveLastTime t₀ pastTimes) (conditionedPositiveLastState x₀ pastValues) futureTimes futureValues by
          induction pastTimes generalizing t₀ x₀ pastValues with
          | nil =>
              grind [conditionedPositiveTimeChainDensity, conditionedPositiveLastTime, conditionedPositiveLastState]
          | cons t ts ih =>
              cases pastValues with
              | nil => grind
              | cons x xs =>
                  grind [conditionedPositiveTimeChainDensity, conditionedPositiveLastTime, conditionedPositiveLastState]]
      ring,
    conditionedPositiveFDDDensity_cons]

theorem conditionedPositiveLastTime_ofFn_tail :
    conditionedPositiveLastTime (f 0) (List.ofFn fun i  => f i.succ) =
      f (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.ofFn_succ, conditionedPositiveLastTime]
      exact ih fun i  => f i.succ

theorem conditionedPositiveLastState_ofFn_tail :
    conditionedPositiveLastState (f 0) (List.ofFn fun i  => f i.succ) =
      f (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.ofFn_succ, conditionedPositiveLastState]
      exact ih fun i  => f i.succ

theorem measurable_negativeConditionedFDDDensity_ofFn : ∀ n (times : Fin n → ℝ),
      Measurable  fun x : Fin n → ℝ =>
        negativeConditionedFDDDensity ν (List.ofFn times) (List.ofFn x)  := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      intro times
      have hinput : Measurable  fun x : Fin (n + 1) → ℝ =>
          (x 0, fun i : Fin n => x i.succ)  := by
        fun_prop
      have hentrance : Measurable  fun x : Fin (n + 1) → ℝ =>
          conditionedPositiveEntranceDensity ν (times 0) (- x 0 )  := (measurable_conditionedPositiveEntranceDensity_arg (ν := ν) _).comp
                                                                  (by fun_prop)
      have hchain : Measurable  _  := ((show ∀ (n : ℕ) (t₀ : ℝ) (times : Fin n → ℝ), Measurable  fun z : ℝ × (Fin n → ℝ) => negativeConditionedTransitionChainDensity ν t₀ z.1 (List.ofFn times) (List.ofFn z.2)  by
          intro n
          induction n with
          | zero =>
              simp [negativeConditionedTransitionChainDensity]
          | succ n ih =>
              intro t₀ times
              have hinput : Measurable  fun z : ℝ × (Fin (n + 1) → ℝ) =>
                  (z.2 0, fun i : Fin n => z.2 i.succ)  := by
                fun_prop
              simp only [List.ofFn_succ, negativeConditionedTransitionChainDensity]
              exact ((measurable_negativeConditionedTransitionDensity_pair (ν := ν) _).comp
                   (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul ((ih ..).comp hinput)) n
                                                  (times 0) fun i : Fin n => times i.succ).comp hinput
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

theorem measurable_conditionedPositiveFDDVectorDensity (times : Fin n → ℝ) :
    Measurable (conditionedPositiveFDDVectorDensity ν times) := by
  have hneg : Measurable (fun x : _ → ℝ =>
      negativeConditionedFDDDensity ν _
        (List.ofFn fun i => -x i)) := (measurable_negativeConditionedFDDDensity_ofFn (ν := ν) n times).comp
                                  (by fun_prop)
  have hEq : (fun x : Fin n → ℝ =>
      conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x)) =
      fun x => negativeConditionedFDDDensity ν (List.ofFn times)
        (List.ofFn fun i => -x i) := by
    funext x
    have hvals : List.ofFn (fun i : Fin n => -x i) =
        (List.ofFn fun i : Fin n => x i).map Neg.neg := by
      simp [Function.comp_def]
    grind [negativeConditionedFDDDensity_reflect]
  change Measurable fun x : _ => ENNReal.ofReal _
  have hfun : (fun x : Fin n → ℝ => ENNReal.ofReal (max 0
      (conditionedPositiveFDDDensity ν (List.ofFn times) (List.ofFn x)))) =
    (fun x => ENNReal.ofReal (max 0
        (negativeConditionedFDDDensity ν (List.ofFn times)
        (List.ofFn fun i => -x i)))) := by
    funext x
    exact congrArg (fun z : ℝ => ENNReal.ofReal (max 0 z)) (congrFun hEq x)
  rw [hfun]
  fun_prop

theorem measurable_conditionedPositiveFutureVectorDensity (times : Fin (k + 1) → ℝ) (futureTimes : Fin n → ℝ) :
    Measurable (Function.uncurry (conditionedPositiveFutureVectorDensity ν times futureTimes)) := by
  let last  := Fin.last k
  have hinput : Measurable  fun z : (Fin (k + 1) → ℝ) × (Fin n → ℝ) =>
      (z.1 last, z.2)  := by
    fun_prop
  have hval  := ((show ∀ (n : ℕ) (t₀ : ℝ) (times : Fin n → ℝ), Measurable  fun z : ℝ × (Fin n → ℝ) => conditionedPositiveTimeChainDensity ν t₀ z.1 (List.ofFn times) (List.ofFn z.2)  by
      intro n
      induction n with
      | zero =>
          simp [conditionedPositiveTimeChainDensity]
      | succ n ih =>
          intro t₀ times
          have hinput : Measurable  fun z : ℝ × (Fin (n + 1) → ℝ) =>
              (z.2 0, fun i : Fin n => z.2 i.succ)  := by
            fun_prop
          simp only [List.ofFn_succ, conditionedPositiveTimeChainDensity]
          exact ((measurable_conditionedPositiveTransitionDensity_pair (ν := ν) _).comp
               (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul ((ih ..).comp hinput)) n
    (times last) futureTimes).comp ((measurable_fst.comp hinput).prodMk
                                                (measurable_snd.comp hinput))
  rw [show Function.uncurry (conditionedPositiveFutureVectorDensity ν times futureTimes) =
      fun z => ENNReal.ofReal (max 0
        (conditionedPositiveTimeChainDensity ν (times last) (z.1 last)
          ..)) by rfl]
  fun_prop

include hP

/-- The positive-coordinate FDD of any law satisfying the negative FDD characterization
`DOZZ.IsNegativeConditionedBrownianLaw`. The density is kept in `max 0` form, exactly as in
that characterization. -/
theorem negativeConditionedLaw_positiveFDD (hn : 0 < n) (times : Fin n → NNReal) (htimes : ∀ i, 0 < (times i : ℝ)) (hmono : StrictMono times) :
    P.map (fun p i => - p (times i) ) =
      (volume : Measure (Fin n → ℝ)).withDensity
         fun x => ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
          (List.ofFn fun i =>  times i ) (List.ofFn fun i => x i)))  := by
  let neg := conditionedCoordinateNegEquiv (Fin n)
  have hvol : MeasurePreserving neg (volume : _) volume := ⟨neg.measurable, map_conditionedCoordinateNegEquiv_volume _⟩
  have hdensity : Measurable  fun x : _ =>
      ENNReal.ofReal (max 0 (negativeConditionedFDDDensity ν
        (List.ofFn fun i => (times i : ℝ)) _))  := ENNReal.measurable_ofReal.comp (Measurable.max measurable_const
                                                                      (measurable_negativeConditionedFDDDensity_ofFn (ν := ν) ..))
  rw [show  P.map _  =
        (P.map _).map neg by
      rw [Measure.map_map neg.measurable (by
          apply measurable_pi_iff.mpr
          intro i
          exact ContinuousMap.measurable_eval (times i))]
      rfl, hP.2.2.2 n hn times htimes hmono, map_withDensity_of_measurePreserving_equiv neg hvol hdensity]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [show List.ofFn (neg.symm x) =
      (List.ofFn x).map Neg.neg by aesop, negativeConditionedFDDDensity_reflect]

/-- At every strictly increasing finite observation grid, splitting immediately after the final
past coordinate turns the path FDD into the past density followed by the explicit future
transition-chain kernel. This is the finite past/future cylinder measure factorization. -/
theorem negativeConditionedLaw_finitePastFuture_compProd {pastTimes : Fin (k + 1) → NNReal} {futureTimes : Fin n → NNReal} (hPastPos : ∀ i, 0 < (pastTimes i : ℝ)) (hFuturePos : ∀ i, 0 < (futureTimes i : ℝ)) (hmono : StrictMono (Fin.append pastTimes futureTimes)) :
    P.map (fun p =>
      (fun i => -(p (pastTimes i)), fun j => -(p (futureTimes j))) :
        BrownianPath → (Fin (k + 1) → ℝ) × (Fin n → ℝ)) =
      (volume.withDensity
        (conditionedPositiveFDDVectorDensity ν
          (fun i => (pastTimes i)))) ⊗ₘ
        (Kernel.const (Fin (k + 1) → ℝ) volume).withDensity
          (conditionedPositiveFutureVectorDensity ν
            (fun i => (pastTimes i)) (fun i => (futureTimes i))) := by
  let totalTimes  := Fin.append pastTimes futureTimes
  let e := conditionedFiniteVectorSplitEquiv (k + 1) n
  let evalTotal : BrownianPath → Fin ((k + 1) + n) → ℝ :=
    fun p i => -(p (totalTimes i))
  let evalPast : BrownianPath → Fin (k + 1) → ℝ :=
    fun p i => -(p (pastTimes i))
  let evalFuture : BrownianPath → Fin n → ℝ :=
    fun p i => -(p (futureTimes i))
  let f  :=
    conditionedPositiveFDDVectorDensity ν fun i => (pastTimes i)
  let g  :=
    conditionedPositiveFutureVectorDensity ν
      (fun i => (pastTimes i)) fun i => (futureTimes i)
  have hfd := negativeConditionedLaw_positiveFDD hP (by omega) totalTimes (by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa [totalTimes] using hPastPos j
      · intro j
        simpa [totalTimes] using hFuturePos j) hmono
  have heappend (x : Fin _ → ℝ) (y : Fin n → ℝ) :
      e _ = _ :=
    conditionedFiniteVectorSplitEquiv_append _ x y
  have heval : evalTotal = fun p => Fin.append (evalPast p) (evalFuture p) := by
    funext p
    funext i
    refine Fin.addCases ?_ ?_ i
    · simp [evalTotal, evalPast, totalTimes]
    simp [evalTotal, evalFuture, totalTimes]
  have hfactor : (fun z : Fin ((k + 1) + n) → ℝ =>
      conditionedPositiveFDDVectorDensity ν
        (fun i => (totalTimes i : ℝ)) z) =
      fun z => f (e z).1 * g (e z).1 (e z).2 := by
    funext z
    let x := (e z).1
    let y := (e z).2
    rw [show z = Fin.append x y by
        grind [e.injective]]
    have hTimesVec :
        (fun i : Fin _ => (totalTimes i : ℝ)) =
          Fin.append (fun i : Fin (k + 1) => (pastTimes i : ℝ))
            (fun i : Fin n => (futureTimes i : ℝ)) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [totalTimes]
      simp [totalTimes]
    have hsplit := conditionedPositiveFDDDensity_append_split (ν := ν) (pastTimes 0 : ℝ) (x 0) (List.ofFn fun i : Fin k => (pastTimes i.succ : ℝ)) (List.ofFn fun i : Fin k => x i.succ) (List.ofFn fun i : Fin n => (futureTimes i : ℝ)) (List.ofFn y) (by simp)
    have hlastTime := conditionedPositiveLastTime_ofFn_tail
      fun i : Fin (k + 1) => (pastTimes i : ℝ)
    have hlastState := conditionedPositiveLastState_ofFn_tail x
    have hpastNonneg := conditionedPositiveFDDDensity_nonneg hP.1
      (List.ofFn fun i : Fin (k + 1) => (pastTimes i : ℝ)) (List.ofFn x) (by simp)
    change ENNReal.ofReal _ =
      conditionedPositiveFDDVectorDensity .. *
        conditionedPositiveFutureVectorDensity ..
    rw [heappend]
    change ENNReal.ofReal _ =
      ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
        _ (List.ofFn x))) *
        ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν
          (pastTimes _ : ℝ) (x _)
          _ (List.ofFn y)))
    simp_all
  calc
    _ = (P.map evalTotal).map e := by
      rw [show (fun p => (evalPast p, evalFuture p)) = e ∘ evalTotal by
          funext p
          simp_all, Measure.map_map e.measurable (by fun_prop)]
    _ = (volume.withDensity
          (conditionedPositiveFDDVectorDensity ν
            fun i => (totalTimes i))).map e := by rw [hfd]; rfl
    _ = _ := by
      rw [congrArg (fun μ  => μ.map e) (congrArg
                              (volume.withDensity) hfactor)]
      have hf : Measurable f := (measurable_conditionedPositiveFDDVectorDensity (ν := ν) _)
      have hg : Measurable (Function.uncurry g) := (measurable_conditionedPositiveFutureVectorDensity (ν := ν) ..)
      let e := conditionedFiniteVectorSplitEquiv (k + 1) n
      have hdensity : Measurable  fun z  =>
          f (e z).1 * g (e z).1 (e z).2  := by
        fun_prop
      rw [map_withDensity_of_measurePreserving_equiv e (((volume_measurePreserving_piCongrLeft ..).symm).trans
(volume_measurePreserving_sumPiEquivProdPi
_)) hdensity]
      rw [show volume.withDensity f  ⊗ₘ
            (Kernel.const _ volume).withDensity g =
          volume.withDensity
             fun z => f z.1 * g z.1 z.2 by
          let : IsSFiniteKernel
              ((Kernel.const (Fin (k + 1) → ℝ) volume).withDensity g) :=
            Kernel.IsSFiniteKernel.withDensity _ (by
           intro x y
           exact ENNReal.ofReal_ne_top)
          simp [Measure.withDensity_compProd_withDensity hf hg, ← Measure.volume_eq_prod]]
      congr 1
      funext z
      simp

/-- The two-time positive-coordinate law factors into the entrance density and one Doob
transition density. This is the first finite-dimensional deterministic-time Markov split used
to identify the future kernel. -/
theorem negativeConditionedLaw_twoTime_positiveFDD {t₀ : NNReal} (dt : NNReal) (ht₀ : 0 < (t₀ : ℝ)) (hdt : 0 < (dt : ℝ)) :
    P.map (fun p => (- p t₀ , - p (t₀ + dt) )) =
      volume.withDensity  fun z =>
        ENNReal.ofReal (max 0 (conditionedPositiveEntranceDensity ν t₀ z.1 *
          conditionedPositiveTransitionDensity ν dt z.1 z.2))  := by
  let times : Fin 2 → NNReal := ![t₀, t₀ + dt]
  have hfd := negativeConditionedLaw_positiveFDD hP (by norm_num) times (by
      simp_all [times]) (by
      simp_all [times])
  let d (x : Fin 2 → ℝ) := ENNReal.ofReal (max 0
(conditionedPositiveFDDDensity ν (List.ofFn fun i => (times i : ℝ))
(List.ofFn fun i => x i)))
  let g (z : ℝ × ℝ) := ENNReal.ofReal (max 0
(conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1 *
conditionedPositiveTransitionDensity ν (dt : ℝ) z.1 z.2))
  have hdensity : (fun x : Fin 2 → ℝ => g (MeasurableEquiv.finTwoArrow x)) = d := by
    funext x
    change g _ = ENNReal.ofReal _
    rw [(rfl : MeasurableEquiv.finTwoArrow x = (x 0, x 1)), show List.ofFn _ =
        [(t₀ : ℝ), (t₀ : ℝ) + (dt : ℝ)] by rfl, show List.ofFn _ = [x 0, x 1] by simp]
    change ENNReal.ofReal (max 0 (conditionedPositiveEntranceDensity ν _ (x 0) *
      conditionedPositiveTransitionDensity ν _ (x 0) (x 1))) = _
    simp [conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity]
  calc
    P.map (fun p => (- p t₀ , - p (t₀ + dt) )) =
        (P.map fun p i => - p (times i) ).map MeasurableEquiv.finTwoArrow := by
          rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable (by
              apply measurable_pi_iff.mpr
              intro i
              exact (ContinuousMap.measurable_eval _).neg)]
          rfl
    _ = volume.withDensity (d ∘ MeasurableEquiv.finTwoArrow.symm) := Eq.trans (by grind) (map_withDensity_of_measurePreserving_equiv MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ) (hdensity ▸ (show Measurable g by
      have hentrance : Measurable  fun z : ℝ × ℝ =>
          conditionedPositiveEntranceDensity ν (t₀ : ℝ) z.1  :=
        (measurable_conditionedPositiveEntranceDensity_arg (ν := ν) _).comp measurable_fst
      have htransition  :=
        measurable_conditionedPositiveTransitionDensity_pair (ν := ν) dt
      fun_prop).comp MeasurableEquiv.finTwoArrow.measurable))
    _ = _ := by
          congr 1
          funext z
          exact (congrFun hdensity _).symm

end DOZZ.Proofs
