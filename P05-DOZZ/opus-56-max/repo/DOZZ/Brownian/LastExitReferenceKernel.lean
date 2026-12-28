module

public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.WithDensity
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedKernelProbability
public import DOZZ.Brownian.Williams.ConditionedBandFinite
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.GFFStructure.DiskGreenKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Rational evaluations of the positive path obtained by reflecting a drifted Brownian path
below its starting state. Nonpositive coordinates are assigned the initial state. -/
def brownianUpperConditionedPositiveRationalEvals (x : ℝ) (q : BrownianPath) : ℚ → ℝ :=
  fun r => brownianUpperConditionedPositivePath x q
    ⟨max (r : ℝ) 0, le_max_right _ _⟩

theorem measurable_brownianUpperConditionedPositiveRationalEvals :
    Measurable  fun z : ℝ × BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals z.1 z.2  := by
  apply measurable_pi_iff.mpr
  intro r
  change Measurable fun z : ℝ × BrownianPath =>
   z.1 - z.2 ⟨_, by positivity⟩
  fun_prop

variable (B : Measure BrownianPath) {P : Measure BrownianPath} (ν : ℝ) [SFinite B] {t : ℝ≥0}
  (x : ℝ) {n : ℕ} {offsets : Fin n → ℚ}

/-- The joint raw-path density defining the upper-conditioned Brownian reference law. -/
def brownianUpperConditionedRawDensity (ν : ℝ) (x : ℝ)
    (q : BrownianPath) : ℝ≥0∞ :=
  if _hx : 0 < x then
    (ENNReal.ofReal (conditionedH ν x))⁻¹ *
      ({q : BrownianPath | ∀ s : ℝ≥0,
        driftedBrownianPath (-ν) q s < x}.indicator (fun _ => 1) q)
  else 0

theorem conditionedH_pos_ref (hν : 0 < ν) (hx : 0 < x) :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith

theorem measurable_brownianUpperConditionedRawDensity :
    Measurable (Function.uncurry (brownianUpperConditionedRawDensity ν)) := by
  let D (z : ℝ × BrownianPath) := (z.1, driftedBrownianPath (-ν) z.2)
  have hsurv : MeasurableSet {z : ℝ × BrownianPath |
      ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1} := by
    let H : Set (ℝ × BrownianPath) := {z | ∃ s : ℝ≥0, z.1 ≤ z.2 s}
    have hh : MeasurableSet (D ⁻¹' H) := measurableSet_brownianPath_joint_hit.preimage (measurable_fst.prodMk
                                                                                    (continuous_driftedBrownianPath.measurable.comp
                                                                                      ((measurable_const (a := -ν)).prodMk measurable_snd)))
    have heq : {z : ℝ × BrownianPath |
        ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1} =
        (D ⁻¹' H)ᶜ := by
      ext z
      grind
    measurability
  have hweight : Measurable  fun z : ℝ × BrownianPath =>
      if 0 < z.1 then (ENNReal.ofReal (conditionedH ν z.1))⁻¹ else 0  := Measurable.ite (by measurability) (by fun_prop)
                                                                     measurable_const
  rw [show Function.uncurry _ =
      fun z => (fun z =>
if 0 < z.1 then (ENNReal.ofReal (conditionedH ν z.1))⁻¹ else 0) z * ({z | ∀ s : ℝ≥0, driftedBrownianPath _ z.2 s < z.1}).indicator (fun _ => 1) z by aesop]
  fun_prop

/-- The raw Brownian path law conditioned below its positive upper state, before applying the
drift map. -/
def brownianUpperConditionedRawKernel (B : Measure BrownianPath) [SFinite B]
    (ν : ℝ) (hν : 0 < ν) :
    Kernel ℝ BrownianPath := by
  have _ := hν
  exact (Kernel.const ℝ B).withDensity (brownianUpperConditionedRawDensity ν)

instance isSFiniteKernel_brownianUpperConditionedRawKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    IsSFiniteKernel (brownianUpperConditionedRawKernel B ν hν) := by
  unfold brownianUpperConditionedRawKernel
  apply Kernel.IsSFiniteKernel.withDensity
  intro x q
  unfold brownianUpperConditionedRawDensity
  split_ifs with hx
  · have hH := conditionedH_pos_ref _ _ hν hx
    have hzero : ENNReal.ofReal (conditionedH ν x) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hH)
    have hweight : (ENNReal.ofReal (conditionedH ν x))⁻¹ < ⊤ :=
      ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hH)
    have hindicator : ({q : BrownianPath | ∀ s : ℝ≥0,
        driftedBrownianPath (-ν) q s < x}.indicator (fun _ => (1 : ℝ≥0∞)) q) ≤ 1 := by
      by_cases hq : q ∈ {q : BrownianPath | ∀ s : ℝ≥0,
          driftedBrownianPath (-ν) q s < x}
      · simp [Set.indicator_of_mem hq]
      · simp [Set.indicator_of_notMem hq]
    have hbound :
        (ENNReal.ofReal (conditionedH ν x))⁻¹ *
            ({q : BrownianPath | ∀ s : ℝ≥0,
              driftedBrownianPath (-ν) q s < x}.indicator
                (fun _ => (1 : ℝ≥0∞)) q) < ⊤ := by
      calc
        (ENNReal.ofReal (conditionedH ν x))⁻¹ *
          ({q : BrownianPath | ∀ s : ℝ≥0,
            driftedBrownianPath (-ν) q s < x}.indicator
              (fun _ => (1 : ℝ≥0∞)) q) ≤
          (ENNReal.ofReal (conditionedH ν x))⁻¹ * 1 := by
            gcongr
        _ = (ENNReal.ofReal (conditionedH ν x))⁻¹ := by simp
        _ < ⊤ := hweight
    exact ne_of_lt hbound
  · simp

/-- Keep the starting state alongside its raw Brownian sample. -/
def brownianUpperConditionedRawPairKernel (B : Measure BrownianPath)
    [SFinite B] (ν : ℝ) (hν : 0 < ν) : Kernel ℝ (ℝ × BrownianPath) :=
    (Kernel.parallelComp (Kernel.id : Kernel ℝ ℝ)
      (brownianUpperConditionedRawKernel B ν hν)) ∘ₖ
    Kernel.deterministic (fun x : ℝ => (x, x)) (by fun_prop)

instance isSFiniteKernel_brownianUpperConditionedRawPairKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    IsSFiniteKernel (brownianUpperConditionedRawPairKernel B ν hν) := by
  unfold brownianUpperConditionedRawPairKernel
  infer_instance

variable (hP : IsNegativeConditionedBrownianLaw ν P) (hB : IsBrownianReal (fun t p => p t) B)
  (hν : 0 < ν) (ht : 0 < (t : ℝ)) (hx : 0 < x) (hoff : ∀ i, 0 < (offsets i : ℝ))
  (hmono : StrictMono offsets)

theorem brownianUpperConditionedRawPairKernel_apply :
    brownianUpperConditionedRawPairKernel B ν hν x =
      (Measure.dirac x).prod (brownianUpperConditionedRawKernel B ν hν x) := by
  rw [brownianUpperConditionedRawPairKernel,
    Kernel.comp_deterministic_eq_comap _ (by fun_prop)]
  simp [Kernel.parallelComp_apply, Kernel.id_apply]

/-- Conditional future kernel obtained by the actual Brownian upper-conditioning construction. -/
theorem measurable_brownianUpperConditionedReferenceFutureMap :
    Measurable  fun z : ℝ × BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals z.1
        (driftedBrownianPath (-ν) z.2)  := measurable_brownianUpperConditionedPositiveRationalEvals.comp
                                       (measurable_fst.prodMk
                                         (continuous_driftedBrownianPath.measurable.comp
                                           ((measurable_const ).prodMk measurable_snd)))

def brownianUpperConditionedReferenceFutureKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    Kernel ℝ (ℚ → ℝ) :=
  (Kernel.deterministic
    (fun z : ℝ × BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals z.1
        (driftedBrownianPath (-ν) z.2))
    (measurable_brownianUpperConditionedReferenceFutureMap ν)) ∘ₖ
      brownianUpperConditionedRawPairKernel B ν hν

instance isSFiniteKernel_brownianUpperConditionedReferenceFutureKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    IsSFiniteKernel (brownianUpperConditionedReferenceFutureKernel B ν hν) := by
  unfold brownianUpperConditionedReferenceFutureKernel
  infer_instance

theorem brownianUpperConditionedReferenceFutureKernel_apply :
    brownianUpperConditionedReferenceFutureKernel B ν hν x =
      (brownianUpperConditionedRawKernel B ν hν x).map
         fun q => brownianUpperConditionedPositiveRationalEvals x
          (driftedBrownianPath (-ν) q)  := by
  rw [brownianUpperConditionedReferenceFutureKernel,
    Kernel.deterministic_comp_eq_map
      (measurable_brownianUpperConditionedReferenceFutureMap ν),
    Kernel.map_apply _
      (measurable_brownianUpperConditionedReferenceFutureMap ν), brownianUpperConditionedRawPairKernel_apply,
    Measure.dirac_prod, Measure.map_map
    (measurable_brownianUpperConditionedReferenceFutureMap ν)
    measurable_prodMk_left]
  rfl

include hx in
theorem brownianUpperConditionedReferenceFutureKernel_apply_conditioned :
    brownianUpperConditionedReferenceFutureKernel B ν hν x =
    (brownianBelowConditionedLaw B ν x).map
         fun q => brownianUpperConditionedPositiveRationalEvals x q  := by
  have hEval : Measurable  fun q : BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals x q  :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp
      (measurable_const.prodMk measurable_id)
  have hD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp
      ((measurable_const (a := -ν)).prodMk measurable_id)
  have hcomp : (fun q  =>
      brownianUpperConditionedPositiveRationalEvals x _) =
       brownianUpperConditionedPositiveRationalEvals x  ∘
        driftedBrownianPath (-ν) := rfl
  rw [brownianUpperConditionedReferenceFutureKernel_apply,
    hcomp, ← Measure.map_map hEval hD,
    show (brownianUpperConditionedRawKernel B ν hν x).map _ = brownianBelowConditionedLaw B ν x by
      let E  := {q | ∀ s : ℝ≥0, driftedBrownianPath (-ν) q s < x}
      have hE : MeasurableSet E := (measurableSet_brownianPath_below x).preimage (by fun_prop)
      have hmD : Measurable (driftedBrownianPath (-ν)) :=
        continuous_driftedBrownianPath.measurable.comp
          ((measurable_const (a := -ν)).prodMk measurable_id)
      rw [show brownianUpperConditionedRawKernel B ν hν x =
          (ENNReal.ofReal _)⁻¹ • B.restrict E by
          rw [brownianUpperConditionedRawKernel,
            Kernel.withDensity_apply _ (measurable_brownianUpperConditionedRawDensity ν), show brownianUpperConditionedRawDensity ν x =
          E.indicator  fun _ => (ENNReal.ofReal (conditionedH ν x))⁻¹  by
              funext q
              by_cases hq : q ∈ E
              · simp [brownianUpperConditionedRawDensity, E, hx, hq]
              simp [brownianUpperConditionedRawDensity, E, hq], withDensity_indicator hE, withDensity_const]
          rfl, brownianBelowConditionedLaw, Measure.map_smul _ hmD.aemeasurable]]

/-- Translating every absolute observation time and the initial clock by the same amount leaves
the positive Doob transition-chain density unchanged. -/
theorem conditionedPositiveTimeChainDensity_translate (d s : ℝ) (offsets values : Fin n → ℝ) :
    conditionedPositiveTimeChainDensity ν (d + s) x
        (List.ofFn fun i => d + offsets i) (List.ofFn values) =
      conditionedPositiveTimeChainDensity ν s x
        (List.ofFn offsets) (List.ofFn values) := by
  induction n generalizing s x with
  | zero => simp [conditionedPositiveTimeChainDensity]
  | succ n ih =>
      grind [conditionedPositiveTimeChainDensity, List.ofFn_succ]

include hν in
/-- The explicit finite Brownian Doob density is the real transition chain converted to an
`ENNReal` density on a cumulative elapsed schedule. -/
theorem brownianDoobFinitePDF_eq_chain_from_elapsed (t : ℝ) {ds : Fin n → ℝ≥0} (hds : ∀ i, 0 < ds i) (y : Fin n → ℝ) :
    ENNReal.ofReal (conditionedPositiveTimeChainDensity ν t x
      (List.ofFn fun i => t + (brownianFirstHitTimes n ds i : ℝ))
      (List.ofFn y)) = brownianDoobFinitePDF ν n ds x y := by
  induction n generalizing t x with
  | zero => simp [conditionedPositiveTimeChainDensity, brownianDoobFinitePDF]
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [brownianFirstHitTimes, Fin.cons_zero, Fin.cons_succ,
        NNReal.coe_add, conditionedPositiveTimeChainDensity, add_sub_cancel_left]
      rw [ENNReal.ofReal_mul
        (by
          by_cases hx : 0 < x
          · exact conditionedPositiveTransitionDensity_nonneg hν.le (by exact_mod_cast hds 0) hx (y 0)
          · simp [conditionedPositiveTransitionDensity, not_lt.mpr (le_of_not_gt hx)])]
      change _ * ENNReal.ofReal (conditionedPositiveTimeChainDensity ν
        (t + (ds 0 : ℝ)) (y 0)
        (List.ofFn fun i => t + ((ds 0 : ℝ) +
          (brownianFirstHitTimes n (Fin.tail ds) i : ℝ)))
        (List.ofFn (Fin.tail y))) = _
      simp_rw [← add_assoc]
      rw [ih (y 0) (t + (ds 0 : ℝ)) (ds := Fin.tail ds)
        (fun i => hds i.succ) (Fin.tail y)]
      rfl

include hx hoff hmono in
/-- Every strictly ordered positive rational projection of the Brownian reference future has the
same finite Doob density as the deterministic-time conditioned future kernel. -/
theorem brownianUpperConditionedReferenceFutureKernel_finite_projection (hB : IsBrownianReal (fun t p => p t) B) {t : ℝ} (ht : 0 < t) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν x).map
        (fun y i => y (offsets i)) A =
      ((Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
        (fun z y => conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
          (fun _ => z) y)) x A := by
  let ts (i : Fin n) := Real.toNNReal (offsets i : ℝ)
  have htsmono : StrictMono ts := by
    intro i j hij
    aesop
  let ds  := brownianFirstHitElapsed n ts
  have hds i : 0 < ds i := by
    exact brownianFirstHitElapsed_pos n ts (by
        intro i
        exact Real.toNNReal_pos.mpr (hoff i)) htsmono i
  have htimes : brownianFirstHitTimes n ds = ts := by
    cases n with
    | zero => funext i; exact Fin.elim0 i
    | succ m => exact brownianFirstHitTimes_elapsed m htsmono.monotone
  have hEval : Measurable  fun q : BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals x q  := measurable_brownianUpperConditionedPositiveRationalEvals.comp
                                                        (measurable_const.prodMk measurable_id)
  have hproject : Measurable  fun y : ℚ → ℝ => fun i => y (offsets i)  := by
    fun_prop
  have hmap := brownianBelowConditionedLaw_finite_positive_density_map hν n x ds hds hx hB
  have hcompose : (fun y : ℚ → ℝ => fun i => y (offsets i)) ∘
      (fun q : BrownianPath => brownianUpperConditionedPositiveRationalEvals x q) =
         fun q i => x - q (ts i)  := by
    rfl
  have hdens (y : Fin n → ℝ) : brownianDoobFinitePDF ν n ds x y =
        conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
          (fun _ => x) y := by
    have hchain := brownianDoobFinitePDF_eq_chain_from_elapsed ν x hν 0 hds y
    have htranslate := conditionedPositiveTimeChainDensity_translate ν x t 0 (fun i => (offsets i : ℝ)) y
    have htimesReal : (fun i : Fin n => (brownianFirstHitTimes n ds i : ℝ)) =
        fun i => (offsets i : ℝ) := by
      funext i
      simpa [ts, Real.coe_toNNReal _ (hoff i).le] using
        congrArg (fun z : ℝ≥0 => (z : ℝ)) (congrFun htimes i)
    rw [show  List.ofFn _  =
        List.ofFn  fun i => (offsets i : ℝ)  by simp_all] at hchain
    have htargetNonneg : 0 ≤ conditionedPositiveTimeChainDensity ν t x
        (List.ofFn fun i : _ => t + (offsets i : ℝ)) (List.ofFn y) :=
      conditionedPositiveTimeChainDensity_nonneg hν.le _ _ (by simp)
    change _ =
      ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν t x
        ..))
    grind
  have hinput : Measurable  fun z : ℝ × (Fin n → ℝ) =>
      ( fun _ : Fin 1 => z.1 , z.2)  := by
    fun_prop
  have hmeasDensity : Measurable  fun z : ℝ × _ =>
      conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
        (fun _ => z.1) z.2  := (measurable_conditionedPositiveFutureVectorDensity (ν := ν) (fun _ : Fin 1 => t) _).comp hinput
  rw [show  (brownianUpperConditionedReferenceFutureKernel B ν hν x).map
          _  =
        volume.withDensity (brownianDoobFinitePDF ν n ds x) by
      simp_all [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx, Measure.map_map hproject hEval], Kernel.withDensity_apply _ hmeasDensity x, Kernel.const_apply, show volume.withDensity _ =
      volume.withDensity (conditionedPositiveFutureVectorDensity ν
   (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ)) fun _ => x) by
      congr 1
      grind]

include hP ht

/-- The conditioned entrance state is strictly positive almost surely at every positive
deterministic time. -/
theorem conditionedPositiveStateAt_pos_ae :
    ∀ᵐ p ∂P, 0 < conditionedPositiveStateAt t p := by
  have hfd := negativeConditionedLaw_positiveFDD (n := 1) hP (by norm_num) _ (fun _ => ht) (by
      intro i j hij
      grind)
  let f (z : Fin 1 → ℝ) := ENNReal.ofReal (max 0
(conditionedPositiveFDDDensity ν [t] [z 0]))
  have heval : Measurable  fun z : Fin 1 → ℝ => _  := measurable_pi_apply 0
  have hnull : (P.map (conditionedPositiveStateAt t)) {x  | x ≤ 0} = 0 := by
    rw [show P.map _ =
      ((volume : Measure _).withDensity f).map _ by
        calc
          _ =
              (P.map _).map
                _ := by
              rw [Measure.map_map heval (by
                  apply measurable_pi_iff.mpr
                  intro i
                  exact (ContinuousMap.measurable_eval t).neg)]
              rfl
          _ = _ := congrArg _ (by assumption)]
    calc
      _ =
        (volume.withDensity f)
          ((fun z  => z 0) ⁻¹' {x  | x ≤ 0}) :=
        Measure.map_apply heval (measurableSet_le measurable_id measurable_const)
      _ = 0 := by
        rw [show (fun z  => z 0) ⁻¹' {x : ℝ | x ≤ 0} =
            {z : Fin 1 → ℝ | z 0 ≤ 0} by rfl, withDensity_apply f
          (measurableSet_le (measurable_pi_apply 0) measurable_const)]
        apply setLIntegral_eq_zero
          (measurableSet_le (measurable_pi_apply 0) measurable_const)
        intro z hz
        simp [f, conditionedPositiveFDDDensity, conditionedPositiveEntranceDensity, not_lt.mpr hz]
  exact (ae_map_iff  
    (by fun_prop)
    
    (by measurability)).1 (by
      rw [ae_iff]
      grind)

include hoff hmono hB in
/-- The joint endpoint/future law built from the abstract conditional kernel and from the actual
Brownian upper-conditioned reference kernel agree after every finite strictly ordered positive
rational projection. -/
theorem conditionedPositiveFutureKernel_reference_finite_compProd [IsFiniteMeasure P] (hMonoEndpoint : StrictMono (Fin.append (fun _ : Fin 1 => t)
       fun i => t + (offsets i : ℝ).toNNReal )) :
    let project : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
    let pairProject :  ℝ × (ℚ → ℝ)  →  ℝ × (Fin n → ℝ)  :=
      fun z => (z.1, project z.2)
    (( P.map (conditionedPositiveStateAt t)  ⊗ₘ conditionedPositiveFutureKernel t P).map
      pairProject) =
     ( P.map (conditionedPositiveStateAt t)  ⊗ₘ
      brownianUpperConditionedReferenceFutureKernel B ν hν).map pairProject  := by
  classical
  let project (y : ℚ → ℝ) (i : Fin n) := y (offsets i)
  let pairProject (z : ℝ × (ℚ → ℝ)) := (z.1, project z.2)
  let μx  := P.map (conditionedPositiveStateAt t)
  let κA  := conditionedPositiveFutureKernel t P
  let κR  := brownianUpperConditionedReferenceFutureKernel B ν hν
  let κD : Kernel ℝ (Fin n → ℝ) :=
    (Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
      fun x => conditionedPositiveFutureVectorDensity ν
       (fun _ : Fin 1 => (t : ℝ)) (fun i => (t : ℝ) + (offsets i : ℝ))
       fun _ => x
  have hproject : Measurable project := by
    fun_prop
  have hpairProject : Measurable pairProject :=
    measurable_fst.prodMk (hproject.comp measurable_snd)
  have hrect D : MeasurableSet D → ∀ C, MeasurableSet C →
       ((μx ⊗ₘ κA).map pairProject) (D ×ˢ C)  =
         ((μx ⊗ₘ κR).map pairProject) (D ×ˢ C)  := by
    intro hD C hC
    have hpre : pairProject ⁻¹'  D ×ˢ C  = D ×ˢ (project ⁻¹' C) := by
      rfl
    have hReference x (hx : 0 < x) :
        κR.map project x C = κD x C := by
      grind [Kernel.map_apply, brownianUpperConditionedReferenceFutureKernel_finite_projection]
    exact (show ((μx ⊗ₘ κA).map pairProject) _ =
        ∫⁻ x in D, κA.map project x C ∂μx by
        rw [Measure.map_apply hpairProject (by measurability), hpre,
          Measure.compProd_apply_prod hD (hC.preimage hproject)]
        apply setLIntegral_congr_fun hD
        intro x hx
        simp [Kernel.map_apply' _ hproject x hC]).trans ((setLIntegral_congr_fun_ae hD
      ((show ∀ᵐ x ∂μx, κA.map project x C = κR.map project x C by
        filter_upwards [ conditionedPositiveFutureKernel_finite_projection_eq_density (hP := hP) n ht hoff hMonoEndpoint hC ,  (ae_map_iff  
                                    (by fun_prop)
      
                                    (by measurability)).2
                                    (conditionedPositiveStateAt_pos_ae _ hP ht) ] with x hA hx
        grind).mono fun _ h _ => h)).trans (show ((μx ⊗ₘ κR).map pairProject) _ =
        ∫⁻ x in D, κR.map project x C ∂μx by
        rw [Measure.map_apply hpairProject (by measurability), hpre,
          Measure.compProd_apply_prod hD (hC.preimage hproject)]
        apply setLIntegral_congr_fun hD
        intro x hx
        simp [Kernel.map_apply' _ hproject x hC]).symm)
  exact measure_eq_of_prod_rectangles (by norm_num) hrect (by simpa using hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)

omit hP ht in
include hx hν in
theorem brownianBelowConditionedLaw_eval_zero_ae (hB : IsBrownianReal (fun t p => p t) B) :
    ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q 0 = 0 := by
  let drift  := driftedBrownianPath (-ν)
  let S  := {p | ∀ t : ℝ≥0, drift p t < x}
  have hdrift : Measurable drift :=
    continuous_driftedBrownianPath.measurable.comp
      ((measurable_const (a := -ν)).prodMk measurable_id)
  have hzeroRestrict : ∀ᵐ p ∂B.restrict S, p 0 = 0 := by
    apply (ae_restrict_iff' ((measurableSet_brownianPath_below x).preimage hdrift)).2
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    grind
  have hzeroMap : ∀ᵐ q ∂(B.restrict S).map drift, q 0 = 0 := by
    rw [ae_map_iff hdrift.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [hzeroRestrict] with p hp
    simp [drift, driftedBrownianPath, hp]
  rw [brownianBelowConditionedLaw, MeasureTheory.Measure.ae_ennreal_smul_measure_iff (by simp)]
  assumption

include hB

/-- The reference and abstract conditioned futures have the same full endpoint/future law.
Finite positive-time projections agree by the explicit density calculation; the rational
cylinder pi-system then gives equality on the entire future sequence. Nonpositive coordinates are
read from the endpoint, as both path constructions require. -/
theorem conditionedPositiveFutureKernel_reference_compProd [IsFiniteMeasure P] :
     P.map (conditionedPositiveStateAt t)  ⊗ₘ conditionedPositiveFutureKernel t P =
       P.map (conditionedPositiveStateAt t)  ⊗ₘ
        brownianUpperConditionedReferenceFutureKernel B ν hν := by
  classical
  let μA  :=
     P.map (conditionedPositiveStateAt t)  ⊗ₘ conditionedPositiveFutureKernel t P
  let μR  :=
     P.map (conditionedPositiveStateAt t)  ⊗ₘ
      brownianUpperConditionedReferenceFutureKernel B ν hν
  have hdiagSet : MeasurableSet {z : ℝ × (ℚ → ℝ) |
      ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1} := by
    measurability
  have hdiagA : ∀ᵐ z ∂μA, ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1 := by
    change ∀ᵐ z ∂  P.map _  ⊗ₘ
      conditionedPositiveFutureKernel .. , _
    rw [conditionedPositiveFutureKernel_compProd, ae_map_iff
      ((measurable_conditionedPositiveStateAt t).prodMk
        (measurable_conditionedPositiveFutureRationalEvals t)).aemeasurable hdiagSet]
    filter_upwards with p
    intro q hq
    let s : ℝ≥0 := ⟨max (q : ℝ) 0, by positivity⟩
    simp [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath,
      conditionedPositiveStateAt, s, show s = 0 by
        apply Subtype.ext
        simp [s, max_eq_right hq]]
  have hdiagR : ∀ᵐ z ∂μR, _ := Measure.ae_compProd_of_ae_ae hdiagSet (by
                                                              filter_upwards [ (ae_map_iff  
                                                                                 (by fun_prop)
      
                                                                                 (by measurability)).2
                                                                                 (conditionedPositiveStateAt_pos_ae _ hP ht) ] with x hx
                                                              rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx]
                                                              apply (ae_map_iff
                                                                 (measurable_brownianUpperConditionedPositiveRationalEvals.comp
                                                                  (measurable_const.prodMk measurable_id)).aemeasurable 
                                                                (by measurability)).2
                                                              filter_upwards [brownianBelowConditionedLaw_eval_zero_ae B ν x hν hx hB]
                                                                with p hp
                                                              intro q hq
                                                              let s : ℝ≥0 := ⟨max (q : ℝ) 0, by positivity⟩
                                                              simp [brownianUpperConditionedPositiveRationalEvals, brownianUpperConditionedPositivePath, s, show s = 0 by
                                                                  apply Subtype.ext
                                                                  simp [s, max_eq_right hq], hp])
  let pack : ℝ × (ℚ → ℝ) → (Fin 1 → ℝ) × (ℚ → ℝ) :=
    fun z => (fun _ => z.1, z.2)
  have hpack : Measurable pack := by
    fun_prop
  let μAp : Measure ((Fin 1 → ℝ) × (ℚ → ℝ)) := μA.map pack
  let μRp : Measure ((Fin 1 → ℝ) × (ℚ → ℝ)) := μR.map pack
  have hrect : ∀ s ∈ MeasureTheory.measurableCylinders  fun _  => ℝ ,
      ∀ u ∈ MeasureTheory.measurableCylinders  fun _ : ℚ => ℝ ,
        μAp (s ×ˢ u) = μRp (s ×ˢ u) := by
    intro s hs u hu
    obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
    obtain ⟨J, T, hT, rfl⟩ := (MeasureTheory.mem_measurableCylinders u).mp hu
    let positiveGrid : Finset ℚ := J.filter fun q => 0 < (q : ℝ)
    let n := positiveGrid.card
    let offsets : Fin n → ℚ := fun i => (positiveGrid.orderIsoOfFin rfl i).val
    have hOffsetsPos : ∀ i, 0 < (offsets i : ℝ) := by
      grind
    let futureTimes : Fin n → ℝ≥0 := fun i => t + (offsets i : ℝ).toNNReal
    have hFutureMono : StrictMono futureTimes := by
      intro i j hij
      aesop
    let futureProject : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
    let pairProject : ℝ × (ℚ → ℝ) → ℝ × (Fin n → ℝ) :=
      fun z => (z.1, futureProject z.2)
    have hPairProject : Measurable pairProject :=
      measurable_fst.prodMk (by fun_prop)
    let readPair (z : ℝ × (Fin n → ℝ)) :  (∀ i : I, ℝ) ×  ∀ j : J, ℝ   := (fun _ => z.1, fun j =>
                                                                    if hq : 0 < (j.1 : ℝ) then
                                                                      z.2 ((positiveGrid.orderIsoOfFin rfl).symm ⟨j.1,
                                                                        Finset.mem_filter.mpr ⟨j.2, hq⟩⟩)
                                                                    else z.1)
    have hReadPair : Measurable readPair := by
      apply (measurable_pi_iff.mpr fun _ => measurable_fst).prodMk
      apply measurable_pi_iff.mpr
      intro j
      by_cases hq : 0 < (j.1 : ℝ)
      · simp only [dite_eq_left hq]
        fun_prop
      · simp only [dite_eq_right hq]
        exact measurable_fst
    have hReadA : ∀ᵐ z ∂μA, readPair (pairProject z) =
        (I.restrict  fun _ : Fin 1 => z.1 , J.restrict z.2) := by
      filter_upwards [hdiagA] with z hz
      apply Prod.ext
      · funext i
        rfl
      · funext j
        by_cases hq : 0 < (j.1 : ℝ)
        · have hjGrid : j.1 ∈ positiveGrid :=
            Finset.mem_filter.mpr ⟨j.2, hq⟩
          let i : Fin n := (positiveGrid.orderIsoOfFin rfl).symm ⟨j.1, hjGrid⟩
          have hi : positiveGrid.orderIsoOfFin rfl i = _ :=
            (positiveGrid.orderIsoOfFin rfl).apply_symm_apply _
          have hoff : offsets i = j.1 := congrArg Subtype.val hi
          simp_all [readPair, pairProject, futureProject, i]
        · have hq' : (j.1 : ℝ) ≤ 0 := le_of_not_gt hq
          have hdiag := hz j.1 hq'
          simp [readPair, pairProject, hq, hdiag]
    have hReadR : ∀ᵐ z ∂μR, readPair (pairProject z) =
        (I.restrict  fun _ : Fin 1 => z.1 , J.restrict z.2) := by
      filter_upwards [hdiagR] with z hz
      apply Prod.ext
      · funext i
        rfl
      · funext j
        by_cases hq : 0 < (j.1 : ℝ)
        · have hjGrid : j.1 ∈ positiveGrid :=
            Finset.mem_filter.mpr ⟨j.2, hq⟩
          let i : Fin n := (positiveGrid.orderIsoOfFin rfl).symm ⟨j.1, hjGrid⟩
          have hi : positiveGrid.orderIsoOfFin rfl i = _ :=
            (positiveGrid.orderIsoOfFin rfl).apply_symm_apply _
          have hoff : offsets i = j.1 := congrArg Subtype.val hi
          simp_all [readPair, pairProject, futureProject, i]
        · have hq' : (j.1 : ℝ) ≤ 0 := le_of_not_gt hq
          have hdiag := hz j.1 hq'
          simp [readPair, pairProject, hq, hdiag]
    have hmapEventA : μAp (MeasureTheory.cylinder I S ×ˢ MeasureTheory.cylinder J T) =
        ((μA.map pairProject).map readPair) (S ×ˢ T) := by
      rw [Measure.map_apply hpack
        (MeasurableSet.prod
          (MeasurableSet.of_mem_measurableCylinders
            (MeasureTheory.cylinder_mem_measurableCylinders I S hS))
          (MeasurableSet.of_mem_measurableCylinders
            (MeasureTheory.cylinder_mem_measurableCylinders J T hT))),
        Measure.map_map hReadPair hPairProject,
        Measure.map_apply (hReadPair.comp hPairProject) (MeasurableSet.prod hS hT)]
      apply measure_congr
      filter_upwards [hReadA] with z hz
      simp [pack, hz]
    have hmapEventR : μRp (MeasureTheory.cylinder I S ×ˢ MeasureTheory.cylinder J T) =
        ((μR.map pairProject).map readPair) (S ×ˢ T) := by
      rw [Measure.map_apply hpack
        (MeasurableSet.prod
          (MeasurableSet.of_mem_measurableCylinders
            (MeasureTheory.cylinder_mem_measurableCylinders I S hS))
          (MeasurableSet.of_mem_measurableCylinders
            (MeasureTheory.cylinder_mem_measurableCylinders J T hT))),
        Measure.map_map hReadPair hPairProject,
        Measure.map_apply (hReadPair.comp hPairProject) (MeasurableSet.prod hS hT)]
      apply measure_congr
      filter_upwards [hReadR] with z hz
      simp [pack, hz]
    have hfiniteProj : μA.map pairProject = μR.map pairProject := by
      simpa [μA, μR, pairProject, futureProject] using
         conditionedPositiveFutureKernel_reference_finite_compProd (n := n) (hP := hP) B _ hB hν ht hOffsetsPos (by
          intro i j hij
          simpa [offsets] using (positiveGrid.orderIsoOfFin rfl).strictMono hij) (strictMono_finAppend_of_cross _ (by
          intro i j hij
          grind) hFutureMono fun _ j => by
                                                                         aesop) 
    grind
  let : IsFiniteMeasure μAp := ⟨by
      simp⟩
  have hpacked := measure_eq_of_cylinder_rectangles hrect (by simpa using  hrect Set.univ
                                                                      (MeasureTheory.univ_mem_measurableCylinders fun _  => ℝ) Set.univ
                                                                      (MeasureTheory.univ_mem_measurableCylinders fun _  => ℝ) )
  let unpack (z : (Fin 1 → ℝ) × (ℚ → ℝ)) := (z.1 0, z.2)
  have hunpack : Measurable unpack :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hpackUnpack : unpack ∘ pack = id := by
    funext z
    ext <;> rfl
  have hleft : μA = μAp.map unpack := by
    grind [Measure.map_map, Measure.map_id]
  grind [Measure.map_map, Measure.map_id]

end DOZZ.Proofs
