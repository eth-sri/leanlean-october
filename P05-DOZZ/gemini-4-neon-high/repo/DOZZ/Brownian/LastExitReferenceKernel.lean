/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import DOZZ.Brownian.LastExitBrownianReferenceShift
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

def brownianUpperConditionedPositiveRationalEvals (x : ℝ) (q : BrownianPath) : ℚ → ℝ :=
  fun r => brownianUpperConditionedPositivePath x q ⟨max (r : ℝ) 0, le_max_right _ _⟩

theorem measurable_brownianUpperConditionedPositiveRationalEvals :
    Measurable (fun z : ℝ × BrownianPath => brownianUpperConditionedPositiveRationalEvals z.1 z.2) :=
  measurable_pi_iff.mpr fun _ => measurable_fst.sub ((ContinuousMap.measurable_eval _).comp measurable_snd)

theorem measurable_conditionedH_ref (ν : ℝ) : Measurable (conditionedH ν) := by
  unfold conditionedH; split_ifs <;> fun_prop

noncomputable def brownianUpperConditionedRawDensity (ν x : ℝ) (q : BrownianPath) : ℝ≥0∞ :=
  if 0 < x then (ENNReal.ofReal (conditionedH ν x))⁻¹ *
    ({q : BrownianPath | ∀ s : ℝ≥0, driftedBrownianPath (-ν) q s < x}.indicator (fun _ => 1) q) else 0

private lemma measurable_brownianUpperConditionedRawDensity (ν : ℝ) :
    Measurable (Function.uncurry (brownianUpperConditionedRawDensity ν)) := by
  have hD : Measurable (fun z : ℝ × BrownianPath => (z.1, driftedBrownianPath (-ν) z.2)) :=
    measurable_fst.prodMk (continuous_driftedBrownianPath.measurable.comp ((measurable_const (a := -ν)).prodMk measurable_snd))
  have hsurv : MeasurableSet {z : ℝ × BrownianPath | ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1} := by
    rw [show {z : ℝ × BrownianPath | ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1} =
      ((fun z : ℝ × BrownianPath => (z.1, driftedBrownianPath (-ν) z.2)) ⁻¹' {z | ∃ s : ℝ≥0, z.1 ≤ z.2 s})ᶜ by
      ext z; simp [not_le]]
    exact (measurableSet_brownianPath_joint_hit.preimage hD).compl
  have hweight : Measurable (fun z : ℝ × BrownianPath => if 0 < z.1 then (ENNReal.ofReal (conditionedH ν z.1))⁻¹ else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (ENNReal.measurable_ofReal.comp ((measurable_conditionedH_ref ν).comp measurable_fst)).inv measurable_const
  rw [show Function.uncurry (brownianUpperConditionedRawDensity ν) =
    fun z => (if 0 < z.1 then (ENNReal.ofReal (conditionedH ν z.1))⁻¹ else 0) *
      {z : ℝ × BrownianPath | ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1}.indicator (fun _ => 1) z from
    funext fun z => by
      unfold Function.uncurry brownianUpperConditionedRawDensity
      split_ifs with hx
      · by_cases hq : ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1 <;> simp [hq]
      · simp]
  exact hweight.mul (measurable_const.indicator hsurv)

noncomputable def brownianUpperConditionedRawKernel (B : Measure BrownianPath) [SFinite B]
    (ν : ℝ) (_hν : 0 < ν) : Kernel ℝ BrownianPath :=
  (Kernel.const ℝ B).withDensity (brownianUpperConditionedRawDensity ν)

instance isSFiniteKernel_brownianUpperConditionedRawKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    IsSFiniteKernel (brownianUpperConditionedRawKernel B ν hν) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ B) fun x q => by
    unfold brownianUpperConditionedRawDensity
    split_ifs with hx
    · have hpos : 0 < conditionedH ν x := by
        rw [conditionedH, ite_eq_right hν.ne']; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have hlt : (ENNReal.ofReal (conditionedH ν x))⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hpos)
      refine (lt_of_le_of_lt ?_ hlt).ne
      by_cases hq : q ∈ {q : BrownianPath | ∀ s : ℝ≥0, driftedBrownianPath (-ν) q s < x} <;> simp [hq]
    · simp

noncomputable def brownianUpperConditionedRawPairKernel (B : Measure BrownianPath)
    [SFinite B] (ν : ℝ) (hν : 0 < ν) : Kernel ℝ (ℝ × BrownianPath) :=
  (Kernel.parallelComp (Kernel.id : Kernel ℝ ℝ) (brownianUpperConditionedRawKernel B ν hν)) ∘ₖ
    Kernel.deterministic (fun x : ℝ => (x, x)) (by fun_prop)

instance isSFiniteKernel_brownianUpperConditionedRawPairKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    IsSFiniteKernel (brownianUpperConditionedRawPairKernel B ν hν) := by
  unfold brownianUpperConditionedRawPairKernel; infer_instance

lemma measurable_refFutureMap (ν : ℝ) :
    Measurable (fun z : ℝ × BrownianPath => brownianUpperConditionedPositiveRationalEvals z.1 (driftedBrownianPath (-ν) z.2)) :=
  measurable_brownianUpperConditionedPositiveRationalEvals.comp
    (measurable_fst.prodMk (continuous_driftedBrownianPath.measurable.comp ((measurable_const (a := -ν)).prodMk measurable_snd)))

noncomputable def brownianUpperConditionedReferenceFutureKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) : Kernel ℝ (ℚ → ℝ) :=
  (Kernel.deterministic (fun z : ℝ × BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals z.1 (driftedBrownianPath (-ν) z.2))
    (measurable_refFutureMap ν)) ∘ₖ brownianUpperConditionedRawPairKernel B ν hν

instance isSFiniteKernel_brownianUpperConditionedReferenceFutureKernel
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) :
    IsSFiniteKernel (brownianUpperConditionedReferenceFutureKernel B ν hν) := by
  unfold brownianUpperConditionedReferenceFutureKernel; infer_instance

private lemma brownianUpperConditionedReferenceFutureKernel_apply
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) (x : ℝ) :
    brownianUpperConditionedReferenceFutureKernel B ν hν x =
      (brownianUpperConditionedRawKernel B ν hν x).map
        (fun q => brownianUpperConditionedPositiveRationalEvals x (driftedBrownianPath (-ν) q)) := by
  have hpair : brownianUpperConditionedRawPairKernel B ν hν x =
      (Measure.dirac x).prod (brownianUpperConditionedRawKernel B ν hν x) := by
    rw [brownianUpperConditionedRawPairKernel, Kernel.comp_deterministic_eq_comap _ (by fun_prop)]
    simp [Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.id_apply]
  rw [brownianUpperConditionedReferenceFutureKernel, Kernel.deterministic_comp_eq_map (measurable_refFutureMap ν),
    Kernel.map_apply _ (measurable_refFutureMap ν), hpair, Measure.dirac_prod,
    Measure.map_map (measurable_refFutureMap ν) measurable_prodMk_left]; rfl

theorem brownianUpperConditionedReferenceFutureKernel_apply_conditioned
    (B : Measure BrownianPath) [SFinite B] (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) :
    brownianUpperConditionedReferenceFutureKernel B ν hν x =
      (brownianBelowConditionedLaw B ν x).map (fun q => brownianUpperConditionedPositiveRationalEvals x q) := by
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp ((measurable_const (a := -ν)).prodMk measurable_id)
  have hEval : Measurable (fun q : BrownianPath => brownianUpperConditionedPositiveRationalEvals x q) :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp ((measurable_const (a := x)).prodMk measurable_id)
  let E : Set BrownianPath := {q | ∀ s : ℝ≥0, driftedBrownianPath (-ν) q s < x}
  have hE : MeasurableSet E := (measurableSet_brownianPath_below x).preimage hmD
  have hraw : (brownianUpperConditionedRawKernel B ν hν x).map (driftedBrownianPath (-ν)) =
      brownianBelowConditionedLaw B ν x := by
    rw [brownianUpperConditionedRawKernel, Kernel.withDensity_apply _ (measurable_brownianUpperConditionedRawDensity ν),
      show brownianUpperConditionedRawDensity ν x = E.indicator (fun _ => (ENNReal.ofReal (conditionedH ν x))⁻¹) from
        funext fun q => by by_cases hq : q ∈ E <;> simp [brownianUpperConditionedRawDensity, E, hx, hq],
      withDensity_indicator hE,
      withDensity_const, Kernel.const_apply, brownianBelowConditionedLaw, Measure.map_smul _ hmD.aemeasurable]
  rw [brownianUpperConditionedReferenceFutureKernel_apply,
    show (fun q => brownianUpperConditionedPositiveRationalEvals x (driftedBrownianPath (-ν) q)) =
      (fun q => brownianUpperConditionedPositiveRationalEvals x q) ∘ driftedBrownianPath (-ν) from rfl,
    ← Measure.map_map hEval hmD, hraw]

theorem conditionedPositiveTimeChainDensity_translate
    (ν d s : ℝ) {n : ℕ} (x : ℝ) (offsets values : Fin n → ℝ) :
    conditionedPositiveTimeChainDensity ν (d + s) x (List.ofFn fun i => d + offsets i) (List.ofFn values) =
      conditionedPositiveTimeChainDensity ν s x (List.ofFn offsets) (List.ofFn values) := by
  induction n generalizing s x with
  | zero => simp [conditionedPositiveTimeChainDensity]
  | succ n ih =>
    simp only [List.ofFn_succ, conditionedPositiveTimeChainDensity, show (d + offsets 0) - (d + s) = offsets 0 - s by ring]
    rw [ih (offsets 0) (values 0) (fun i => offsets i.succ) (fun i => values i.succ)]

theorem brownianDoobFinitePDF_eq_chain_from_elapsed
    (ν t x : ℝ) (hν : 0 < ν) (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (y : Fin n → ℝ) :
    ENNReal.ofReal (conditionedPositiveTimeChainDensity ν t x
      (List.ofFn fun i => t + (brownianFirstHitTimes n ds i : ℝ)) (List.ofFn y)) =
      brownianDoobFinitePDF ν n ds x y := by
  induction n generalizing t x with
  | zero => simp [conditionedPositiveTimeChainDensity, brownianDoobFinitePDF]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [brownianFirstHitTimes, Fin.cons_zero, Fin.cons_succ, NNReal.coe_add,
      conditionedPositiveTimeChainDensity, add_sub_cancel_left]
    have hnn : 0 ≤ conditionedPositiveTransitionDensity ν (ds 0 : ℝ) x (y 0) := by
      by_cases hx : 0 < x
      · exact conditionedPositiveTransitionDensity_nonneg hν.le (by exact_mod_cast hds 0) hx (y 0)
      · simp [conditionedPositiveTransitionDensity, hν.le, (by exact_mod_cast hds 0 : (0 : ℝ) < ds 0),
          not_lt.mpr (le_of_not_gt hx)]
    rw [ENNReal.ofReal_mul hnn]
    change _ * ENNReal.ofReal (conditionedPositiveTimeChainDensity ν (t + (ds 0 : ℝ)) (y 0)
      (List.ofFn fun i => t + ((ds 0 : ℝ) + (brownianFirstHitTimes n (Fin.tail ds) i : ℝ)))
      (List.ofFn (Fin.tail y))) = _
    simp_rw [← add_assoc]
    rw [ih (t + (ds 0 : ℝ)) (y 0) (Fin.tail ds) (fun i => hds i.succ) (Fin.tail y)]; rfl

theorem brownianUpperConditionedReferenceFutureKernel_finite_projection
    (B : Measure BrownianPath) [SFinite B] (hB : IsBrownianReal (fun t p => p t) B)
    (ν t x : ℝ) (hν : 0 < ν) (_ht : 0 < t) (hx : 0 < x)
    (n : ℕ) (offsets : Fin n → ℚ) (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (A : Set (Fin n → ℝ)) (_hA : MeasurableSet A) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν x).map (fun y i => y (offsets i)) A =
      ((Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
        (fun z y => conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ)) (fun _ => z) y)) x A := by
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i : ℝ)
  have htsmono : StrictMono ts := fun i j hij => by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le, Real.coe_toNNReal _ (hoff j).le]; exact_mod_cast hmono hij
  let ds : Fin n → ℝ≥0 := brownianFirstHitElapsed n ts
  have hds : ∀ i, 0 < ds i := brownianFirstHitElapsed_pos n ts (fun i => Real.toNNReal_pos.mpr (hoff i)) htsmono
  have htimes : brownianFirstHitTimes n ds = ts := by
    cases n with | zero => exact funext fun i => i.elim0 | succ m => exact brownianFirstHitTimes_elapsed m ts htsmono.monotone
  have hEval : Measurable (fun q : BrownianPath => brownianUpperConditionedPositiveRationalEvals x q) :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hproj : Measurable (fun y : ℚ → ℝ => fun i => y (offsets i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (offsets i)
  have hcomp : (fun y : ℚ → ℝ => fun i => y (offsets i)) ∘ (fun q : BrownianPath => brownianUpperConditionedPositiveRationalEvals x q) =
      fun q i => x - q (brownianFirstHitTimes n ds i) := funext fun q => funext fun i => by
    rw [htimes]
    have htime : (⟨max (offsets i : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = ts i :=
      Subtype.ext (by simp [ts, max_eq_left (hoff i).le, Real.coe_toNNReal _ (hoff i).le])
    simp [brownianUpperConditionedPositiveRationalEvals, brownianUpperConditionedPositivePath, htime]
  have href : (brownianUpperConditionedReferenceFutureKernel B ν hν x).map (fun y i => y (offsets i)) =
      volume.withDensity (brownianDoobFinitePDF ν n ds x) := by
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx,
      Measure.map_map hproj hEval, hcomp, brownianBelowConditionedLaw_finite_positive_density_map B hB ν x hν hx n ds hds]
  have hdens : brownianDoobFinitePDF ν n ds x = fun y => conditionedPositiveFutureVectorDensity ν
      (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ)) (fun _ => x) y := funext fun y => by
    have hchain := brownianDoobFinitePDF_eq_chain_from_elapsed ν 0 x hν n ds hds y
    have htr : conditionedPositiveTimeChainDensity ν t x (List.ofFn fun i => t + (offsets i : ℝ)) (List.ofFn y) =
        conditionedPositiveTimeChainDensity ν 0 x (List.ofFn fun i => (offsets i : ℝ)) (List.ofFn y) := by
      simpa using conditionedPositiveTimeChainDensity_translate ν t 0 x (fun i => (offsets i : ℝ)) y
    have hleft : (List.ofFn fun i : Fin n => (0 : ℝ) + (brownianFirstHitTimes n ds i : ℝ)) = List.ofFn (fun i => (offsets i : ℝ)) := by
      congr 1; funext i; simpa [ts, Real.coe_toNNReal _ (hoff i).le] using congrArg (fun z : ℝ≥0 => (z : ℝ)) (congrFun htimes i)
    rw [hleft, ← htr] at hchain
    change brownianDoobFinitePDF ν n ds x y = ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν t x
      (List.ofFn fun i => t + (offsets i : ℝ)) (List.ofFn y)))
    rw [max_eq_right (conditionedPositiveTimeChainDensity_nonneg (t₀ := t) (x₀ := x) hν.le _ _ (by simp)), hchain]
  have hmeasD : Measurable (fun z : ℝ × (Fin n → ℝ) => conditionedPositiveFutureVectorDensity ν
      (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ)) (fun _ => z.1) z.2) :=
    (measurable_conditionedPositiveFutureVectorDensity ν (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))).comp
      ((measurable_pi_iff.mpr fun _ => measurable_fst).prodMk measurable_snd)
  rw [href, Kernel.withDensity_apply _ hmeasD x, Kernel.const_apply, hdens]

theorem conditionedPositiveStateAt_pos_ae
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) : ∀ᵐ p ∂P, 0 < conditionedPositiveStateAt t p := by
  have hfd := negativeConditionedLaw_positiveFDD hP 1 one_pos (fun _ => t) (fun _ => ht)
    (fun i j hij => by fin_cases i; fin_cases j; simp at hij)
  let f : (Fin 1 → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν [t] [z 0]))
  have hmap : P.map (conditionedPositiveStateAt t) = ((volume : Measure (Fin 1 → ℝ)).withDensity f).map (fun z => z 0) := by
    have hm : Measurable (fun p : BrownianPath => fun _ : Fin 1 => -(p t)) :=
      measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval t).neg
    have h1 : (fun z : Fin 1 → ℝ => z 0) ∘ (fun p : BrownianPath => fun _ : Fin 1 => -(p t)) = conditionedPositiveStateAt t := rfl
    rw [← h1, ← Measure.map_map (measurable_pi_apply 0) hm]
    exact congrArg (Measure.map fun z : Fin 1 → ℝ => z 0) (by simpa [f] using hfd)
  have hnull : (P.map (conditionedPositiveStateAt t)) {x : ℝ | x ≤ 0} = 0 := by
    rw [hmap, Measure.map_apply (measurable_pi_apply 0) (show MeasurableSet {x : ℝ | x ≤ 0} from measurableSet_Iic),
      show (fun z : Fin 1 → ℝ => z 0) ⁻¹' {x : ℝ | x ≤ 0} = {z | z 0 ≤ 0} from rfl,
      withDensity_apply f (measurableSet_le (measurable_pi_apply 0) measurable_const)]
    exact setLIntegral_eq_zero (measurableSet_le (measurable_pi_apply 0) measurable_const) fun z hz => by
      simp [f, conditionedPositiveFDDDensity, conditionedPositiveEntranceDensity, hP.1, ht, not_lt.mpr hz]
  exact (ae_map_iff (measurable_conditionedPositiveStateAt t).aemeasurable
    (measurableSet_lt measurable_const measurable_id)).1 (by rw [ae_iff]; simpa [not_lt] using hnull)

private lemma brownianBelowConditionedLaw_eval_zero_ae
    (B : Measure BrownianPath) [SFinite B] (hB : IsBrownianReal (fun t p => p t) B)
    (ν x : ℝ) (_hν : 0 < ν) (_hx : 0 < x) : ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q 0 = 0 := by
  have hdrift : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp ((measurable_const (a := -ν)).prodMk measurable_id)
  rw [brownianBelowConditionedLaw, Measure.ae_ennreal_smul_measure_iff (by simp : (ENNReal.ofReal (conditionedH ν x))⁻¹ ≠ 0),
    ae_map_iff hdrift.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const),
    ae_restrict_iff' (show MeasurableSet {p : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < x} from
      (measurableSet_brownianPath_below x).preimage hdrift)]
  exact hB.eval_zero_ae_eq_zero.mono fun p hp _ => by change driftedBrownianPath (-ν) p 0 = 0; simp [driftedBrownianPath, hp]

theorem brownianUpperConditionedReferenceFutureKernel_eval_zero_ae
    (B : Measure BrownianPath) [SFinite B] (hB : IsBrownianReal (fun t p => p t) B)
    (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) :
    ∀ᵐ y ∂brownianUpperConditionedReferenceFutureKernel B ν hν x, y 0 = x := by
  have hEval : Measurable (fun q : BrownianPath => brownianUpperConditionedPositiveRationalEvals x q) :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp ((measurable_const (a := x)).prodMk measurable_id)
  rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx,
    ae_map_iff hEval.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
  exact (brownianBelowConditionedLaw_eval_zero_ae B hB ν x hν hx).mono fun q hq => by
    change x - q ⟨max ((0 : ℚ) : ℝ) 0, le_max_right _ _⟩ = x
    rw [show (⟨max ((0 : ℚ) : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = 0 from Subtype.ext (by norm_num)]
    exact sub_eq_self.mpr hq

theorem conditionedPositiveFutureKernel_eq_reference_ae
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B] (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (hν : 0 < ν) :
    ∀ᵐ x ∂P.map (conditionedPositiveStateAt t),
      conditionedPositiveFutureKernel t P x = brownianUpperConditionedReferenceFutureKernel B ν hν x := by
  classical
  let μx := P.map (conditionedPositiveStateAt t)
  let κA := conditionedPositiveFutureKernel t P
  let κR := brownianUpperConditionedReferenceFutureKernel B ν hν
  let μA := μx ⊗ₘ κA; let μR := μx ⊗ₘ κR
  have hstatePos : ∀ᵐ x ∂μx, 0 < x := (ae_map_iff (measurable_conditionedPositiveStateAt t).aemeasurable
    (measurableSet_lt measurable_const measurable_id)).2 (conditionedPositiveStateAt_pos_ae hP t ht)
  have hfinProj : ∀ (n : ℕ) (offsets : Fin n → ℚ) (_ : ∀ i, 0 < (offsets i : ℝ)) (_ : StrictMono offsets)
      (_ : StrictMono (Fin.append (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ).toNNReal))),
      μA.map (fun z => (z.1, fun i => z.2 (offsets i))) = μR.map (fun z => (z.1, fun i => z.2 (offsets i))) := by
    intro n offsets hoff hmono hMonoEnd
    let proj : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
    let pproj : ℝ × (ℚ → ℝ) → ℝ × (Fin n → ℝ) := fun z => (z.1, proj z.2)
    have hproj : Measurable proj := measurable_pi_iff.mpr fun i => measurable_pi_apply (offsets i)
    have hpproj : Measurable pproj := measurable_fst.prodMk (hproj.comp measurable_snd)
    have hrect_val : ∀ (κ : Kernel ℝ (ℚ → ℝ)) [IsSFiniteKernel κ] (D : Set ℝ) (hD : MeasurableSet D)
        (C : Set (Fin n → ℝ)) (hC : MeasurableSet C),
        ((μx ⊗ₘ κ).map pproj) (D ×ˢ C) = ∫⁻ x in D, κ.map proj x C ∂μx := fun κ _ D hD C hC => by
      rw [Measure.map_apply hpproj (hD.prod hC), show pproj ⁻¹' (D ×ˢ C) = D ×ˢ (proj ⁻¹' C) by ext; simp [pproj],
        Measure.compProd_apply_prod hD (hC.preimage hproj)]
      exact setLIntegral_congr_fun hD fun x _ => (Kernel.map_apply' _ hproj x hC).symm
    have hrect : ∀ D, MeasurableSet D → ∀ C, MeasurableSet C → (μA.map pproj) (D ×ˢ C) = (μR.map pproj) (D ×ˢ C) := fun D hD C hC => by
      rw [hrect_val κA D hD C hC, hrect_val κR D hD C hC]
      refine setLIntegral_congr_fun_ae hD ?_
      filter_upwards [conditionedPositiveFutureKernel_finite_projection_eq_density (hP := hP) t ht n offsets hoff hMonoEnd C hC,
        hstatePos] with x hAx hx _
      rw [hAx, Kernel.map_apply _ hproj x, brownianUpperConditionedReferenceFutureKernel_finite_projection B hB ν t x hν ht hx n offsets hoff hmono C hC]
    exact measure_eq_of_prod_rectangles _ _ (measure_lt_top _ _) hrect
      (by simpa using hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)
  have hdiagSet : MeasurableSet {z : ℝ × (ℚ → ℝ) | ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1} := by
    rw [show {z : ℝ × (ℚ → ℝ) | ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1} = ⋂ q : ℚ, {z : ℝ × (ℚ → ℝ) | 0 < (q : ℝ) ∨ z.2 q = z.1} by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h q => if hq : (q : ℝ) ≤ 0 then Or.inr (h q hq) else Or.inl (lt_of_not_ge hq),
        fun h q hq => (h q).resolve_left (not_lt_of_ge hq)⟩]
    exact MeasurableSet.iInter fun q => by
      by_cases hq : 0 < (q : ℝ)
      · simp [hq]
      · simp only [hq, false_or]; exact measurableSet_eq_fun ((measurable_pi_apply q).comp measurable_snd) measurable_fst
  have hdiagA : ∀ᵐ z ∂μA, ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1 := by
    change ∀ᵐ z ∂(μx ⊗ₘ κA), _; rw [conditionedPositiveFutureKernel_compProd,
      ae_map_iff ((measurable_conditionedPositiveStateAt t).prodMk (measurable_conditionedPositiveFutureRationalEvals t)).aemeasurable hdiagSet]
    filter_upwards with p q hq
    simp only [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath, conditionedPositiveStateAt,
      show (⟨max (q : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = 0 from Subtype.ext (by simp [max_eq_right hq])]
    exact congrArg (fun u => -p u) (add_zero t)
  have hdiagR : ∀ᵐ z ∂μR, ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1 :=
    Measure.ae_compProd_of_ae_ae hdiagSet (hstatePos.mono fun x hx => by
      have hEval : Measurable (fun q : BrownianPath => brownianUpperConditionedPositiveRationalEvals x q) :=
        measurable_brownianUpperConditionedPositiveRationalEvals.comp ((measurable_const (a := x)).prodMk measurable_id)
      have hdiagX : MeasurableSet {y : ℚ → ℝ | ∀ q : ℚ, (q : ℝ) ≤ 0 → y q = x} :=
        hdiagSet.preimage ((measurable_const (a := x)).prodMk measurable_id)
      rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx,
        ae_map_iff hEval.aemeasurable hdiagX]
      exact (brownianBelowConditionedLaw_eval_zero_ae B hB ν x hν hx).mono fun p hp q hq => by
        change x - p ⟨max (q : ℝ) 0, le_max_right _ _⟩ = x
        rw [show (⟨max (q : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = 0 from Subtype.ext (by simp [max_eq_right hq])]
        exact sub_eq_self.mpr hp)
  let pack : ℝ × (ℚ → ℝ) → (Fin 1 → ℝ) × (ℚ → ℝ) := fun z => (fun _ => z.1, z.2)
  have hpack : Measurable pack := (measurable_pi_iff.mpr fun _ => measurable_fst).prodMk measurable_snd
  have hrect_cyl : ∀ s ∈ MeasureTheory.measurableCylinders (fun _ : Fin 1 => ℝ),
      ∀ u ∈ MeasureTheory.measurableCylinders (fun _ : ℚ => ℝ), (μA.map pack) (s ×ˢ u) = (μR.map pack) (s ×ˢ u) := by
    intro s hs u hu
    obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
    obtain ⟨J, T, hT, rfl⟩ := (MeasureTheory.mem_measurableCylinders u).mp hu
    let posG : Finset ℚ := J.filter fun q => 0 < (q : ℝ)
    let offsets : Fin posG.card → ℚ := fun i => (posG.orderIsoOfFin rfl i).val
    have hOffPos : ∀ i, 0 < (offsets i : ℝ) := fun i => (Finset.mem_filter.mp (posG.orderIsoOfFin rfl i).2).2
    have hOffMono : StrictMono offsets := fun _ _ hij => (posG.orderIsoOfFin rfl).strictMono hij
    have hMonoEnd := strictMono_finAppend_of_cross (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ).toNNReal)
      (fun i j hij => by fin_cases i; fin_cases j; omega)
      (fun i j hij => add_lt_add_of_le_of_lt le_rfl (NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal _ (hOffPos i).le, Real.coe_toNNReal _ (hOffPos j).le]; exact_mod_cast hOffMono hij)))
      fun _ j => lt_add_of_pos_right t (NNReal.coe_pos.mp (by rw [Real.coe_toNNReal _ (hOffPos j).le]; exact hOffPos j))
    let pproj : ℝ × (ℚ → ℝ) → ℝ × (Fin posG.card → ℝ) := fun z => (z.1, fun i => z.2 (offsets i))
    have hpproj : Measurable pproj := measurable_fst.prodMk ((measurable_pi_iff.mpr fun i => measurable_pi_apply (offsets i)).comp measurable_snd)
    let readP : ℝ × (Fin posG.card → ℝ) → (∀ _ : I, ℝ) × (∀ _ : J, ℝ) := fun z =>
      (fun _ => z.1, fun j => if hq : 0 < (j.1 : ℝ) then z.2 ((posG.orderIsoOfFin rfl).symm ⟨j.1, Finset.mem_filter.mpr ⟨j.2, hq⟩⟩) else z.1)
    have hreadP : Measurable readP := (measurable_pi_iff.mpr fun _ => measurable_fst).prodMk <|
      measurable_pi_iff.mpr fun j => by
        by_cases hq : 0 < (j.1 : ℝ)
        · simp only [dite_eq_left hq]; exact (measurable_pi_apply _).comp measurable_snd
        · simp only [dite_eq_right hq]; exact measurable_fst
    have hmapE : ∀ (μ : Measure (ℝ × (ℚ → ℝ))), (∀ᵐ z ∂μ, ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1) →
        (μ.map pack) (MeasureTheory.cylinder I S ×ˢ MeasureTheory.cylinder J T) = ((μ.map pproj).map readP) (S ×ˢ T) := fun μ hdiag => by
      rw [Measure.map_apply hpack ((MeasurableSet.of_mem_measurableCylinders (MeasureTheory.cylinder_mem_measurableCylinders I S hS)).prod
          (MeasurableSet.of_mem_measurableCylinders (MeasureTheory.cylinder_mem_measurableCylinders J T hT))),
        Measure.map_map hreadP hpproj, Measure.map_apply (hreadP.comp hpproj) (hS.prod hT)]
      exact measure_congr (hdiag.mono fun z hz => by
        have hrz : readP (pproj z) = (I.restrict (fun _ : Fin 1 => z.1), J.restrict z.2) := Prod.ext rfl (funext fun j => by
          by_cases hq : 0 < (j.1 : ℝ)
          · have hi := (posG.orderIsoOfFin rfl).apply_symm_apply ⟨j.1, Finset.mem_filter.mpr ⟨j.2, hq⟩⟩
            simp [readP, pproj, hq, show offsets ((posG.orderIsoOfFin rfl).symm _) = j.1 from congrArg Subtype.val hi]
          · simp [readP, pproj, hq, hz j.1 (le_of_not_gt hq)])
        simp [MeasureTheory.cylinder, pack, hrz])
    rw [hmapE μA hdiagA, hmapE μR hdiagR, hfinProj posG.card offsets hOffPos hOffMono hMonoEnd]
  have : IsFiniteMeasure (μA.map pack) := ⟨by rw [Measure.map_apply hpack MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hpacked := measure_eq_of_cylinder_rectangles (μA.map pack) (μR.map pack) hrect_cyl
    (by simpa using hrect_cyl Set.univ (MeasureTheory.univ_mem_measurableCylinders _) Set.univ (MeasureTheory.univ_mem_measurableCylinders _))
  have hunpack : Measurable (fun z : (Fin 1 → ℝ) × (ℚ → ℝ) => (z.1 0, z.2)) := ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hcompEq : μA = μR := by
    have hmapId (μ : Measure (ℝ × (ℚ → ℝ))) : (μ.map pack).map (fun z => (z.1 0, z.2)) = μ := by
      rw [Measure.map_map hunpack hpack]; exact Measure.map_id
    rw [← hmapId μA, ← hmapId μR, hpacked]
  have hfst : μA.fst = μx := Measure.fst_compProd μx κA
  have : IsFiniteMeasure μA := ⟨by
    have : μA Set.univ = μx Set.univ := by rw [← hfst, Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
    rw [this, Measure.map_apply (measurable_conditionedPositiveStateAt t) MeasurableSet.univ, Set.preimage_univ]; exact measure_lt_top _ _⟩
  have : IsFiniteKernel κR := ⟨1, ENNReal.one_lt_top, fun x => by
    by_cases hx : 0 < x
    · have := isProbabilityMeasure_brownianBelowConditionedLaw B hB ν x hν hx
      have hp : IsProbabilityMeasure (κR x) := by dsimp [κR]; rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx]; infer_instance
      rw [hp.measure_univ]
    · have hraw : brownianUpperConditionedRawKernel B ν hν x = 0 := by
        unfold brownianUpperConditionedRawKernel; ext s _
        rw [Kernel.withDensity_apply _ (measurable_brownianUpperConditionedRawDensity ν),
          show brownianUpperConditionedRawDensity ν x = 0 from funext fun q => by simp [brownianUpperConditionedRawDensity, hx]]; simp
      have : κR x = 0 := by rw [show κR x = _ from brownianUpperConditionedReferenceFutureKernel_apply B ν hν x, hraw]; simp
      simp [this]⟩
  have hA1 : ∀ᵐ x ∂μx, κA x = μA.condKernel x := by
    simpa [hfst] using eq_condKernel_of_measure_eq_compProd κA (by rw [hfst] : μA = μA.fst ⊗ₘ κA)
  have hR1 : ∀ᵐ x ∂μx, κR x = μA.condKernel x := by
    simpa [hfst] using eq_condKernel_of_measure_eq_compProd κR (by rw [hfst]; exact hcompEq : μA = μA.fst ⊗ₘ κR)
  filter_upwards [hA1, hR1] with x hAx hRx
  rw [hAx, hRx]

end DOZZ.Proofs
