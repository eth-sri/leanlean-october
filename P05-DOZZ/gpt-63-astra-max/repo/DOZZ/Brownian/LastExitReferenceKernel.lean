/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitAvoidanceStateLimit
public import DOZZ.Brownian.Williams.EntranceLimit
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-!
# Full-future avoidance shift for the Brownian reference law

Under the exact negative-drift Brownian law conditioned below an upper level, avoiding a lower
level is the same event as conditioning below the reduced upper level. This proves the all-path
shift identity directly from the actual infinite-survival measures, without restarting at a
random last-exit time.
-/

/-- A path lies strictly below a fixed upper level at every nonnegative time. -/
def brownianPathStrictlyBelow (x : ℝ) : Set BrownianPath :=
  {q | ∀ t : ℝ≥0, q t < x}

/-- Reflect an upper-conditioned negative-drift path to a positive path started at `x`. -/
def brownianUpperConditionedPositivePath (x : ℝ) (q : BrownianPath) : BrownianPath :=
  ⟨fun t => x - q t, continuous_const.sub q.continuous⟩

theorem measurable_brownianUpperConditionedPositivePath (x : ℝ) :
    Measurable (brownianUpperConditionedPositivePath x) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.sub (ContinuousMap.measurable_eval t)

private theorem conditionedH_pos_of_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith

/-- For the actual Brownian reference law, strict avoidance of `c` by the positive path started
at `x` has mass `a_c(x)`, and after shifting down by `c` its entire future path law is the same
upper-conditioned reference law started at `x-c`. The identity is for every measurable
nonnegative full-path test. -/
theorem brownianBelowConditionedLaw_avoidance_shift_integral
    (B : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν c x : ℝ) (hν : 0 < ν) (hc : 0 < c) (hcx : c < x)
    (F : BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in brownianPathStrictlyBelow (x - c),
        F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν x) =
      ENNReal.ofReal (lastExitAvoidanceFactor ν c x) *
        ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν (x - c) := by
  have _ := hB
  let hx : ℝ := conditionedH ν x
  let hxc : ℝ := conditionedH ν (x - c)
  have hxpos : 0 < hx := conditionedH_pos_of_pos hν (lt_trans hc hcx)
  have hxcpos : 0 < hxc := conditionedH_pos_of_pos hν (sub_pos.mpr hcx)
  have hset : MeasurableSet (brownianPathStrictlyBelow (x - c)) :=
    measurableSet_brownianPath_below _
  have hD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp
      (measurable_const.prodMk measurable_id)
  have hF' : Measurable (fun q =>
      F (brownianUpperConditionedPositivePath (x - c) q)) :=
    hF.comp (measurable_brownianUpperConditionedPositivePath _)
  have hF'' : Measurable (fun p =>
      F (brownianUpperConditionedPositivePath (x - c) (driftedBrownianPath (-ν) p))) :=
    hF'.comp hD
  have hraw (a : ℝ) : MeasurableSet
      {p : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < a} :=
    (measurableSet_brownianPath_below a).preimage hD
  have hsub : {p : BrownianPath | ∀ t : ℝ≥0,
      driftedBrownianPath (-ν) p t < x - c} ⊆
      {p : BrownianPath | ∀ t : ℝ≥0,
        driftedBrownianPath (-ν) p t < x} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    intro t
    exact (hp t).trans (by linarith)
  have hrawIntegrand :
      ({p : BrownianPath | ∀ t : ℝ≥0,
          driftedBrownianPath (-ν) p t < x}).indicator
        (fun p => (brownianPathStrictlyBelow (x - c)).indicator
          (fun q => F (brownianUpperConditionedPositivePath (x - c) q))
          (driftedBrownianPath (-ν) p)) =
      ({p : BrownianPath | ∀ t : ℝ≥0,
          driftedBrownianPath (-ν) p t < x - c}).indicator
        (fun p => F (brownianUpperConditionedPositivePath (x - c)
          (driftedBrownianPath (-ν) p))) := by
    funext p
    by_cases hp : p ∈ {p : BrownianPath | ∀ t : ℝ≥0,
        driftedBrownianPath (-ν) p t < x - c}
    · have hq : driftedBrownianPath (-ν) p ∈ brownianPathStrictlyBelow (x - c) := by
        assumption
      simp [hp, hsub hp, hq]
    · have hq : driftedBrownianPath (-ν) p ∉ brownianPathStrictlyBelow (x - c) := by
        assumption
      simp [hp, hq]
  calc
    (∫⁻ q in brownianPathStrictlyBelow (x - c),
        F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν x) =
        ∫⁻ q, (brownianPathStrictlyBelow (x - c)).indicator
        (fun q => F (brownianUpperConditionedPositivePath (x - c) q)) q ∂
          brownianBelowConditionedLaw B ν x := by
        rw [lintegral_indicator hset]
    _ = (ENNReal.ofReal hx)⁻¹ *
        ∫⁻ p in {p : BrownianPath | ∀ t : ℝ≥0,
          driftedBrownianPath (-ν) p t < x - c},
            F (brownianUpperConditionedPositivePath (x - c)
              (driftedBrownianPath (-ν) p)) ∂B := by
        rw [lintegral_brownianBelowConditionedLaw B ν x _ (hF'.indicator hset),
          ← lintegral_indicator (hraw x)]
        congr 1
        rw [hrawIntegrand, lintegral_indicator (hraw (x - c))]
    _ = (ENNReal.ofReal hx)⁻¹ *
        (ENNReal.ofReal hxc *
          ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
            brownianBelowConditionedLaw B ν (x - c)) := by
        rw [brownianPath_below_lintegral_eq_conditioned B ν (x - c)
          hν (sub_pos.mpr hcx)
          (fun q => F (brownianUpperConditionedPositivePath (x - c) q)) hF']
    _ = ENNReal.ofReal (lastExitAvoidanceFactor ν c x) *
        ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν (x - c) := by
        have hA0 : ENNReal.ofReal hxc ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr hxcpos)
        have hAtop : ENNReal.ofReal hxc ≠ ∞ := ENNReal.ofReal_ne_top
        simp [lastExitAvoidanceFactor, hx, hxc, hcx]
        calc
          (ENNReal.ofReal hx)⁻¹ *
              (ENNReal.ofReal hxc *
                ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
                  brownianBelowConditionedLaw B ν (x - c)) =
            ((ENNReal.ofReal hx)⁻¹ * ENNReal.ofReal hxc) *
                ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
                  brownianBelowConditionedLaw B ν (x - c) := by ac_rfl
          _ = ENNReal.ofReal (hxc / hx) *
                ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
                  brownianBelowConditionedLaw B ν (x - c) := by
            conv_lhs => arg 1; arg 1; equals ENNReal.ofReal (hxc / hx) * (ENNReal.ofReal hxc)⁻¹ =>
              symm
              rw [ENNReal.ofReal_div_of_pos hxpos, div_eq_mul_inv]
              have ha0 : ENNReal.ofReal hxc ≠ 0 :=
                ne_of_gt (ENNReal.ofReal_pos.mpr hxcpos)
              have hatop : ENNReal.ofReal hxc ≠ ∞ := ENNReal.ofReal_ne_top
              calc
                (ENNReal.ofReal hxc * (ENNReal.ofReal hx)⁻¹) *
                    (ENNReal.ofReal hxc)⁻¹ =
                  (ENNReal.ofReal hx)⁻¹ *
                    (ENNReal.ofReal hxc * (ENNReal.ofReal hxc)⁻¹) := by ac_rfl
                _ = (ENNReal.ofReal hx)⁻¹ := by
                  rw [ENNReal.mul_inv_cancel ha0 hatop, mul_one]
            congr 1
            calc
              (ENNReal.ofReal (hxc / hx) * (ENNReal.ofReal hxc)⁻¹) *
                  ENNReal.ofReal hxc =
                ENNReal.ofReal (hxc / hx) *
                  ((ENNReal.ofReal hxc)⁻¹ * ENNReal.ofReal hxc) := by ac_rfl
              _ = ENNReal.ofReal (hxc / hx) := by
                rw [ENNReal.inv_mul_cancel hA0 hAtop, mul_one]

/-!
# Brownian reference kernel for the conditioned future

For a positive starting state, the Brownian path conditioned to stay below that state gives the
same positive Doob transition chain as the deterministic-time future of the entrance process.
This module packages the reference construction as a kernel, so finite-cylinder identities can
be transferred to the conditional future kernel.
-/

/-- Rational evaluations of the positive path obtained by reflecting a drifted Brownian path
below its starting state. Nonpositive coordinates are assigned the initial state. -/
def brownianUpperConditionedPositiveRationalEvals (x : ℝ) (q : BrownianPath) : ℚ → ℝ :=
  fun r => brownianUpperConditionedPositivePath x q
    ⟨max (r : ℝ) 0, le_max_right _ _⟩

theorem measurable_brownianUpperConditionedPositiveRationalEvals :
    Measurable (fun z : ℝ × BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro r
  change Measurable (fun z : ℝ × BrownianPath =>
    z.1 - z.2 ⟨max r 0, le_max_right _ _⟩)
  fun_prop

theorem measurable_conditionedH_ref (ν : ℝ) : Measurable (conditionedH ν) := by
  unfold conditionedH
  split_ifs <;> fun_prop

/-- The joint raw-path density defining the upper-conditioned Brownian reference law. -/
def brownianUpperConditionedRawDensity (ν : ℝ) (x : ℝ)
    (q : BrownianPath) : ℝ≥0∞ :=
  if _hx : 0 < x then
    (ENNReal.ofReal (conditionedH ν x))⁻¹ *
      ({q : BrownianPath | ∀ s : ℝ≥0,
        driftedBrownianPath (-ν) q s < x}.indicator (fun _ => 1) q)
  else 0

private theorem conditionedH_pos_ref {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith

theorem measurable_brownianUpperConditionedRawDensity (ν : ℝ) :
    Measurable (Function.uncurry (brownianUpperConditionedRawDensity ν)) := by
  let D : ℝ × BrownianPath → ℝ × BrownianPath := fun z =>
    (z.1, driftedBrownianPath (-ν) z.2)
  have hD : Measurable D := by
    exact measurable_fst.prodMk
      (continuous_driftedBrownianPath.measurable.comp
        ((measurable_const).prodMk measurable_snd))
  have hsurv : MeasurableSet {z : ℝ × BrownianPath |
      ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1} := by
    let H : Set (ℝ × BrownianPath) := {z | ∃ s : ℝ≥0, z.1 ≤ z.2 s}
    have hh : MeasurableSet (D ⁻¹' H) := by
      exact measurableSet_brownianPath_joint_hit.preimage hD
    have heq : {z : ℝ × BrownianPath |
        ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1} =
        (D ⁻¹' H)ᶜ := by
      ext z
      simp [D, H, not_le]
    exact heq ▸ MeasurableSet.compl hh
  have hweight : Measurable (fun z : ℝ × BrownianPath =>
      if 0 < z.1 then (ENNReal.ofReal (conditionedH ν z.1))⁻¹ else 0) := by
    have hm : Measurable (fun z : ℝ × BrownianPath =>
        (ENNReal.ofReal (conditionedH ν z.1))⁻¹) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_conditionedH_ref ν).comp measurable_fst)).inv
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) hm
      measurable_const
  let w : ℝ × BrownianPath → ℝ≥0∞ := fun z =>
    if 0 < z.1 then (ENNReal.ofReal (conditionedH ν z.1))⁻¹ else 0
  let S : Set (ℝ × BrownianPath) :=
    {z | ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1}
  conv => rhs; equals fun z => w z * S.indicator (fun _ => 1) z =>
    funext z
    change (if hx : 0 < z.1 then
      (ENNReal.ofReal (conditionedH ν z.1))⁻¹ *
        {q : BrownianPath | ∀ s : ℝ≥0,
          driftedBrownianPath (-ν) q s < z.1}.indicator (fun _ => 1) z.2
      else 0) = _
    by_cases hx : 0 < z.1
    · have hI : {q : BrownianPath | ∀ s : ℝ≥0,
          driftedBrownianPath (-ν) q s < z.1}.indicator
            (fun _ => (1 : ℝ≥0∞)) z.2 =
          S.indicator (fun _ => 1) z := by
        by_cases hq : ∀ s : ℝ≥0, driftedBrownianPath (-ν) z.2 s < z.1
        · have hqPath : z.2 ∈ {q : BrownianPath | ∀ s : ℝ≥0,
              driftedBrownianPath (-ν) q s < z.1} := hq
          have hqPair : z ∈ S := by assumption
          rfl
        · have hqPath : z.2 ∉ {q : BrownianPath | ∀ s : ℝ≥0,
              driftedBrownianPath (-ν) q s < z.1} := hq
          have hqPair : z ∉ S := by assumption
          rfl
      grind
    · simp [w, S, hx]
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
  apply Kernel.IsSFiniteKernel.withDensity
  intro x q
  unfold brownianUpperConditionedRawDensity
  split_ifs with hx
  · have hweight :=
      ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (conditionedH_pos_ref hν hx))
    have hindicator : {q : BrownianPath | ∀ s : ℝ≥0,
        driftedBrownianPath (-ν) q s < x}.indicator (fun _ => (1 : ℝ≥0∞)) q ≤ 1 := by
      by_cases hq : q ∈ {q : BrownianPath | ∀ s : ℝ≥0,
          driftedBrownianPath (-ν) q s < x}
      · simp [Set.indicator_of_mem hq]
      · simp [Set.indicator_of_notMem hq]
    apply ne_of_lt
    refine lt_of_le_of_lt (b := (ENNReal.ofReal (conditionedH ν x))⁻¹ * 1) ?_ ?_
    · gcongr
    refine lt_of_eq_of_lt ?_ hweight
    simp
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

theorem brownianUpperConditionedRawPairKernel_apply
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) (x : ℝ) :
    brownianUpperConditionedRawPairKernel B ν hν x =
      (Measure.dirac x).prod (brownianUpperConditionedRawKernel B ν hν x) := by
  rw [brownianUpperConditionedRawPairKernel,
    Kernel.comp_deterministic_eq_comap _ (by fun_prop)]
  simp [Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.id_apply]

/-- Conditional future kernel obtained by the actual Brownian upper-conditioning construction. -/
theorem measurable_brownianUpperConditionedReferenceFutureMap (ν : ℝ) :
    Measurable (fun z : ℝ × BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals z.1
        (driftedBrownianPath (-ν) z.2)) := measurable_brownianUpperConditionedPositiveRationalEvals.comp
    (measurable_fst.prodMk
      (continuous_driftedBrownianPath.measurable.comp
        ((measurable_const).prodMk measurable_snd)))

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

theorem brownianUpperConditionedReferenceFutureKernel_apply
    (B : Measure BrownianPath) [SFinite B] (ν : ℝ) (hν : 0 < ν) (x : ℝ) :
    brownianUpperConditionedReferenceFutureKernel B ν hν x =
      (brownianUpperConditionedRawKernel B ν hν x).map
        (fun q => brownianUpperConditionedPositiveRationalEvals x
          (driftedBrownianPath (-ν) q)) := by
  rw [brownianUpperConditionedReferenceFutureKernel, Kernel.deterministic_comp_eq_map, Kernel.map_apply _
        (measurable_brownianUpperConditionedReferenceFutureMap ν),
    brownianUpperConditionedRawPairKernel_apply, Measure.dirac_prod, Measure.map_map
      (measurable_brownianUpperConditionedReferenceFutureMap ν)
      measurable_prodMk_left]
  congr 1

theorem brownianUpperConditionedReferenceFutureKernel_apply_conditioned
    (B : Measure BrownianPath) [SFinite B]
    (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) :
    brownianUpperConditionedReferenceFutureKernel B ν hν x =
    (brownianBelowConditionedLaw B ν x).map
        (fun q => brownianUpperConditionedPositiveRationalEvals x q) := by
  have brownianUpperConditionedRawKernel_map_drifted :
      (brownianUpperConditionedRawKernel B ν hν x).map
        (driftedBrownianPath (-ν)) = brownianBelowConditionedLaw B ν x := by
    let E := {q | ∀ s : ℝ≥0, driftedBrownianPath (-ν) q s < x}
    have hE : MeasurableSet E := by
      have hmD :=
        continuous_driftedBrownianPath.measurable.comp
          ((measurable_const (a := -ν)).prodMk measurable_id)
      exact (measurableSet_brownianPath_below x).preimage hmD
    have hmD : Measurable (driftedBrownianPath (-ν)) :=
      continuous_driftedBrownianPath.measurable.comp
        ((measurable_const).prodMk measurable_id)
    conv_lhs => arg 2; equals (ENNReal.ofReal (conditionedH ν x))⁻¹ • B.restrict E =>
      rw [brownianUpperConditionedRawKernel,
        Kernel.withDensity_apply _ (measurable_brownianUpperConditionedRawDensity ν)]
      rw [show brownianUpperConditionedRawDensity ν x =
          E.indicator (fun _ => (ENNReal.ofReal (conditionedH ν x))⁻¹) by
        funext q
        by_cases hq : q ∈ E
        · simp [brownianUpperConditionedRawDensity, E, hx, hq]
        · simp [brownianUpperConditionedRawDensity, E, hx, hq],
        withDensity_indicator hE, withDensity_const]
      simp [Kernel.const_apply]
    rw [brownianBelowConditionedLaw, Measure.map_smul _ hmD.aemeasurable]
  have hEval : Measurable (brownianUpperConditionedPositiveRationalEvals x) :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp
      (measurable_const.prodMk measurable_id)
  have hD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp
      ((measurable_const).prodMk measurable_id)
  have hcomp : (fun q =>
      brownianUpperConditionedPositiveRationalEvals x (driftedBrownianPath (-ν) q)) =
      (brownianUpperConditionedPositiveRationalEvals x) ∘
        driftedBrownianPath (-ν) := rfl
  rw [brownianUpperConditionedReferenceFutureKernel_apply,
    hcomp, ← Measure.map_map hEval hD,
    brownianUpperConditionedRawKernel_map_drifted]

/-- Translating every absolute observation time and the initial clock by the same amount leaves
the positive Doob transition-chain density unchanged. -/
theorem conditionedPositiveTimeChainDensity_translate
    (ν d s : ℝ) {n : ℕ} (x : ℝ) (offsets values : Fin n → ℝ) :
    conditionedPositiveTimeChainDensity ν (d + s) x
        (List.ofFn (d + offsets ·)) (List.ofFn values) =
      conditionedPositiveTimeChainDensity ν s x
        (List.ofFn offsets) (List.ofFn values) := by
  induction n generalizing s x with
  | zero => simp [conditionedPositiveTimeChainDensity]
  | succ n ih =>
      simp only [List.ofFn_succ, conditionedPositiveTimeChainDensity]
      simp_all

/-- The explicit finite Brownian Doob density is the real transition chain converted to an
`ENNReal` density on a cumulative elapsed schedule. -/
theorem brownianDoobFinitePDF_eq_chain_from_elapsed
    (ν t x : ℝ) (hν : 0 < ν) (n : ℕ) (ds : Fin n → ℝ≥0)
    (hds : ∀ i, 0 < ds i) (y : Fin n → ℝ) :
    ENNReal.ofReal (conditionedPositiveTimeChainDensity ν t x
      (List.ofFn fun i => t + brownianFirstHitTimes n ds i)
      (List.ofFn y)) = brownianDoobFinitePDF ν n ds x y := by
  induction n generalizing t x with
  | zero => simp [conditionedPositiveTimeChainDensity, brownianDoobFinitePDF]
  | succ n ih =>
      have conditionedPositiveTransitionDensity_nonneg_ref :
          0 ≤ conditionedPositiveTransitionDensity ν (ds 0 : ℝ) x (y 0) := by
        have ht : 0 < (ds 0 : ℝ) := by exact_mod_cast hds 0
        by_cases hx : 0 < x
        · exact conditionedPositiveTransitionDensity_nonneg hν.le ht hx (y 0)
        · simp [conditionedPositiveTransitionDensity, hν.le, ht, not_lt.mpr (le_of_not_gt hx)]
      simp [List.ofFn_succ, brownianFirstHitTimes, Fin.cons_zero, Fin.cons_succ, NNReal.coe_add,
        conditionedPositiveTimeChainDensity, add_sub_cancel_left]
      rw [ENNReal.ofReal_mul
        (conditionedPositiveTransitionDensity_nonneg_ref)]
      change _ * ENNReal.ofReal (conditionedPositiveTimeChainDensity ν
        (t + ds 0) (y 0)
        (List.ofFn fun i => t + (ds 0 +
          brownianFirstHitTimes n (Fin.tail ds) i))
        (List.ofFn (Fin.tail y))) = _
      simp_rw [← add_assoc]
      rw [ih (t + (ds 0 : ℝ)) (y 0) (Fin.tail ds)
        (fun i => hds i.succ) (Fin.tail y)]
      rfl

/-- Every strictly ordered positive rational projection of the Brownian reference future has the
same finite Doob density as the deterministic-time conditioned future kernel. -/
theorem brownianUpperConditionedReferenceFutureKernel_finite_projection
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν t x : ℝ) (hν : 0 < ν) (ht : 0 < t) (hx : 0 < x)
    (n : ℕ) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    (brownianUpperConditionedReferenceFutureKernel B ν hν x).map
        (fun y i => y (offsets i)) A =
      ((Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
        (fun z y => conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
          (fun _ => z) y)) x A := by
  have _ := ht
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i : ℝ)
  have hts0 : ∀ i, 0 < ts i := by
    intro i
    exact Real.toNNReal_pos.mpr (hoff i)
  have htsmono : StrictMono ts := by
    intro i j hij
    rw [← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (hoff i).le,
      Real.coe_toNNReal _ (hoff j).le]
    exact_mod_cast hmono hij
  let ds := brownianFirstHitElapsed n ts
  have hds : ∀ i, 0 < ds i := by
    intro i
    exact brownianFirstHitElapsed_pos n ts hts0 htsmono i
  have htimes : brownianFirstHitTimes n ds = ts := by
    cases n with
    | zero => funext i; exact Fin.elim0 i
    | succ m => exact brownianFirstHitTimes_elapsed m ts htsmono.monotone
  have hEval : Measurable (brownianUpperConditionedPositiveRationalEvals x) := measurable_brownianUpperConditionedPositiveRationalEvals.comp
    (measurable_const.prodMk measurable_id)
  have hproject : Measurable (fun y : ℚ → ℝ => fun i => y (offsets i)) := by
    fun_prop
  have htimesMap : (fun q : BrownianPath => fun i => x - q (ts i)) =
      (fun q => fun i => x - q (brownianFirstHitTimes n ds i)) := by
    funext q i
    rw [htimes]
  have hcompose : (fun y => fun i => y (offsets i)) ∘
      (brownianUpperConditionedPositiveRationalEvals x) =
        (fun q i => x - q (ts i)) := by
    funext q i
    have htime :
        (⟨max (offsets i) 0, le_max_right _ _⟩ : ℝ≥0) = ts i := by
      apply Subtype.ext
      simp [ts, max_eq_left (hoff i).le,
        Real.coe_toNNReal (offsets i : ℝ) (hoff i).le]
    simp [brownianUpperConditionedPositiveRationalEvals,
      brownianUpperConditionedPositivePath, htime]
  have hdens : ∀ y : Fin n → ℝ,
      brownianDoobFinitePDF ν n ds x y =
        conditionedPositiveFutureVectorDensity ν
          (fun _ : Fin 1 => t) (fun i => t + offsets i)
          (fun _ => x) y := by
    intro y
    have hchain := brownianDoobFinitePDF_eq_chain_from_elapsed ν 0 x hν n ds hds y
    have hleft : (List.ofFn fun i : Fin n => (0 : ℝ) +
        (brownianFirstHitTimes n ds i : ℝ)) =
        List.ofFn (fun i => (offsets i : ℝ)) := by
      congr 1
      funext i
      simpa using congrFun (by
        funext i
        have := congrFun htimes i
        simpa [ts, Real.coe_toNNReal (offsets i : ℝ) (hoff i).le] using
          congrArg (fun z : ℝ≥0 => (z : ℝ)) this) i
    rw [hleft] at hchain
    change _ =
      ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν t x
        (List.ofFn fun i => t + offsets i) (List.ofFn y)))
    refine Eq.trans hchain.symm ?_
    rw [← conditionedPositiveTimeChainDensity_translate ν t 0 x
      _ y]
    simp
  have hinput : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      ((fun _ : Fin 1 => z.1), z.2)) := by
    apply Measurable.prodMk
    · fun_prop
    · exact measurable_snd
  have hmeasDensity : Measurable (fun z : ℝ × (Fin n → ℝ) =>
      conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
        (fun _ => z.1) z.2) := (measurable_conditionedPositiveFutureVectorDensity ν
    (fun _ => t) _).comp hinput
  rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx]
  rw [Measure.map_map hproject hEval]
  rw [hcompose]
  rw [htimesMap, brownianBelowConditionedLaw_finite_positive_density_map B hB ν x hν hx
    n ds hds]
  rw [Kernel.withDensity_apply _ hmeasDensity x, Kernel.const_apply, show volume.withDensity (brownianDoobFinitePDF ν n ds x) =
      volume.withDensity (conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ)) (fun _ => x)) by
    congr 1
    funext y
    exact hdens y]

/-- The conditioned entrance state is strictly positive almost surely at every positive
deterministic time. -/
theorem conditionedPositiveStateAt_pos_ae
    {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ p ∂P, 0 < conditionedPositiveStateAt t p := by
  have hfd := negativeConditionedLaw_positiveFDD hP 1 (by norm_num)
    (fun _ => t) (fun _ => ht) (by
      intro i j hij
      fin_cases i
      fin_cases j
      exact False.elim (by simp at hij))
  let f : (Fin 1 → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (max 0
    (conditionedPositiveFDDDensity ν [t] [z 0]))
  have heval : Measurable (fun z : Fin 1 → ℝ => z 0) := measurable_pi_apply 0
  have hnull : (P.map (conditionedPositiveStateAt t)) {x : ℝ | x ≤ 0} = 0 := by
    conv_lhs => arg 1; equals (volume.withDensity f).map (· 0) =>
      refine Eq.trans ?_ (congrArg (fun μ : Measure (Fin 1 → ℝ) => μ.map (· 0)) (by assumption))
      rw [Measure.map_map heval (by
        apply measurable_pi_iff.mpr
        intro i
        exact (ContinuousMap.measurable_eval t).neg)]
      congr 1
    refine Eq.trans (Measure.map_apply heval (measurableSet_le measurable_id measurable_const)) ?_
    conv_lhs => rhs; equals {z : Fin 1 → ℝ | z 0 ≤ 0} => ext z; rfl
    rw [withDensity_apply f
      (measurableSet_le (measurable_pi_apply 0) measurable_const)]
    apply setLIntegral_eq_zero
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
    intro z hz
    simp [f, conditionedPositiveFDDDensity, conditionedPositiveEntranceDensity,
      hP.1, ht, not_lt.mpr hz]
  exact (ae_map_iff
    (measurable_conditionedPositiveStateAt t).aemeasurable
   
    (measurableSet_lt measurable_const measurable_id)).1 (by
      rw [ae_iff]
      simpa [not_lt] using hnull)

/-- The joint endpoint/future law built from the abstract conditional kernel and from the actual
Brownian upper-conditioned reference kernel agree after every finite strictly ordered positive
rational projection. -/
theorem conditionedPositiveFutureKernel_reference_finite_compProd
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < t) (hν : 0 < ν)
    (n : ℕ) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (hMonoEndpoint : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal))) :
    let project : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
    let pairProject : (ℝ × (ℚ → ℝ)) → (ℝ × (Fin n → ℝ)) :=
      fun z => (z.1, project z.2)
    (((P.map (conditionedPositiveStateAt t)) ⊗ₘ conditionedPositiveFutureKernel t P).map
      pairProject) =
    (((P.map (conditionedPositiveStateAt t)) ⊗ₘ
      brownianUpperConditionedReferenceFutureKernel B ν hν).map pairProject) := by
  classical
  let project : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
  let pairProject : (ℝ × (ℚ → ℝ)) → (ℝ × (Fin n → ℝ)) :=
    fun z => (z.1, project z.2)
  let μx := P.map (conditionedPositiveStateAt t)
  let κA := conditionedPositiveFutureKernel t P
  let κR := brownianUpperConditionedReferenceFutureKernel B ν hν
  have : IsSFiniteKernel κA := by dsimp [κA]; infer_instance
  have : IsSFiniteKernel κR := by dsimp [κR]; infer_instance
  let κD :=
    (Kernel.const ℝ volume).withDensity
      (fun x y => conditionedPositiveFutureVectorDensity ν
        (fun _ : Fin 1 => t) (fun i => t + offsets i)
        (fun _ => x) y)
  have hproject : Measurable project := by
    fun_prop
  have hpairProject : Measurable pairProject :=
    measurable_fst.prodMk (hproject.comp measurable_snd)
  have hrect : ∀ D, MeasurableSet D → ∀ C, MeasurableSet C →
      ((μx ⊗ₘ κA).map pairProject) (D ×ˢ C) =
        ((μx ⊗ₘ κR).map pairProject) (D ×ˢ C) := by
    intro D hD C hC
    have hpre : pairProject ⁻¹' (D ×ˢ C) = D ×ˢ (project ⁻¹' C) := by
      ext z
      simp [pairProject]
    have hright : ((μx ⊗ₘ κR).map pairProject) (D ×ˢ C) =
        ∫⁻ x in D, κR.map project x C ∂μx := by
      rw [Measure.map_apply hpairProject (MeasurableSet.prod hD hC), hpre,
        Measure.compProd_apply_prod hD (hC.preimage hproject)]
      apply setLIntegral_congr_fun hD
      intro x hx
      change κR x _ = κR.map project x C
      rw [Kernel.map_apply' _ hproject x hC]
    have hReference (x : ℝ) (hx : 0 < x) :
        κR.map project x C = κD x C := by
      rw [Kernel.map_apply _ hproject x]
      simpa [κD, project] using
        (brownianUpperConditionedReferenceFutureKernel_finite_projection
      B hB ν t x hν ht hx n offsets hoff hmono C hC)
    have hkernelAE : ∀ᵐ x ∂μx, κA.map project x C = κR.map project x C := by
      filter_upwards [(conditionedPositiveFutureKernel_finite_projection_eq_density
        (hP := hP) t ht n offsets hoff hMonoEndpoint C hC), ((ae_map_iff
        (measurable_conditionedPositiveStateAt t).aemeasurable
       
        (measurableSet_lt measurable_const measurable_id)).2
        (conditionedPositiveStateAt_pos_ae hP t ht))] with x hA hx
      rw [hA, hReference x hx]
    refine Eq.trans ?_ ((setLIntegral_congr_fun_ae hD
      (hkernelAE.mono fun _ h _ => h)).trans hright.symm)
    rw [Measure.map_apply hpairProject (MeasurableSet.prod hD hC), hpre,
      Measure.compProd_apply_prod hD (hC.preimage hproject)]
    apply setLIntegral_congr_fun hD
    intro x hx
    change κA x _ = κA.map project x C
    rw [Kernel.map_apply' _ hproject x hC]
  have heq := measure_eq_of_prod_rectangles
    ((μx ⊗ₘ κA).map pairProject) ((μx ⊗ₘ κR).map pairProject) (by finiteness) hrect (by
      simpa using hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)
  assumption

theorem brownianBelowConditionedLaw_eval_zero_ae
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν x : ℝ) (hν : 0 < ν) (hx : 0 < x) :
    ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q 0 = 0 := by
  let drift := driftedBrownianPath (-ν)
  let S : Set BrownianPath := {p | ∀ t : ℝ≥0, drift p t < x}
  have hdrift : Measurable drift :=
    continuous_driftedBrownianPath.measurable.comp
      ((measurable_const).prodMk measurable_id)
  have hS := (measurableSet_brownianPath_below x).preimage hdrift
  have hzeroMap : ∀ᵐ q ∂(B.restrict S).map drift, q 0 = 0 := by
    rw [ae_map_iff hdrift.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [(by
      apply (ae_restrict_iff' hS).2
      filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
      intro _
      exact hp)] with p hp
    simp [drift, driftedBrownianPath, hp]
  have hH : 0 < conditionedH ν x := conditionedH_pos_ref hν hx
  have hden : ENNReal.ofReal (conditionedH ν x) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hH)
  have hcoef : (ENNReal.ofReal (conditionedH ν x))⁻¹ ≠ 0 := by
    simp
  rwa [brownianBelowConditionedLaw, MeasureTheory.Measure.ae_ennreal_smul_measure_iff hcoef]

/-- The reference and abstract conditioned futures have the same full endpoint/future law.
Finite positive-time projections agree by the explicit density calculation; the rational
cylinder pi-system then gives equality on the entire future sequence. Nonpositive coordinates are
read from the endpoint, as both path constructions require. -/
theorem conditionedPositiveFutureKernel_reference_compProd
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < t) (hν : 0 < ν) :
    (P.map (conditionedPositiveStateAt t)) ⊗ₘ conditionedPositiveFutureKernel t P =
      (P.map (conditionedPositiveStateAt t)) ⊗ₘ
        brownianUpperConditionedReferenceFutureKernel B ν hν := by
  classical
  let μA : Measure (ℝ × (ℚ → ℝ)) :=
    (P.map (conditionedPositiveStateAt t)) ⊗ₘ conditionedPositiveFutureKernel t P
  let μR : Measure (ℝ × (ℚ → ℝ)) :=
    (P.map (conditionedPositiveStateAt t)) ⊗ₘ
      brownianUpperConditionedReferenceFutureKernel B ν hν
  have hdiagSet : MeasurableSet {z : ℝ × (ℚ → ℝ) |
      ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1} := by
    have hcoord (q : ℚ) : MeasurableSet
        {z : ℝ × (ℚ → ℝ) | (q : ℝ) > 0 ∨ z.2 q = z.1} := by
      by_cases hq : 0 < (q : ℝ)
      · simp [hq]
      · have heq : MeasurableSet {z : ℝ × (ℚ → ℝ) | z.2 q = z.1} :=
          measurableSet_eq_fun ((measurable_pi_apply q).comp measurable_snd) measurable_fst
        simpa [hq] using heq
    have hset : {z : ℝ × (ℚ → ℝ) | ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1} =
        ⋂ q : ℚ, {z : ℝ × (ℚ → ℝ) | (q : ℝ) > 0 ∨ z.2 q = z.1} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · grind
      · grind
    exact hset ▸ MeasurableSet.iInter hcoord
  have hdiagA : ∀ᵐ z ∂μA, ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1 := by
    unfold μA
    rw [conditionedPositiveFutureKernel_compProd]
    rw [ae_map_iff
      ((measurable_conditionedPositiveStateAt t).prodMk
        (measurable_conditionedPositiveFutureRationalEvals t)).aemeasurable hdiagSet]
    filter_upwards with p
    intro q hq
    let s : ℝ≥0 := ⟨max q 0, le_max_right _ _⟩
    have hs : s = 0 := by
      apply Subtype.ext
      simp [s, max_eq_right hq]
    simp [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath,
      conditionedPositiveStateAt, s, hs]
  have hstatePos : ∀ᵐ x ∂P.map (conditionedPositiveStateAt t), 0 < x :=
    (ae_map_iff
      (measurable_conditionedPositiveStateAt t).aemeasurable
     
      (measurableSet_lt measurable_const measurable_id)).2
      (conditionedPositiveStateAt_pos_ae hP t ht)
  have hdiagR : ∀ᵐ z ∂μR, ∀ q : ℚ, (q : ℝ) ≤ 0 → z.2 q = z.1 := by
    apply Measure.ae_compProd_of_ae_ae hdiagSet
    filter_upwards [hstatePos] with x hx
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx]
    have hseqSet : MeasurableSet {y : ℚ → ℝ |
        ∀ q : ℚ, (q : ℝ) ≤ 0 → y q = x} := by
      have hcoord (q : ℚ) : MeasurableSet
          {y : ℚ → ℝ | (q : ℝ) > 0 ∨ y q = x} := by
        by_cases hq : 0 < (q : ℝ)
        · simp [hq]
        · simpa [hq] using measurableSet_eq_fun (measurable_pi_apply q) measurable_const
      have hset : {y : ℚ → ℝ | ∀ q : ℚ, (q : ℝ) ≤ 0 → y q = x} =
          ⋂ q : ℚ, {y : ℚ → ℝ | (q : ℝ) > 0 ∨ y q = x} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · grind
        · grind
      exact hset ▸ MeasurableSet.iInter hcoord
    apply (ae_map_iff
      (measurable_brownianUpperConditionedPositiveRationalEvals.comp
        (measurable_const.prodMk measurable_id)).aemeasurable
      hseqSet).2
    filter_upwards [brownianBelowConditionedLaw_eval_zero_ae B hB ν x hν hx]
      with p hp
    intro q hq
    let s : ℝ≥0 := ⟨max q 0, le_max_right _ _⟩
    have hs : s = 0 := by
      apply Subtype.ext
      simp [s, max_eq_right hq]
    simp [brownianUpperConditionedPositiveRationalEvals,
      brownianUpperConditionedPositivePath, s, hs, hp]
  let pack : ℝ × (ℚ → ℝ) → (Fin 1 → ℝ) × (ℚ → ℝ) :=
    fun z => (fun _ => z.1, z.2)
  have hpack : Measurable pack := by
    fun_prop
  let μAp : Measure ((Fin 1 → ℝ) × (ℚ → ℝ)) := μA.map pack
  let μRp : Measure ((Fin 1 → ℝ) × (ℚ → ℝ)) := μR.map pack
  have hrect : ∀ s ∈ MeasureTheory.measurableCylinders _,
      ∀ u ∈ MeasureTheory.measurableCylinders _,
        μAp (s ×ˢ u) = μRp (s ×ˢ u) := by
    intro s hs u hu
    obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
    obtain ⟨J, T, hT, rfl⟩ := (MeasureTheory.mem_measurableCylinders u).mp hu
    let positiveGrid : Finset ℚ := J.filter fun q => 0 < (q : ℝ)
    let n := positiveGrid.card
    let offsets : Fin n → ℚ := fun i => (positiveGrid.orderIsoOfFin rfl i).val
    have hOffsetsPos : ∀ i, 0 < (offsets i : ℝ) := by
      intro i
      exact (Finset.mem_filter.mp (positiveGrid.orderIsoOfFin rfl i).2).2
    have hOffsetsMono : StrictMono offsets := by
      intro i j hij
      simpa [offsets] using (positiveGrid.orderIsoOfFin rfl).strictMono hij
    let futureTimes : Fin n → ℝ≥0 := fun i => t + (offsets i : ℝ).toNNReal
    have hFutureMono : StrictMono futureTimes := by
      intro i j hij
      have hq := hOffsetsMono hij
      have hqNN : (offsets i : ℝ).toNNReal < (offsets j : ℝ).toNNReal := by
        apply NNReal.coe_lt_coe.mp
        rw [Real.coe_toNNReal _ (hOffsetsPos i).le,
          Real.coe_toNNReal _ (hOffsetsPos j).le]
        exact_mod_cast hq
      simpa [futureTimes] using add_lt_add_left hqNN t
    have hOneMono : StrictMono (fun _ : Fin 1 => t) := by
      intro i j hij
      fin_cases i
      fin_cases j
      omega
    have hMonoEndpoint : StrictMono (Fin.append (fun _ : Fin 1 => t) futureTimes) :=
      strictMono_finAppend_of_cross _ futureTimes hOneMono hFutureMono
        (fun _ j => by
          have hq : 0 < (offsets j : ℝ).toNNReal := by
            apply NNReal.coe_pos.mp
            simpa using hOffsetsPos j
          grind)
    let futureProject : (ℚ → ℝ) → Fin n → ℝ := fun y i => y (offsets i)
    let pairProject : ℝ × (ℚ → ℝ) → ℝ × (Fin n → ℝ) :=
      fun z => (z.1, futureProject z.2)
    have hFutureProject : Measurable futureProject := by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_pi_apply _
    have hPairProject : Measurable pairProject :=
      measurable_fst.prodMk (hFutureProject.comp measurable_snd)
    let readPair : (ℝ × (Fin n → ℝ)) → ( (∀ i : I, ℝ) × (∀ j : J, ℝ)) :=
      fun z => (fun _ => z.1, fun j =>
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
        (I.restrict (fun _ => z.1), J.restrict z.2) := by
      filter_upwards [hdiagA] with z hz
      apply Prod.ext
      · funext i
        rfl
      · funext j
        by_cases hq : 0 < (j.1 : ℝ)
        · have hjGrid : j.1 ∈ positiveGrid :=
            Finset.mem_filter.mpr ⟨j.2, hq⟩
          let i : Fin n := (positiveGrid.orderIsoOfFin rfl).symm ⟨j.1, hjGrid⟩
          have hi : positiveGrid.orderIsoOfFin rfl i = ⟨j.1, hjGrid⟩ :=
            (positiveGrid.orderIsoOfFin rfl).apply_symm_apply ⟨j.1, hjGrid⟩
          have hoff : offsets i = j.1 := congrArg Subtype.val hi
          simp [readPair, pairProject, futureProject, hq, i, hoff]
        · have hq' : (j.1 : ℝ) ≤ 0 := le_of_not_gt hq
          have hdiag := hz _ hq'
          simp [readPair, pairProject, hq, hdiag]
    have hReadR : ∀ᵐ z ∂μR, readPair (pairProject z) =
        (I.restrict (fun _ => z.1), J.restrict z.2) := by
      filter_upwards [hdiagR] with z hz
      apply Prod.ext
      · funext i
        rfl
      · funext j
        by_cases hq : 0 < (j.1 : ℝ)
        · have hjGrid : j.1 ∈ positiveGrid :=
            Finset.mem_filter.mpr ⟨j.2, hq⟩
          let i : Fin n := (positiveGrid.orderIsoOfFin rfl).symm ⟨j.1, hjGrid⟩
          have hi : positiveGrid.orderIsoOfFin rfl i = ⟨j.1, hjGrid⟩ :=
            (positiveGrid.orderIsoOfFin rfl).apply_symm_apply ⟨j.1, hjGrid⟩
          have hoff : offsets i = j.1 := congrArg Subtype.val hi
          simp [readPair, pairProject, futureProject, hq, i, hoff]
        · have hq' : (j.1 : ℝ) ≤ 0 := le_of_not_gt hq
          have hdiag := hz _ hq'
          simp [readPair, pairProject, hq, hdiag]
    conv_lhs => equals ((μA.map pairProject).map readPair) (S ×ˢ T) =>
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
      simp [MeasureTheory.cylinder, pack, hz]
    conv_rhs => equals ((μR.map pairProject).map readPair) (S ×ˢ T) =>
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
      simp [MeasureTheory.cylinder, pack, hz]
    rw [show μA.map pairProject = μR.map pairProject by
      simpa [μA, μR, pairProject, futureProject] using
        (conditionedPositiveFutureKernel_reference_finite_compProd
          (hP := hP) B hB t ht hν n offsets hOffsetsPos hOffsetsMono hMonoEndpoint)]
  have htotal := hrect Set.univ
    (MeasureTheory.univ_mem_measurableCylinders _) Set.univ
    (MeasureTheory.univ_mem_measurableCylinders _)
  have hfinite : μAp Set.univ < ∞ := by
    rw [Measure.map_apply hpack MeasurableSet.univ]
    exact measure_lt_top _ _
  let : IsFiniteMeasure μAp := ⟨hfinite⟩
  have hpacked := measure_eq_of_cylinder_rectangles μAp μRp hrect (by simpa using htotal)
  let unpack : (Fin 1 → ℝ) × (ℚ → ℝ) → ℝ × (ℚ → ℝ) :=
    fun z => (z.1 0, z.2)
  have hunpack : Measurable unpack :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  have hpackUnpack : unpack ∘ pack = id := by
    funext z
    ext <;> rfl
  have hright : μR = μRp.map unpack := by
    rw [Measure.map_map hunpack hpack]
    rw [hpackUnpack, Measure.map_id]
  change μA = μR
  trans μAp.map unpack
  · rw [Measure.map_map hunpack hpack]
    rw [hpackUnpack, Measure.map_id]
  rw [hright, hpacked]

/-- The actual conditional future kernel is the Brownian reference kernel at almost every state
of the entrance process. The joint-law identity above and uniqueness of disintegrations upgrade
the cylinder calculation to equality of the complete rational-path kernels. -/
theorem conditionedPositiveFutureKernel_eq_reference_ae
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < t) (hν : 0 < ν) :
    ∀ᵐ x ∂P.map (conditionedPositiveStateAt t),
      conditionedPositiveFutureKernel t P x =
        brownianUpperConditionedReferenceFutureKernel B ν hν x := by
  classical
  let μx := P.map (conditionedPositiveStateAt t)
  let κA := conditionedPositiveFutureKernel t P
  let κR :=
    brownianUpperConditionedReferenceFutureKernel B ν hν
  let ρ := μx ⊗ₘ κA
  have hfst : ρ.fst = μx := by
    exact Measure.fst_compProd μx κA
  have hρTop : ρ Set.univ < ∞ := by
    rw [show ρ Set.univ = μx Set.univ by
      trans (Measure.map Prod.fst ρ) Set.univ
      · rw [Measure.map_apply measurable_fst MeasurableSet.univ]
        simp
      exact congrArg (· Set.univ) hfst]
    rw [Measure.map_apply (measurable_conditionedPositiveStateAt t)
      MeasurableSet.univ]
    exact measure_lt_top _ _
  let : IsFiniteMeasure ρ := ⟨hρTop⟩
  let : IsFiniteKernel κR :=
    by
    refine ⟨1, ENNReal.one_lt_top, fun x => ?_⟩
    by_cases hx : 0 < x
    · let : IsProbabilityMeasure (brownianBelowConditionedLaw B ν x) :=
        isProbabilityMeasure_brownianBelowConditionedLaw B hB ν x hν hx
      have hprob : IsProbabilityMeasure
          (brownianUpperConditionedReferenceFutureKernel B ν hν x) := by
        rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν x hν hx]
        infer_instance
      simp
    · have hraw : brownianUpperConditionedRawKernel B ν hν x = 0 := by
        unfold brownianUpperConditionedRawKernel
        ext s hs
        rw [Kernel.withDensity_apply _ (measurable_brownianUpperConditionedRawDensity ν)]
        rw [show brownianUpperConditionedRawDensity ν x = 0 by
          funext q
          simp [brownianUpperConditionedRawDensity, hx]]
        simp
      conv_lhs => lhs; rw [brownianUpperConditionedReferenceFutureKernel_apply, hraw]; simp
      simp
  have hA : ρ = ρ.fst ⊗ₘ κA := by
    rw [hfst]
  have hR : ρ = ρ.fst ⊗ₘ κR := by
    refine Eq.trans (conditionedPositiveFutureKernel_reference_compProd
      (hP := hP) B hB t ht hν) ?_
    rw [hfst]
  have hAae : ∀ᵐ x ∂μx, κA x = ρ.condKernel x := by
    simpa [hfst] using eq_condKernel_of_measure_eq_compProd κA hA
  have hRae : ∀ᵐ x ∂μx, κR x = ρ.condKernel x := by
    simpa [hfst] using eq_condKernel_of_measure_eq_compProd κR hR
  filter_upwards [hAae, hRae] with x hAx hRx
  rw [hAx, hRx]

/-!
# The deterministic-time avoidance identity

The rational future kernel of the entrance process agrees almost everywhere with the explicit
Brownian reference kernel. This module transfers the all-path Brownian avoidance shift to that
kernel; the only distinction between rational and real-time strict avoidance is a null maximum
level, excluded by the atomless drifted-maximum law.
-/

/-- Strict upper survival at positive rational times. -/
def brownianPositiveRationalBelow (a : ℝ) : Set BrownianPath :=
  ⋂ r : ℚ, if hr : 0 < (r : ℝ) then
    {q | q ⟨(r : ℝ), hr.le⟩ < a} else Set.univ

theorem measurableSet_brownianPositiveRationalBelow (a : ℝ) :
    MeasurableSet (brownianPositiveRationalBelow a) := by
  apply MeasurableSet.iInter
  intro r
  by_cases hr : 0 < (r : ℝ)
  · simp only [dite_eq_left hr]
    exact measurableSet_lt (ContinuousMap.measurable_eval
      _)
      measurable_const
  · simp [hr]

/-- Evaluation of a continuous path at rational times, with nonpositive coordinates set to time
zero. -/
def brownianPathRationalEvals (q : BrownianPath) : ℚ → ℝ :=
  fun r => q ⟨max (r : ℝ) 0, le_max_right _ _⟩

theorem measurable_brownianPathRationalEvals :
    Measurable brownianPathRationalEvals := by
  apply measurable_pi_iff.mpr
  intro r
  exact ContinuousMap.measurable_eval
    _

private theorem rational_strict_below_implies_weak_all_times
    (q : BrownianPath) {a : ℝ} (ha : 0 < a) (hq0 : q 0 = 0)
    (hq : ∀ r : ℚ, ∀ hr : 0 < (r : ℝ), q ⟨r, hr.le⟩ < a)
    (t : ℝ≥0) : q t ≤ a := by
  by_contra hnot
  have hgt : a < q t := lt_of_not_ge hnot
  have htpos : 0 < t := by
    by_contra h
    have ht0 := Subtype.ext (le_antisymm (le_of_not_gt h) t.2)
    subst t
    simp [hq0] at hgt
    linarith
  let F : ℝ → ℝ := fun r => q ⟨max r 0, le_max_right r 0⟩
  have hF : Continuous F := by
    apply q.continuous.comp
    exact (continuous_max.comp (continuous_id.prodMk continuous_const)).subtype_mk
      _
  have hF_eval (r : ℝ) (hr : 0 ≤ r) : F r = q ⟨r, hr⟩ := by
    unfold F
    congr 1
    exact Subtype.ext (max_eq_left hr)
  let U : Set ℝ := {r | 0 < r ∧ a < F r}
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_Ioi.preimage hF)
  obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨t, (by
    refine ⟨htpos, ?_⟩
    exact hF_eval (t : ℝ) t.2 ▸ hgt)⟩
  have hr : 0 < (r : ℝ) ∧ a < F r := by
    exact hrU
  have hrat := hq r hr.1
  have heval' := (hF_eval _ hr.1.le).trans (congrArg q (Subtype.ext rfl))
  linarith

/-- The rational and real-time strict survival events agree under the upper-conditioned reference
law. A path in their difference would have global drifted maximum exactly at the barrier. -/
theorem brownianBelowConditionedLaw_rational_below_ae
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν a x : ℝ) (hν : 0 < ν) (ha : 0 < a) (hax : a < x) :
    ∀ᵐ q ∂brownianBelowConditionedLaw B ν x,
      q ∈ brownianPositiveRationalBelow a ↔ q ∈ brownianPathStrictlyBelow a := by
  have _ := hax
  classical
  let D : BrownianPath → BrownianPath := driftedBrownianPath (-ν)
  let R : Set BrownianPath := brownianPositiveRationalBelow a
  let S : Set BrownianPath := brownianPathStrictlyBelow a
  have hR := measurableSet_brownianPositiveRationalBelow a
  have hS : MeasurableSet S := measurableSet_brownianPath_below a
  have hdiff := hR.diff hS
  have hD : Measurable D := continuous_driftedBrownianPath.measurable.comp
    (measurable_const.prodMk measurable_id)
  let _ := noAtoms_brownianMaximumReferenceLaw ν
  have hmaxzero : B {p | driftedBrownianMaximum ν p = a} = 0 := by
    have hsingle := congrArg (· {a}) (brownianPath_globalMaximum_map B hB ν hν)
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum B hB ν hν) (measurableSet_singleton a)] at hsingle
    simpa only [Set.preimage, mem_singleton_iff, eq_comm, measure_singleton] using hsingle
  have hmaxae : ∀ᵐ p ∂B, driftedBrownianMaximum ν p ≠ a := by
    apply ae_iff.mpr
    simpa only [not_not] using hmaxzero
  have hrawae : ∀ᵐ p ∂B, p ∉ D ⁻¹' (R \ S) := by
    filter_upwards [hmaxae, hB.eval_zero_ae_eq_zero] with p hmax hp0
    intro hp
    change _ ∈ R \ S at hp
    have hrat : ∀ r : ℚ, ∀ hr : 0 < (r : ℝ),
        D p ⟨r, hr.le⟩ < a := by
      have hforall : ∀ r : ℚ, D p ∈
          (if hr : 0 < (r : ℝ) then
            {q | q ⟨r, hr.le⟩ < a} else Set.univ) := by
        simpa [R, brownianPositiveRationalBelow, Set.mem_iInter] using hp.1
      intro r hr
      have h := hforall r
      simp only [hr, dite_eq_left, Set.mem_ofPred_eq] at h
      exact h
    have hweak := rational_strict_below_implies_weak_all_times _ ha (by
      simp [D, driftedBrownianPath, hp0]) hrat
    have ⟨t, ht⟩ : ∃ t : ℝ≥0, a ≤ D p t := by
      by_contra hn
      apply hp.2
      intro t
      exact lt_of_not_ge (hn ⟨t, ·⟩)
    have hbound : BddAbove (Set.range (D p)) :=
      ⟨a, fun z hz => by
        grind⟩
    have hsup : driftedBrownianMaximum ν p =
        sSup (Set.range (D p)) := by
      unfold driftedBrownianMaximum
      congr 1
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        simp [D, driftedBrownianPath, neg_mul, sub_eq_add_neg]
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        simpa [D, driftedBrownianPath, neg_mul, sub_eq_add_neg] using hu
    have hle : driftedBrownianMaximum ν p ≤ a := by
      exact hsup ▸ csSup_le (Set.range_nonempty _) (by
        grind)
    have hge : a ≤ driftedBrownianMaximum ν p := by
      refine le_of_eq_of_le (le_antisymm (hweak t) ht).symm ?_
      exact le_of_le_of_eq (le_csSup hbound (Set.mem_range_self t)) hsup.symm
    exact hmax (le_antisymm hle hge)
  have hraw : B (D ⁻¹' (R \ S)) = 0 := by
    have hraw' := ae_iff.mp hrawae
    convert hraw' using 2
    symm
    ext p
    simp
  have hzeroLaw : brownianBelowConditionedLaw B ν x (R \ S) = 0 := by
    rw [brownianBelowConditionedLaw, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hD hdiff, Measure.restrict_apply (hD hdiff)]
    have hsmall : B (D ⁻¹' (R \ S) ∩ {p | ∀ t : ℝ≥0, D p t < x}) = 0 :=
      measure_mono_null Set.inter_subset_left hraw
    rw [hsmall]
    simp
  have hSR : S ⊆ R := by
    intro q hq
    simp only [R, brownianPositiveRationalBelow, Set.mem_iInter]
    simp only [S, brownianPathStrictlyBelow, Set.mem_ofPred_eq] at hq
    intro r
    by_cases hr : 0 < (r : ℝ)
    · simp only [hr, dite_eq_left, Set.mem_ofPred_eq]
      exact hq ⟨r, hr.le⟩
    · simp [hr]
  have hnot : ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q ∉ R \ S := by
    apply ae_iff.mpr
    conv_lhs => arg 2; equals R \ S =>
      ext q
      simp
    exact hzeroLaw
  grind

/-!
# Recentered reference-kernel avoidance

The deterministic-time reference kernel, restricted to staying above a positive level and
recentered at that level, is the same conditioned entrance kernel started from the reduced state.
-/

/-- Strict avoidance in the rational future coordinates. -/
def brownianRationalFutureAbove (c : ℝ) : Set (ℚ → ℝ) :=
  ⋂ r : ℚ, if _hr : 0 < (r : ℝ) then {y | c < y r} else Set.univ

theorem measurableSet_brownianRationalFutureAbove (c : ℝ) :
    MeasurableSet (brownianRationalFutureAbove c) := by
  apply MeasurableSet.iInter
  intro r
  by_cases hr : 0 < (r : ℝ)
  · simp only [dite_eq_left hr]
    measurability
  · simp [hr]

private def brownianReferenceRationalEvalMap (x : ℝ) :
    BrownianPath → (ℚ → ℝ) := fun q =>
      brownianUpperConditionedPositiveRationalEvals x q

private theorem brownianReferenceRationalAvoidance_iff_below
    (x c : ℝ) (q : BrownianPath) :
    brownianReferenceRationalEvalMap x q ∈ brownianRationalFutureAbove c ↔
      q ∈ brownianPositiveRationalBelow (x - c) := by
  constructor
  · intro h
    simp only [brownianPositiveRationalBelow, Set.mem_iInter]
    simp only [brownianRationalFutureAbove, Set.mem_iInter] at h
    intro r
    by_cases hr : 0 < (r : ℝ)
    · have hh := h r
      simp only [hr, dite_eq_left, Set.mem_ofPred_eq] at hh ⊢
      have heval : brownianReferenceRationalEvalMap x q r =
          x - q ⟨r, hr.le⟩ := by
        simp [brownianReferenceRationalEvalMap,
          brownianUpperConditionedPositiveRationalEvals,
          brownianUpperConditionedPositivePath, max_eq_left hr.le]
      linarith
    · simp [hr]
  · intro h
    simp only [brownianRationalFutureAbove, Set.mem_iInter]
    simp only [brownianPositiveRationalBelow, Set.mem_iInter] at h
    intro r
    by_cases hr : 0 < (r : ℝ)
    · have hh := h r
      simp only [hr, dite_eq_left, Set.mem_ofPred_eq] at hh ⊢
      have heval : brownianReferenceRationalEvalMap x q r =
          x - q ⟨r, hr.le⟩ := by
        simp [brownianReferenceRationalEvalMap,
          brownianUpperConditionedPositiveRationalEvals,
          brownianUpperConditionedPositivePath, max_eq_left hr.le]
      linarith
    · simp [hr]

/-- The deterministic-time Brownian reference kernel's future, restricted to avoiding `c` and
recentered by `c`, has the reference law started from `x-c`. -/
theorem brownianUpperConditionedReferenceFutureKernel_avoidance_shift_lintegral
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν c x : ℝ) (hν : 0 < ν) (hc : 0 < c) (hcx : c < x)
    (G : (ℚ → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ y, (brownianRationalFutureAbove c).indicator
        (fun z => G (fun r => z r - c)) y ∂
          brownianUpperConditionedReferenceFutureKernel B ν hν x) =
      ENNReal.ofReal (lastExitAvoidanceFactor ν c x) *
        ∫⁻ y, G y ∂brownianUpperConditionedReferenceFutureKernel B ν hν (x - c) := by
  classical
  let E : BrownianPath → (ℚ → ℝ) := brownianUpperConditionedPositiveRationalEvals x
  let A := brownianRationalFutureAbove c
  let H : (ℚ → ℝ) → ℝ≥0∞ := fun y => G (y · - c)
  let R : Set BrownianPath := E ⁻¹' A
  let S : Set BrownianPath := brownianPathStrictlyBelow (x - c)
  have hEval : Measurable E := measurable_brownianUpperConditionedPositiveRationalEvals.comp
    ((measurable_const).prodMk measurable_id)
  have hA : MeasurableSet A := measurableSet_brownianRationalFutureAbove c
  have hR : MeasurableSet R := hA.preimage hEval
  have hS : MeasurableSet S := measurableSet_brownianPath_below _
  have hH : Measurable H := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro r
    exact (measurable_pi_apply r).sub measurable_const
  have hIntegrand := hH.indicator hA
  have hAvoid : ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q ∈ R ↔ q ∈ S := by
    have hbase := brownianBelowConditionedLaw_rational_below_ae
      B hB ν (x - c) x hν (sub_pos.mpr hcx) (by linarith)
    filter_upwards [hbase] with q hq
    exact (id (brownianReferenceRationalAvoidance_iff_below x c q)).trans hq
  have hMapX := brownianUpperConditionedReferenceFutureKernel_apply_conditioned
    B ν x hν (by linarith : 0 < x)
  have hMapXc := brownianUpperConditionedReferenceFutureKernel_apply_conditioned
    B ν (x - c) hν (sub_pos.mpr hcx)
  have hEvalXc : Measurable (brownianUpperConditionedPositiveRationalEvals (x - c)) :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp
      ((measurable_const).prodMk measurable_id)
  let F : BrownianPath → ℝ≥0∞ := fun q => G (brownianPathRationalEvals q)
  have hF : Measurable F := hG.comp measurable_brownianPathRationalEvals
  calc
    (∫⁻ y, A.indicator H y ∂
        brownianUpperConditionedReferenceFutureKernel B ν hν x) =
      ∫⁻ q, A.indicator H (E q) ∂brownianBelowConditionedLaw B ν x := by
        rw [hMapX, lintegral_map hIntegrand hEval]
    _ = ∫⁻ q, R.indicator (fun q => G (E q · - c)) q ∂
        brownianBelowConditionedLaw B ν x := by
        rfl
    _ = ∫⁻ q, S.indicator (fun q => G (E q · - c)) q ∂
        brownianBelowConditionedLaw B ν x := by
        apply lintegral_congr_ae
        filter_upwards [hAvoid] with q hq
        simp [Set.indicator_apply, hq]
    _ = ∫⁻ q in S, F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν x := by
        rw [lintegral_indicator hS]
        apply lintegral_congr
        intro q
        congr 1
        funext r
        simp [E,           brownianUpperConditionedPositiveRationalEvals,
          brownianPathRationalEvals, brownianUpperConditionedPositivePath, sub_sub]
       ; ring
    _ = ENNReal.ofReal (lastExitAvoidanceFactor ν c x) *
        ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
            brownianBelowConditionedLaw B ν (x - c) := brownianBelowConditionedLaw_avoidance_shift_integral B hB ν c x
          hν hc hcx _ hF
  rw [hMapXc, lintegral_map hG hEvalXc]
  congr 1

/-!
# Deterministic-time full-history avoidance identity

For measurable tests of the recentered rational future, the full-history conditional expectation
is the avoidance factor times the entrance-kernel expectation from the reduced endpoint. The
statement is localized to endpoints strictly above the barrier, where the killed-kernel shift
identity applies.
-/

def lastExitRationalShift (c : ℝ) (y : ℚ → ℝ) : ℚ → ℝ :=
  fun r => y r - c

/-- A sequence-valued future test after subtracting the barrier. -/
def lastExitShiftedFutureTest (c : ℝ) (C : Set (ℚ → ℝ)) :
    (ℚ → ℝ) → ℝ :=
  fun y => (C.indicator (fun _ : ℚ → ℝ => (1 : ℝ))) (lastExitRationalShift c y)

private theorem measurable_lastExitRationalShift (c : ℝ) :
    Measurable (lastExitRationalShift c) := by
  apply measurable_pi_iff.mpr
  intro r
  exact (measurable_pi_apply r).sub measurable_const

private theorem lastExitAvoidanceFactor_pos_of_above
    {ν c x : ℝ} (hν : 0 < ν) (hc : 0 < c) (hcx : c < x) :
    0 < lastExitAvoidanceFactor ν c x := by
  have hHpos : ∀ {z : ℝ}, 0 < z → 0 < conditionedH ν z := by
    intro z hz
    rw [conditionedH, ite_eq_right hν.ne']
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  simp [lastExitAvoidanceFactor, hcx]
  bound

private theorem conditionedPositiveFutureAvoidanceSequence_eq_reference
    (c : ℝ≥0) :
    conditionedPositiveFutureAvoidanceSequence c =
      brownianRationalFutureAbove c := by
  ext y
  simp [conditionedPositiveFutureAvoidanceSequence, brownianRationalFutureAbove]

private theorem measurableSet_brownianReferenceAvoidanceAndTest
    (c : ℝ) {C : Set (ℚ → ℝ)} (hC : MeasurableSet C) :
    MeasurableSet {y : ℚ → ℝ |
      y ∈ brownianRationalFutureAbove c ∧ lastExitRationalShift c y ∈ C} := (measurableSet_brownianRationalFutureAbove c).inter
    (hC.preimage (measurable_lastExitRationalShift c))

/-- Conditional expectation of an arbitrary measurable event of the recentered rational future,
given the complete history at a deterministic time. -/
theorem conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift_on_above
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (hν : 0 < ν)
    (c : ℝ≥0) (hc : 0 < (c : ℝ))
    (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    ∀ᵐ p ∂P, c < conditionedPositiveStateAt t p →
      P[(conditionedPositiveFutureRationalAvoidance t c).indicator
        (fun p => lastExitShiftedFutureTest c C
          (conditionedPositiveFutureRationalEvals t p)) |
        conditionedPositiveNaturalFiltration t] p =
        lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt t p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - c)).real C := by
  classical
  let eval := conditionedPositiveFutureRationalEvals t
  let shift := lastExitRationalShift c
  let test := lastExitShiftedFutureTest c C
  let shiftedEval : BrownianPath → (ℚ → ℝ) := fun p => shift (eval p)
  let pathTestSet := shiftedEval ⁻¹' C
  have hShift := measurable_lastExitRationalShift c
  have hTestInt : Integrable (fun p => test (eval p)) P := by
    exact (integrable_const (1 : ℝ)).indicator (hC.preimage (hShift.comp (measurable_conditionedPositiveFutureRationalEvals t)))
  filter_upwards [(conditionedPositiveHistory_condExp_rationalFuture_avoidance
    hP t ht c test (Measurable.comp (Measurable.indicator measurable_const hC) hShift).stronglyMeasurable hTestInt), (P.tendsto_ae_map (measurable_conditionedPositiveStateAt t).aemeasurable (conditionedPositiveFutureKernel_eq_reference_ae
      hP B hB t ht hν))] with p hp hk
  intro hcx
  let x := conditionedPositiveStateAt t p
  let D :=
    {y | y ∈ brownianRationalFutureAbove c ∧ shift y ∈ C}
  have hshiftEq (y : ℚ → ℝ) : shift y = (fun r => y r - (c : ℝ)) := by
    funext r
    rfl
  have hD :=
    measurableSet_brownianReferenceAvoidanceAndTest (c : ℝ) hC
  conv_lhs => equals ∫ y, (brownianRationalFutureAbove (c : ℝ)).indicator test y ∂
    brownianUpperConditionedReferenceFutureKernel B ν hν x =>
    have hp'' :
        P[(conditionedPositiveFutureRationalAvoidance t c).indicator
          (fun p => test (eval p)) |
          conditionedPositiveNaturalFiltration t] p =
          ∫ y, (conditionedPositiveFutureAvoidanceSequence c).indicator test y ∂
            conditionedPositiveFutureKernel t P x := by
      simpa [conditionedPositiveEndpointFutureKernel,
        Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
        conditionedPositiveHistory_current, eval, test, x] using hp
    rw [hk] at hp''
    rw [conditionedPositiveFutureAvoidanceSequence_eq_reference c] at hp''
    simpa [x] using hp''
  conv_lhs => equals (brownianUpperConditionedReferenceFutureKernel B ν hν x).real D =>
    calc
      (∫ y, (brownianRationalFutureAbove (c : ℝ)).indicator
          (fun y => (C.indicator (fun _ : ℚ → ℝ => (1 : ℝ))) (shift y)) y ∂
            brownianUpperConditionedReferenceFutureKernel B ν hν x) =
        ∫ y, D.indicator (fun _ : ℚ → ℝ => (1 : ℝ)) y ∂
            brownianUpperConditionedReferenceFutureKernel B ν hν x := by
          apply integral_congr_ae
          filter_upwards [] with y
          have hmemEq :=
            congrArg (fun z : ℚ → ℝ => z ∈ C) (hshiftEq y)
          by_cases hy : y ∈ brownianRationalFutureAbove c
          · by_cases hcY : (fun r => y r - (c : ℝ)) ∈ C
            · simp [D, hmemEq,
                Set.indicator_apply, hy, hcY]
            · simp [D, hmemEq,
                Set.indicator_apply, hy, hcY]
          · simp [D, Set.indicator_apply, hy]
      _ = _ := integral_indicator_one hD
  rw [measureReal_def]
  conv_lhs => rhs; equals ENNReal.ofReal (lastExitAvoidanceFactor ν (c : ℝ) x) *
    (brownianUpperConditionedReferenceFutureKernel B ν hν (x - c)) C =>
    calc
      _ =
        ∫⁻ y, D.indicator (fun _ : ℚ → ℝ => (1 : ℝ≥0∞)) y ∂
            brownianUpperConditionedReferenceFutureKernel B ν hν x := (lintegral_indicator_one hD).symm
      _ = ∫⁻ y, (brownianRationalFutureAbove (c : ℝ)).indicator
          (fun y => (C.indicator (fun _ : ℚ → ℝ => (1 : ℝ≥0∞)))
            (fun r => y r - (c : ℝ))) y ∂
            brownianUpperConditionedReferenceFutureKernel B ν hν x := by
          apply lintegral_congr
          intro y
          have hmemEq :=
            congrArg (fun z : ℚ → ℝ => z ∈ C) (hshiftEq y)
          by_cases hy : y ∈ brownianRationalFutureAbove (c : ℝ)
          · by_cases hcY : (fun r => y r - (c : ℝ)) ∈ C
            · simp [D, hmemEq, Set.indicator_apply, hy, hcY]
            · simp [D, hmemEq, Set.indicator_apply, hy, hcY]
          · simp [D, Set.indicator_apply, hy]
      _ = ENNReal.ofReal (lastExitAvoidanceFactor ν (c : ℝ) x) *
          ∫⁻ y, (C.indicator (fun _ : ℚ → ℝ => (1 : ℝ≥0∞))) y ∂
            brownianUpperConditionedReferenceFutureKernel B ν hν (x - c) := brownianUpperConditionedReferenceFutureKernel_avoidance_shift_lintegral
              B hB ν (c : ℝ) x hν hc hcx
              (C.indicator (fun _ : ℚ → ℝ => (1 : ℝ≥0∞))) (measurable_const.indicator hC)
      _ = _ := congrArg
        (fun z : ℝ≥0∞ => ENNReal.ofReal (lastExitAvoidanceFactor ν (c : ℝ) x) * z)
        (lintegral_indicator_one hC)
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (lastExitAvoidanceFactor_pos_of_above hν hc hcx).le,
    measureReal_def]

end DOZZ.Proofs
