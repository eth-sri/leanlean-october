/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitReferenceKernel
public import Mathlib.Topology.Basic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Atomlessness of deterministic entrance states

At each positive deterministic time, the positive-coordinate entrance state has a density.
In particular, the endpoint is almost surely not equal to any fixed barrier. This removes the
single endpoint case between the above-barrier avoidance identity and its zero lower-state branch.
-/

/-- A positive-coordinate entrance state has no atom at any prescribed real value. -/
theorem ae_conditionedPositiveStateAt_ne
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ) :
    ∀ᵐ p ∂P, conditionedPositiveStateAt t p ≠ a := by
  let X : BrownianPath → Fin 1 → ℝ := fun p _ => -p t
  let f : (Fin 1 → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    (max 0 (conditionedPositiveFDDDensity ν [t] [z 0]))
  have hfdd := negativeConditionedLaw_positiveFDD hP 1 (by norm_num)
    (fun _ => t) (fun _ => ht) (by
      intro i j hij
      fin_cases i
      fin_cases j
      exact False.elim (by simp at hij))
  have hcoord : Measurable (fun z : Fin 1 → ℝ => z 0) := measurable_pi_apply 0
  have hstate : P.map (conditionedPositiveStateAt t) =
      (volume.withDensity f).map
        (· 0) := by
    refine Eq.trans ?_ (congrArg (fun μ : Measure (Fin 1 → ℝ) => μ.map
      (· 0)) (by assumption))
    rw [Measure.map_map hcoord (by
      apply measurable_pi_iff.mpr
      intro i
      exact (ContinuousMap.measurable_eval t).neg)]
    congr 1
  have hnull : volume
      {z : Fin 1 → ℝ | z 0 = a} = 0 := by
    conv_lhs => rhs; equals Set.pi Set.univ (fun _ => ({a})) =>
      ext z
      simp
    rw [volume_pi_pi]
    simp
  have hset : MeasurableSet {z : Fin 1 → ℝ | z 0 = a} :=
    (measurableSet_singleton a).preimage (measurable_pi_apply 0)
  have hzero : P {p : BrownianPath | conditionedPositiveStateAt t p = a} = 0 := by
    conv_lhs => arg 2; equals (conditionedPositiveStateAt t) ⁻¹' ({a}) =>
      symm
      ext p
      simp
    rw [← Measure.map_apply (measurable_conditionedPositiveStateAt t)
      (measurableSet_singleton a)]
    rw [hstate, Measure.map_apply hcoord (measurableSet_singleton a)]
    conv_lhs => rhs; equals {z : Fin 1 → ℝ | z 0 = a} =>
      ext z
      simp
    rw [withDensity_apply f hset]
    have hrestrict : volume.restrict
        {z : Fin 1 → ℝ | z 0 = a} = 0 := Measure.restrict_eq_zero.mpr hnull
    simp [hrestrict]
  rw [measure_eq_zero_iff_ae_notMem] at hzero
  assumption

/-!
# No tangencies for the deterministic-time Brownian reference future

The atomless drifted-Brownian maximum law removes the only discrepancy between strict rational
survival and avoidance at every real future time. This is the boundary input needed to turn the
late-time rational survival limit into a last-exit bound.
-/

/-- A positive rational future stays strictly positive and approaches zero somewhere. For a
continuous positive path this records a real-time touch of the boundary. -/
def brownianPositiveRationalTouchZero : Set (ℚ → ℝ) :=
  {y | (∀ r : ℚ, 0 < (r : ℝ) → 0 < y r) ∧
    ∀ n : ℕ, ∃ r : ℚ, 0 < (r : ℝ) ∧ y r < 1 / ((n : ℝ) + 1)}

theorem measurableSet_brownianPositiveRationalTouchZero :
    MeasurableSet brownianPositiveRationalTouchZero := by
  unfold brownianPositiveRationalTouchZero
  have hposEq : {y : ℚ → ℝ | ∀ r : ℚ, 0 < (r : ℝ) → 0 < y r} =
      ⋂ r : ℚ, if hr : 0 < (r : ℝ) then {y : ℚ → ℝ | 0 < y r} else Set.univ := by
    ext y
    simp
  measurability

private theorem rational_strict_upper_bound_path
    (q : BrownianPath) {a : ℝ}
    (hq : ∀ r : ℚ, ∀ hr : 0 < (r : ℝ), q ⟨r, hr.le⟩ < a)
    (t : ℝ≥0) : q t ≤ a := by
  by_contra hnot
  have hgt := lt_of_not_ge hnot
  let F : ℝ → ℝ := fun s => q ⟨max s 0, le_max_right s 0⟩
  have hF : Continuous F := by
    apply q.continuous.comp
    exact (continuous_max.comp (continuous_id.prodMk continuous_const)).subtype_mk
      _
  have hF_eval (s : ℝ) (hs : 0 ≤ s) : F s = q ⟨s, hs⟩ := by
    unfold F
    congr 1
    exact Subtype.ext (max_eq_left hs)
  have hopen : IsOpen (F ⁻¹' Set.Ioi a) := isOpen_Ioi.preimage hF
  have htmem : (t : ℝ) ∈ F ⁻¹' Set.Ioi a := by
    rw [Set.mem_preimage, hF_eval (t : ℝ) t.property]
    exact hgt
  by_cases htpos : 0 < t
  · have hU : IsOpen (Set.Ioi 0 ∩ F ⁻¹' Set.Ioi a) := isOpen_Ioi.inter hopen
    obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨t, htpos, htmem⟩
    have hr : 0 < (r : ℝ) ∧ a < F (r : ℝ) := hrU
    have hrat := hq r hr.1
    have hEval := hF_eval (r : ℝ) hr.1.le
    linarith
  · have ht0 := Subtype.ext (le_antisymm (le_of_not_gt htpos) t.property)
    subst t
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds htmem)
    obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn (show 0 < δ by positivity)
    have hdist : dist (r : ℝ) 0 < δ := by
      change ‖(r : ℝ) - 0‖ < δ
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos hr0]
      exact hrδ
    have hrpos := hr0
    have hFr : a < F r := hball (Metric.mem_ball.mpr hdist)
    have hrat := hq r hrpos
    have hEval := hF_eval _ hrpos.le
    linarith

/-- The Brownian reference future started at any positive state has zero mass on rational
survival accompanied by a real-time boundary touch. -/
theorem brownianUpperConditionedReferenceFutureKernel_measure_touchZero
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (ν a : ℝ) (hν : 0 < ν) (ha : 0 < a) :
    brownianUpperConditionedReferenceFutureKernel B ν hν a
      brownianPositiveRationalTouchZero = 0 := by
  classical
  let D : BrownianPath → BrownianPath := driftedBrownianPath (-ν)
  let eval :=
    brownianUpperConditionedPositiveRationalEvals a
  let A := eval ⁻¹' brownianPositiveRationalTouchZero
  have hD : Measurable D := continuous_driftedBrownianPath.measurable.comp
    ((measurable_const).prodMk measurable_id)
  have hEval : Measurable eval :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp
      (measurable_const.prodMk measurable_id)
  have hA :=
    measurableSet_brownianPositiveRationalTouchZero.preimage hEval
  have hmax :=
    aemeasurable_driftedBrownianMaximum B hB ν hν
  have hmap :=
    brownianPath_globalMaximum_map B hB ν hν
  let _ := noAtoms_brownianMaximumReferenceLaw ν
  have hsubset : D ⁻¹' A ⊆ {p | driftedBrownianMaximum ν p = a} := by
    intro p hp
    have htouch := hp
    have hrat : ∀ r : ℚ, ∀ hr : 0 < (r : ℝ),
        D p ⟨r, hr.le⟩ < a := by
      intro r hr
      have h := htouch.1 r hr
      have htime : (⟨max r 0, le_max_right _ _⟩ : ℝ≥0) =
          ⟨r, hr.le⟩ := by
        apply Subtype.ext
        exact max_eq_left hr.le
      change 0 < a - D p ⟨max r 0, le_max_right _ _⟩ at h
      rw [htime] at h
      linarith
    have hweak := rational_strict_upper_bound_path _ hrat
    have hbound : BddAbove (Set.range (D p)) :=
      ⟨a, fun z hz => by grind⟩
    have hsup : driftedBrownianMaximum ν p =
        sSup (Set.range (D p)) := by
      unfold driftedBrownianMaximum
      congr 1
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, by simp [D, driftedBrownianPath, neg_mul, sub_eq_add_neg]⟩
      · rintro ⟨t, ht⟩
        exact ⟨t, by simpa [D, driftedBrownianPath, neg_mul, sub_eq_add_neg] using ht⟩
    have hle : driftedBrownianMaximum ν p ≤ a := by
      exact hsup ▸ csSup_le (Set.range_nonempty _) (by
        grind)
    have hge : a ≤ driftedBrownianMaximum ν p := by
      by_contra hnot
      let gap := a - sSup (Set.range (D p))
      have hgap : 0 < gap := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / gap)
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hinv : 1 / (n + 1) < gap := by
        apply (div_lt_iff₀ hn1).2
        have hncast : (1 / gap) < n + 1 := by
          bound
        refine lt_of_eq_of_lt (b := (1 / gap) * gap) ?_ ?_
        · field_simp
        refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hncast hgap) ?_
        ring
      obtain ⟨r, hr, hnear⟩ := htouch.2 n
      have hEval : eval (D p) r = a - D p ⟨r, hr.le⟩ := by
        simp [eval, brownianUpperConditionedPositiveRationalEvals,
          brownianUpperConditionedPositivePath, max_eq_left hr.le]
      have hDnear : a - 1 / (n + 1) < D p ⟨(r : ℝ), hr.le⟩ := by
        rw [hEval] at hnear
        linarith
      have hDs :=
        le_csSup hbound (Set.mem_range_self (⟨(r : ℝ), hr.le⟩ : ℝ≥0))
      dsimp [gap] at hinv
      linarith
    exact le_antisymm hle hge
  have hraw := measure_mono_null hsubset (by
    have hsingle := congrArg (· {a}) hmap
    rw [Measure.map_apply_of_aemeasurable hmax (measurableSet_singleton a)] at hsingle
    simpa only [Set.preimage, mem_singleton_iff, eq_comm, measure_singleton] using hsingle)
  have hlaw : brownianBelowConditionedLaw B ν a A = 0 := by
    rw [brownianBelowConditionedLaw, Measure.smul_apply, smul_eq_mul, Measure.map_apply hD hA,
      Measure.restrict_apply (hD hA), measure_mono_null Set.inter_subset_left hraw]
    simp
  have hC : MeasurableSet brownianPositiveRationalTouchZero :=
    measurableSet_brownianPositiveRationalTouchZero
  rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned
      B ν a hν ha,
    Measure.map_apply hEval hC]
  exact hlaw

/-!
# Full deterministic-time avoidance identity

The shifted-kernel identity is first applied above the barrier. Below the barrier, continuity
makes strict future avoidance impossible. Atomlessness of the deterministic entrance state removes
the endpoint equality case, yielding the full a.e. conditional identity.
-/

private theorem conditionedPositiveFutureAvoidance_implies_state_ge
    (t c : ℝ≥0) (p : BrownianPath)
    (hp : p ∈ conditionedPositiveFutureRationalAvoidance t c) :
    c ≤ conditionedPositiveStateAt t p := by
  by_contra hnot
  let F : ℝ → ℝ := fun s => conditionedPositiveFuturePath t p
    ⟨max s 0, le_max_right s 0⟩
  have htime : Continuous (fun s =>
      (⟨max s 0, le_max_right s 0⟩ : ℝ≥0)) := by
    fun_prop
  have hF := (conditionedPositiveFuturePath t p).continuous.comp htime
  have hFzero : F 0 = conditionedPositiveStateAt t p := by
    change -_ = -p t
    conv_lhs => arg 1; arg 2; arg 2; equals 0 =>
      apply Subtype.ext
      simp
    exact congrArg (fun s => -p s) (add_zero t)
  have hmem : 0 ∈ F ⁻¹' Set.Iio c := by
    rw [Set.mem_preimage, hFzero]
    exact lt_of_not_ge hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hF).mem_nhds hmem)
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (show 0 < δ by positivity)
  have hdist : dist (q : ℝ) 0 < δ := by
    change ‖(q : ℝ) - 0‖ < δ
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hq0]
    exact hqδ
  have hFq : F q < c :=
    hball (Metric.mem_ball.mpr hdist)
  have heval : conditionedPositiveFutureRationalEvals t p q = F q := rfl
  have hpall : ∀ r : ℚ, 0 < (r : ℝ) → c <
      conditionedPositiveFutureRationalEvals t p r := by
    intro r hr
    simpa [conditionedPositiveFutureAvoidanceCoordinate, hr] using (Set.mem_iInter.mp hp) r
  have hpq := hpall q hq0
  rw [heval] at hpq
  grind

/-- On paths whose state is below `c`, the conditional expectation of strict future avoidance
with any shifted rational-future event is zero. The support statement follows from continuity at
the deterministic time and the density of positive rationals immediately to its right. -/
theorem conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift_on_below
    {P : Measure BrownianPath} [IsFiniteMeasure P]
    (t : ℝ≥0)
    (c : ℝ≥0) (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    ∀ᵐ p ∂P, conditionedPositiveStateAt t p < (c : ℝ) →
      P[(conditionedPositiveFutureRationalAvoidance t c).indicator
        (fun p => lastExitShiftedFutureTest (c : ℝ) C
          (conditionedPositiveFutureRationalEvals t p)) |
        conditionedPositiveNaturalFiltration t] p = 0 := by
  classical
  let eval : BrownianPath → (ℚ → ℝ) := conditionedPositiveFutureRationalEvals t
  let shift := lastExitRationalShift c
  let test : (ℚ → ℝ) → ℝ := lastExitShiftedFutureTest c C
  let shiftedEval : BrownianPath → (ℚ → ℝ) := fun p => shift (eval p)
  let avoid : Set BrownianPath := conditionedPositiveFutureRationalAvoidance t c
  let E : Set BrownianPath := {p | c ≤ conditionedPositiveStateAt t p}
  let f : BrownianPath → ℝ := fun p => avoid.indicator
    (fun p => test (eval p)) p
  let g : BrownianPath → ℝ := E.indicator (fun _ => 1)
  have hshift : Measurable shift := by
    apply measurable_pi_iff.mpr
    intro r
    exact (measurable_pi_apply r).sub measurable_const
  have heval : Measurable eval := measurable_conditionedPositiveFutureRationalEvals t
  have hpath : MeasurableSet (shiftedEval ⁻¹' C) := hC.preimage (hshift.comp heval)
  have havoid : MeasurableSet avoid := by
    apply MeasurableSet.iInter
    intro q
    by_cases hq : 0 < (q : ℝ)
    · simp only [conditionedPositiveFutureAvoidanceCoordinate, hq]
      measurability
    · simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
  have hA : MeasurableSet (avoid ∩ shiftedEval ⁻¹' C) := havoid.inter hpath
  have hf_eq : f = (avoid ∩ shiftedEval ⁻¹' C).indicator (fun _ => 1) := by
    funext p
    by_cases hp : p ∈ avoid
    · by_cases hq : shiftedEval p ∈ C
      · simp [f, test, lastExitShiftedFutureTest, avoid, hp, hq,
          shiftedEval, shift, eval]
      · simp [f, test, lastExitShiftedFutureTest, avoid, hp, hq,
          shiftedEval, shift, eval]
    · simp [f, avoid, hp]
  have hfInt : Integrable f P := by
    exact hf_eq ▸ (integrable_const 1).indicator hA
  have hEmeas : MeasurableSet E :=
    measurableSet_le measurable_const
      ((measurable_conditionedPositiveStateAt t).comp measurable_id)
  have hgInt : Integrable g P := by
    fun_prop
  have hstateFil : Measurable[conditionedPositiveNaturalFiltration t]
      (conditionedPositiveStateAt t) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
  have hEfil : MeasurableSet[conditionedPositiveNaturalFiltration t] E :=
    measurableSet_le measurable_const hstateFil
  have hgFil : StronglyMeasurable[conditionedPositiveNaturalFiltration t] g := by
    fun_prop
  have hfg : f ≤ᵐ[P] g := by
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p ∈ avoid
    · have hpE : p ∈ E := by
        exact conditionedPositiveFutureAvoidance_implies_state_ge t c p hp
      change avoid.indicator (fun q => test (eval q)) p ≤
        E.indicator (fun _ => 1) p
      by_cases hq : shiftedEval p ∈ C
      · have htest : test (eval p) = 1 := by
          simp [test, lastExitShiftedFutureTest, shiftedEval, shift, eval, hq]
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpE, htest]
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpE, show test (eval p) = 0 by
          simp [test, lastExitShiftedFutureTest, shiftedEval, shift, eval, hq]]
        norm_num
    · by_cases hpE : p ∈ E
      · simp [f, g, avoid, E, hp, hpE]
      · simp [f, g, avoid, E, hp, hpE]
  have hcondMono := condExp_mono (m := conditionedPositiveNaturalFiltration t)
    hfInt hgInt hfg
  have hfilLe : conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := by
    refine iSup_le fun s => iSup_le fun _ => ?_
    exact (measurable_conditionedPositiveProcessValue s).comap_le
  have hgCE := condExp_of_stronglyMeasurable (μ := P) hfilLe hgFil hgInt
  have hgCEae : P[g | conditionedPositiveNaturalFiltration t] =ᵐ[P] g := by
    filter_upwards [] with p
    exact congrFun hgCE p
  have hfNonneg : 0 ≤ᵐ[P] f := by
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p ∈ avoid
    · simp [f, Set.indicator_of_mem hp]
      by_cases hq : shiftedEval p ∈ C
      · simp [test, lastExitShiftedFutureTest, shiftedEval, shift, eval, hq]
      · simp [test, lastExitShiftedFutureTest, shiftedEval, shift, eval, hq]
    · unfold f
      simp [Set.indicator_of_notMem hp]
  have hcondNonneg := condExp_nonneg (m := conditionedPositiveNaturalFiltration t)
    hfNonneg
  filter_upwards [(hcondMono.trans_eq hgCEae), hcondNonneg] with p hle hnonneg
  intro hbelow
  have hpE : p ∉ E := by
    simp [E, not_le.mpr hbelow]
  have hg0 : g p = 0 := by simp [g, E, hpE]
  exact le_antisymm (by linarith) hnonneg

/-- Full a.e. deterministic-time avoidance identity for arbitrary measurable events of the
recentered rational future. The endpoint equality branch is null because the one-time entrance
density is atomless. -/
theorem conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < t) (hν : 0 < ν)
    (c : ℝ≥0) (hc : 0 < c)
    (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    ∀ᵐ p ∂P,
      P[(conditionedPositiveFutureRationalAvoidance t c).indicator
        (fun p => lastExitShiftedFutureTest c C
          (conditionedPositiveFutureRationalEvals t p)) |
        conditionedPositiveNaturalFiltration t] p =
        lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt t p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - c)).real C := by
  filter_upwards [(ae_conditionedPositiveStateAt_ne hP t ht c), (conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift_on_above
    hP B hB t ht hν c hc C hC), (conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift_on_below
    (P := P) t c C hC)] with p hpneq hpabove hpbelow
  by_cases hcx : c < conditionedPositiveStateAt t p
  · exact hpabove hcx
  · simp [hpbelow (lt_of_le_of_ne (le_of_not_gt hcx) hpneq), lastExitAvoidanceFactor, hcx]

/-- The conditional probability of avoiding the level after a deterministic time is exactly the
Doob harmonic ratio from the current state. This is the empty-test case of the full rational-future
identity. -/
theorem conditionedPositiveHistory_condExp_rationalFuture_avoidance_probability
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < t) (hν : 0 < ν)
    (c : ℝ≥0) (hc : 0 < c) :
    ∀ᵐ p ∂P,
      P[(conditionedPositiveFutureRationalAvoidance t c).indicator
        (fun _ => 1) | conditionedPositiveNaturalFiltration t] p =
        lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) := by
  have hmass (x : ℝ) :
      lastExitAvoidanceFactor ν (c : ℝ) x *
        (brownianUpperConditionedReferenceFutureKernel B ν hν (x - c)).real
          Set.univ = lastExitAvoidanceFactor ν (c : ℝ) x := by
    by_cases hcx : c < x
    · have hx := sub_pos.mpr hcx
      have : IsProbabilityMeasure
          (brownianBelowConditionedLaw B ν (x - c)) :=
        isProbabilityMeasure_brownianBelowConditionedLaw B hB ν _ hν hx
      have : IsProbabilityMeasure
          (brownianUpperConditionedReferenceFutureKernel B ν hν (x - (c : ℝ))) := by
        rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned
          B ν (x - (c : ℝ)) hν hx]
        infer_instance
      simp
    · simp [lastExitAvoidanceFactor, hcx]
  filter_upwards [(conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift
    hP B hB t ht hν c hc Set.univ MeasurableSet.univ)] with p hp
  simpa [lastExitShiftedFutureTest, hmass] using hp

/-!
# Deterministic-time past/future avoidance factorization

Integrating the full-history conditional avoidance identity over any event measurable at a
deterministic time gives the past/future factorization needed on each dyadic last-exit cell.
-/

private theorem conditionedPositiveNaturalFiltration_le (t : ℝ≥0) :
    conditionedPositiveNaturalFiltration t ≤ ContinuousMap.measurableSpace := by
  refine iSup_le fun s => iSup_le fun _ => ?_
  exact (measurable_conditionedPositiveProcessValue s).comap_le

/-- For a deterministic-time history event, the joint probability of future avoidance and an
arbitrary measurable recentered rational-future event factors through the current state. -/
theorem conditionedPositiveHistory_avoidance_shift_setIntegral
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (t : ℝ≥0) (ht : 0 < t) (hν : 0 < ν)
    (c : ℝ≥0) (hc : 0 < c)
    (C : Set (ℚ → ℝ)) (hC : MeasurableSet C)
    (A : Set BrownianPath)
    (hA : MeasurableSet[conditionedPositiveNaturalFiltration t] A) :
    (∫ p in A, (conditionedPositiveFutureRationalAvoidance t c).indicator
      (fun p => lastExitShiftedFutureTest (c : ℝ) C
        (conditionedPositiveFutureRationalEvals t p)) p ∂P) =
      (∫ p in A, lastExitAvoidanceFactor ν (c : ℝ)
        (conditionedPositiveStateAt t p) *
        (brownianUpperConditionedReferenceFutureKernel B ν hν
          (conditionedPositiveStateAt t p - c)).real C ∂P) := by
  classical
  let eval := conditionedPositiveFutureRationalEvals t
  let shift := lastExitRationalShift c
  let shiftedEval : BrownianPath → (ℚ → ℝ) := fun p => shift (eval p)
  let avoid := conditionedPositiveFutureRationalAvoidance t c
  let f : BrownianPath → ℝ := fun p => avoid.indicator
    (fun p => lastExitShiftedFutureTest c C (eval p)) p
  have hshift : Measurable shift := by
    apply measurable_pi_iff.mpr
    intro r
    exact (measurable_pi_apply r).sub measurable_const
  have heval := measurable_conditionedPositiveFutureRationalEvals t
  have havoid : MeasurableSet avoid := by
    apply MeasurableSet.iInter
    intro q
    by_cases hq : 0 < (q : ℝ)
    · simp only [conditionedPositiveFutureAvoidanceCoordinate, hq]
      measurability
    · simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
  have hf_eq : f = (avoid ∩ shiftedEval ⁻¹' C).indicator (fun _ => 1) := by
    funext p
    by_cases hp : p ∈ avoid
    · by_cases hq : shiftedEval p ∈ C
      · simp [f, avoid, shiftedEval, shift, eval, hp, hq,
          lastExitShiftedFutureTest]
      · simp [f, avoid, shiftedEval, shift, eval, hp, hq,
          lastExitShiftedFutureTest]
    · simp [f, avoid, hp]
  have hm :=
    conditionedPositiveNaturalFiltration_le t
  calc
    (∫ p in A, f p ∂P) =
        ∫ p in A, P[f | conditionedPositiveNaturalFiltration t] p ∂P :=
          (setIntegral_condExp hm (hf_eq ▸ (integrable_const 1).indicator (havoid.inter (hC.preimage (hshift.comp heval)))) hA).symm
    _ = ∫ p in A, lastExitAvoidanceFactor ν (c : ℝ)
        (conditionedPositiveStateAt t p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - c)).real C ∂P := setIntegral_congr_ae (hm A hA)
        ((conditionedPositiveHistory_condExp_rationalFuture_avoidance_shift
          hP B hB t ht hν c hc C hC).mono fun p hp _ => hp)

/-!
# Real-time future touches under rational avoidance

At every deterministic time, the full-history avoidance identity assigns zero mass to rational
survival accompanied by an actual future touch. The Brownian reference kernel reduces this event
to an atom of its global maximum law.
-/

/-- Strict rational future avoidance together with a rational future approaching the barrier. -/
def conditionedPositiveFutureAvoidanceTouchEvent (t c : ℝ≥0) : Set BrownianPath :=
  conditionedPositiveFutureRationalAvoidance t c ∩
    (fun p => lastExitRationalShift (c : ℝ)
      (conditionedPositiveFutureRationalEvals t p)) ⁻¹'
        brownianPositiveRationalTouchZero

/-- Under rational avoidance, a real-time future hit forces the shifted rational future to
approach zero. -/
theorem conditionedPositiveFutureAvoidance_hit_implies_touch
    (t c : ℝ≥0) (p : BrownianPath)
    (hp : p ∈ conditionedPositiveFutureRationalAvoidance t c)
    (hHit : ∃ u : ℝ≥0, t < u ∧ p u = -c) :
    p ∈ conditionedPositiveFutureAvoidanceTouchEvent t c := by
  rcases hHit with ⟨u, htu, hpu⟩
  have hsreal : 0 < (u : ℝ) - t :=
    sub_pos.mpr (by exact_mod_cast htu)
  let s : ℝ≥0 := ⟨u - t, hsreal.le⟩
  have hs := hsreal
  have hpathHit : conditionedPositiveFuturePath t p s = c := by
    change -p (t + s) = c
    rw [show t + s = u by
      apply Subtype.ext
      change t + ((u : ℝ) - (t : ℝ)) = (u : ℝ)
      ring,
      hpu]
    simp
  have havoid (r : ℚ) (hr : 0 < (r : ℝ)) :
      c < conditionedPositiveFutureRationalEvals t p r := by
    simpa [conditionedPositiveFutureAvoidanceCoordinate, hr] using (Set.mem_iInter.mp hp) r
  let F : ℝ → ℝ := fun z => conditionedPositiveFuturePath t p
    ⟨max z 0, le_max_right z 0⟩
  have hFval (z : ℝ) (hz : 0 ≤ z) :
      F z = conditionedPositiveFuturePath t p ⟨z, hz⟩ := by
    dsimp [F]
    congr 1
    exact Subtype.ext (max_eq_left hz)
  refine ⟨hp, ?_⟩
  constructor
  · intro r hr
    simp only [lastExitRationalShift]
    bound
  · intro n
    have hF : Continuous F := by fun_prop
    let U : Set ℝ := Set.Ioi 0 ∩ F ⁻¹' Set.Iio (c + 1 / (n + 1))
    have hU : IsOpen U := isOpen_Ioi.inter (isOpen_Iio.preimage hF)
    have hsU : (s : ℝ) ∈ U := by
      refine ⟨hs, ?_⟩
      change F s < _
      rw [show F s = c by
        exact hFval (s : ℝ) s.property ▸ hpathHit]
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_add_of_pos_right _ this
    obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨s, hsU⟩
    have hr : 0 < (r : ℝ) := hrU.1
    have hFr : F r < c + 1 / (n + 1) := hrU.2
    have hEval : conditionedPositiveFutureRationalEvals t p r = F r := by
      rfl
    refine ⟨r, hr, ?_⟩
    simp only [lastExitRationalShift, hEval]
    linarith

/-- For every positive barrier and every deterministic positive time, the probability of strict
rational survival and an actual later level visit is zero. -/
theorem conditionedPositiveFutureAvoidanceTouchEvent_measure_zero
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (t : ℝ≥0) (ht : 0 < t)
    (c : ℝ≥0) (hc : 0 < c) :
    P (conditionedPositiveFutureAvoidanceTouchEvent t c) = 0 := by
  let : IsProbabilityMeasure P := hP.2.1
  have hfact := conditionedPositiveHistory_avoidance_shift_setIntegral
    hP B hB t ht hν c hc brownianPositiveRationalTouchZero
    measurableSet_brownianPositiveRationalTouchZero Set.univ MeasurableSet.univ
  have hshift : Measurable (lastExitRationalShift c) := by
    apply measurable_pi_iff.mpr
    intro r
    exact (measurable_pi_apply r).sub measurable_const
  let shiftedEval : BrownianPath → (ℚ → ℝ) := fun p =>
    lastExitRationalShift c (conditionedPositiveFutureRationalEvals t p)
  let E :=
    conditionedPositiveFutureRationalAvoidance t c ∩
      shiftedEval ⁻¹' brownianPositiveRationalTouchZero
  have hE := (MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate t c)).inter (measurableSet_brownianPositiveRationalTouchZero.preimage
      (hshift.comp (measurable_conditionedPositiveFutureRationalEvals t)))
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by
    conv at hfact => lhs; equals P.real E =>
      rw [setIntegral_univ]
      have hfun : (fun p =>
          (conditionedPositiveFutureRationalAvoidance t c).indicator
            (fun p => lastExitShiftedFutureTest c
              brownianPositiveRationalTouchZero
              (conditionedPositiveFutureRationalEvals t p)) p) =
          E.indicator (fun _ => 1) := by
        funext p
        by_cases hp : p ∈ conditionedPositiveFutureRationalAvoidance t c
        · by_cases hq : shiftedEval p ∈ brownianPositiveRationalTouchZero
          · simp [E, shiftedEval, lastExitShiftedFutureTest,
              hp, hq]
          · simp [E, shiftedEval, lastExitShiftedFutureTest,
              hp, hq]
        · simp [E, hp]
      rw [hfun]
      exact integral_indicator_one hE
    conv at hfact => rhs; equals 0 =>
      rw [setIntegral_univ]
      conv_lhs => arg 2; equals fun _ => (0 : ℝ) =>
        funext p
        by_cases hcx : c < conditionedPositiveStateAt t p
        · have hzero := brownianUpperConditionedReferenceFutureKernel_measure_touchZero
            B hB ν (conditionedPositiveStateAt t p - (c : ℝ)) hν (sub_pos.mpr hcx)
          conv_lhs => arg 2; equals 0 =>
            rw [measureReal_def, hzero]
            simp
          rw [mul_zero]
        · simp [lastExitAvoidanceFactor, hcx]
      rw [integral_zero]
    exact hfact)

/-!
# Last-exit cell history events

The event that the path visits the barrier on a compact deterministic interval is measurable
with respect to the raw history at its right endpoint. This makes the deterministic-time
avoidance factorization applicable to dyadic last-exit cells.
-/

/-- A positive conditioned path visits `c` in the closed interval `[a,b]`. -/
def conditionedPositiveHistoryHitsOnInterval (a b c : ℝ≥0) : Set BrownianPath :=
  {p | ∃ u : ℝ≥0, a ≤ u ∧ u ≤ b ∧ conditionedPositiveStateAt u p = c}

/-- A compact-interval barrier hit is determined measurably by the history through its right
endpoint. -/
theorem measurableSet_conditionedPositiveHistoryHitsOnInterval
    (a b c : ℝ≥0) :
    MeasurableSet[conditionedPositiveNaturalFiltration b]
      (conditionedPositiveHistoryHitsOnInterval a b c) := by
  let K := {u : ℝ // a ≤ u ∧ u ≤ b}
  let τ : K → ℝ≥0 := fun u => ⟨u.1, le_trans a.property u.2.1⟩
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp
      (isCompact_Icc)
  let : MeasurableSpace BrownianPath := conditionedPositiveNaturalFiltration b
  let segment : BrownianPath → C(K, ℝ) := fun p =>
    ⟨fun u => conditionedPositiveStateAt (τ u) p,
      (p.continuous.neg).comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  let H : Set C(K, ℝ) := {f | ∃ u : K, f u = c}
  let V : Set C(K, ℝ) := {f | MapsTo f Set.univ ({(c : ℝ)}ᶜ)}
  have hHV : H = Vᶜ := by
    ext f
    simp [H, V, MapsTo, Set.mem_compl_iff]
  conv => rhs; equals segment ⁻¹' H =>
    ext p
    constructor
    · rintro ⟨u, hau, hub, hval⟩
      refine ⟨⟨u, by
        constructor
        · exact_mod_cast hau
        · exact_mod_cast hub⟩, ?_⟩
      assumption
    · rintro ⟨u, hval⟩
      refine ⟨τ u, ?_, ?_, ?_⟩
      · apply NNReal.coe_le_coe.mp
        exact u.2.1
      · apply NNReal.coe_le_coe.mp
        exact u.2.2
      · assumption
  exact (hHV ▸ (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
    (isOpen_compl_iff.mpr isClosed_singleton)).isClosed_compl).measurableSet.preimage (by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    apply Measurable.of_comap_le
    refine le_iSup_of_le _ (le_iSup_of_le ?_ le_rfl)
    apply NNReal.coe_le_coe.mp
    exact u.2.2)

/-- The deterministic-time past/future factorization applies to a compact-interval barrier hit.
The future avoidance and rational-future test are both taken strictly after the deterministic
right endpoint. -/
theorem conditionedPositiveHistory_intervalHit_avoidance_shift_setIntegral
    {ν : ℝ} {P : Measure BrownianPath} [IsFiniteMeasure P]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (B : Measure BrownianPath) [SFinite B]
    (hB : IsBrownianReal (fun t p => p t) B)
    (a b : ℝ≥0) (hb : 0 < b) (hν : 0 < ν)
    (c : ℝ≥0) (hc : 0 < c)
    (C : Set (ℚ → ℝ)) (hC : MeasurableSet C) :
    (∫ p in conditionedPositiveHistoryHitsOnInterval a b c,
      (conditionedPositiveFutureRationalAvoidance b c).indicator
        (fun p => lastExitShiftedFutureTest (c : ℝ) C
          (conditionedPositiveFutureRationalEvals b p)) p ∂P) =
      (∫ p in conditionedPositiveHistoryHitsOnInterval a b c,
        lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt b p) *
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt b p - c)).real C ∂P) := conditionedPositiveHistory_avoidance_shift_setIntegral
    hP B hB b hb hν c hc C hC (conditionedPositiveHistoryHitsOnInterval a b c)
    (measurableSet_conditionedPositiveHistoryHitsOnInterval a b c)

/-!
# Late-time rational survival probability

The full-history avoidance identity identifies the probability of staying above a fixed level at
all positive rational future offsets with the mean Doob avoidance factor.
-/

/-- The rational future survival event has probability equal to the mean deterministic-time
avoidance factor. -/
theorem conditionedPositiveFutureRationalAvoidance_realMeasure_eq_integral_factor
    {ν : ℝ} {P B : Measure BrownianPath}
    [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (t : ℝ≥0) (ht : 0 < t)
    (c : ℝ≥0) (hc : 0 < c) :
    P.real (conditionedPositiveFutureRationalAvoidance t c) =
      ∫ p, lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) ∂P := by
  let : IsProbabilityMeasure P := hP.2.1
  let E := conditionedPositiveFutureRationalAvoidance t c
  have hleft :
      (∫ p in Set.univ,
        E.indicator (fun p => lastExitShiftedFutureTest c Set.univ
          (conditionedPositiveFutureRationalEvals t p)) p ∂P) = P.real E := by
    rw [setIntegral_univ]
    conv_lhs => rhs; ext p; simp [lastExitShiftedFutureTest]
    refine Eq.trans ?_ (integral_indicator_one (MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate t c)))
    congr 1
  have hmass (p : BrownianPath) :
      lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt t p) *
        (brownianUpperConditionedReferenceFutureKernel B ν hν
          (conditionedPositiveStateAt t p - c)).real Set.univ =
        lastExitAvoidanceFactor ν (c : ℝ) (conditionedPositiveStateAt t p) := by
    by_cases hcx : c < conditionedPositiveStateAt t p
    · have hx := sub_pos.mpr hcx
      have : IsProbabilityMeasure
          (brownianBelowConditionedLaw B ν
            (conditionedPositiveStateAt t p - c)) :=
        isProbabilityMeasure_brownianBelowConditionedLaw B hB ν
          _ hν hx
      have : IsProbabilityMeasure
          (brownianUpperConditionedReferenceFutureKernel B ν hν
            (conditionedPositiveStateAt t p - (c : ℝ))) := by
        rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned
          B ν (conditionedPositiveStateAt t p - (c : ℝ)) hν hx]
        infer_instance
      simp
    · simp [lastExitAvoidanceFactor, hcx]
  rw [← hleft, conditionedPositiveHistory_avoidance_shift_setIntegral
    hP B hB t ht hν c hc Set.univ MeasurableSet.univ
    Set.univ MeasurableSet.univ]
  rw [setIntegral_univ]
  apply integral_congr_ae
  exact ae_of_all P hmass

/-!
# Finite nonempty level-hit sets for the conditioned entrance path

The rational survival probability tends to one at large deterministic times. Atomlessness removes
the possible rational-survival tangency, so visits after a deterministic time have probability at
most the survival complement. This proves the level-hit set is bounded. The one-time tail and
continuity from the entrance value prove it is nonempty.
-/

/-- A visit to `-c` strictly after deterministic time `t`. -/
def negativeLevelHitAfter (t : ℝ≥0) (c : ℝ) : Set BrownianPath :=
  {p | ∃ u : ℝ≥0, t < u ∧ p u = -c}

/-- For every positive barrier, the conditioned path hits the level and has no visits arbitrarily
late, almost surely. These are exactly the path hypotheses required by the dyadic last-exit limit. -/
theorem ae_negativeConditionedLevelHitSet_nonempty_bddAbove
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (c : ℝ≥0) (hc : 0 < c) :
    ∀ᵐ p ∂P,
      ({u : ℝ≥0 | p u = -(c : ℝ)}).Nonempty ∧
        BddAbove {u : ℝ≥0 | p u = -(c : ℝ)} := by
  /- Visits after large deterministic times have probability tending to zero. -/
  have negativeLevelHitAfter_nat_realMeasure_tendsto_zero :
      Tendsto (fun n =>
        P.real (negativeLevelHitAfter (n + 1 : ℕ) c)) atTop (𝓝 0) := by
    have negativeLevelHitAfter_realMeasure_le_complementAvoidance (t : ℝ≥0) (ht : 0 < t) (c : ℝ≥0)
        (hc : 0 < c) :
        P.real (negativeLevelHitAfter t c) ≤
          1 - P.real (conditionedPositiveFutureRationalAvoidance t c) := by
      let : IsProbabilityMeasure P := hP.2.1
      have hTouch := conditionedPositiveFutureAvoidanceTouchEvent_measure_zero
        hP hB hν t ht c hc
      refine le_of_le_of_eq (b := P.real (conditionedPositiveFutureRationalAvoidance t c)ᶜ +
        P.real (conditionedPositiveFutureAvoidanceTouchEvent t c)) ?_ ?_
      · exact le_trans (measureReal_mono (by
          intro p hp
          by_cases hpavoid : p ∈ conditionedPositiveFutureRationalAvoidance t c
          · right
            exact conditionedPositiveFutureAvoidance_hit_implies_touch t c p hpavoid hp
          · left
            exact hpavoid)) (measureReal_union_le _ _)
      rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).2 hTouch, add_zero, measureReal_compl (by
        exact MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate t c)), probReal_univ]
    have hbound (n : ℕ) := negativeLevelHitAfter_realMeasure_le_complementAvoidance ((n + 1 : ℕ) : ℝ≥0) (by positivity) c hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by
        /- The rational future survival probability tends to one at large deterministic times. -/
        have conditionedPositiveFutureRationalAvoidance_realMeasure_tendsto_one_atTop :
            Tendsto (fun t =>
              P.real (conditionedPositiveFutureRationalAvoidance t c)) atTop (𝓝 1) := by
          apply (tendsto_integral_lastExitAvoidanceFactor_atTop hP hν _ hc).congr'
          filter_upwards [eventually_gt_atTop 0] with t ht
          simpa [conditionedPositiveStateAt] using
            (conditionedPositiveFutureRationalAvoidance_realMeasure_eq_integral_factor
              hP hB hν t (by exact_mod_cast ht) c hc).symm
        simpa using
          ((tendsto_const_nhds : Tendsto (fun _ => (1 : ℝ)) atTop (𝓝 1)).sub ((conditionedPositiveFutureRationalAvoidance_realMeasure_tendsto_one_atTop).comp ((tendsto_natCast_atTop_atTop :
              Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop).comp
                (tendsto_add_atTop_nat 1)))))
      (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      (Filter.Eventually.of_forall hbound)
  let : IsProbabilityMeasure P := hP.2.1
  have htail :=
    (conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop
      hP hν _ hc).comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1))
  let low (n : ℕ) : Set BrownianPath :=
    {p | -p (n + 1 : ℕ) ≤ c}
  let emptyHit : Set BrownianPath :=
    {p | ¬ ({u : ℝ≥0 | p u = -c}).Nonempty}
  let badStart : Set BrownianPath := {p | p 0 ≠ 0}
  have hemptySubset (n : ℕ) : emptyHit ⊆ low n ∪ badStart := by
    intro p hpempty
    by_cases hp0 : p 0 = 0
    · by_cases hlow : p ∈ low n
      · exact Or.inl hlow
      · have hhigh : c < -p (n + 1 : ℕ) := by
          have hnot : ¬ -p (n + 1 : ℕ) ≤ c := by
            assumption
          exact lt_of_not_ge hnot
        let f : ℝ≥0 → ℝ := fun u => -p u
        obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc
          (f := f) zero_le
          (p.continuous.neg.continuousOn) ⟨(by
            change -p 0 ≤ _
            simp [hp0]), hhigh.le⟩
        exact False.elim (hpempty ⟨u, (by
          have hneg := congrArg (fun x : ℝ => -x) hfu
          simpa [f] using hneg)⟩)
    · exact Or.inr hp0
  have hemptyBound (n : ℕ) : P.real emptyHit ≤ P.real (low n) := by
    refine le_of_le_of_eq (b := P.real (low n) + P.real badStart) ?_ ?_
    · exact le_trans (measureReal_mono (hemptySubset n)) (measureReal_union_le _ _)
    conv_lhs => rhs; rw [measureReal_def, show P badStart = 0 by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hP.2.2.1] with p hp0
      simp [badStart, hp0]]; simp
    rw [add_zero]
  have hemptyReal :=
    tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        htail
        (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
        (Filter.Eventually.of_forall hemptyBound))
  have hempty :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hemptyReal
  let unboundedHit : Set BrownianPath :=
    {p | ¬ BddAbove {u : ℝ≥0 | p u = -c}}
  have hunboundedBound (n : ℕ) :
      P.real unboundedHit ≤
        P.real (negativeLevelHitAfter (n + 1 : ℕ) c) := by
    have hsubset : unboundedHit ⊆
        negativeLevelHitAfter (n + 1 : ℕ) c := by
      intro p hp
      by_contra hnot
      have hbdd :=
        (brownianPath_levelHits_bddAbove_iff p c).2 ⟨n + 1, (by assumption)⟩
      exact hp hbdd
    exact measureReal_mono hsubset (measure_ne_top _ _)
  have hunboundedReal :=
    tendsto_nhds_unique (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => P.real unboundedHit) atTop (𝓝 (P.real unboundedHit)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
        (negativeLevelHitAfter_nat_realMeasure_tendsto_zero)
        (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
        (Filter.Eventually.of_forall hunboundedBound))
  have hunbounded :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hunboundedReal
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hempty), (measure_eq_zero_iff_ae_notMem.mp hunbounded)] with p hpempty hpbdd
  exact ⟨(by simpa [emptyHit] using hpempty), (by simpa [unboundedHit] using hpbdd)⟩

/-!
# The dyadic endpoint state converges to the barrier

At each mesh level the endpoint is deterministic on the last-exit cell. For paths with an
attained finite last exit, continuity makes the conditioned state at those endpoints converge to
the barrier. This is the pathwise concentration input for the entrance-kernel limit.
-/

/-- Along the dyadic right endpoints of a finite last exit, the positive-coordinate state minus
the barrier tends to zero. -/
theorem conditionedPositiveStateAt_dyadicLastExit_sub_tendsto_zero
    (p : BrownianPath) (c : ℝ)
    (hnonempty : ({u : ℝ≥0 | p u = -c}).Nonempty)
    (hbounded : BddAbove {u : ℝ≥0 | p u = -c}) :
    Tendsto
      (fun n => conditionedPositiveStateAt
        (dyadicLastExitCeilingTime n (negativeLastExitTime p c)) p - c)
      atTop (𝓝 0) := by
  have hstate : Tendsto
      (fun n => conditionedPositiveStateAt
        (dyadicLastExitCeilingTime n (negativeLastExitTime p c)) p)
      atTop (𝓝 c) := by
    /- Evaluating a continuous path at the deterministic dyadic ceilings of its finite last exit
converges to the barrier value at the last exit. -/
    have continuousPath_dyadicLastExitCeiling_eval_tendsto :
        Tendsto
          (fun n => p (dyadicLastExitCeilingTime n (negativeLastExitTime p c)))
          atTop (𝓝 (-c)) := by
      let L := negativeLastExitTime p c
      have hlast : p L = -c := negativeLastExitTime_mem_of_nonempty_bddAbove p c
        hnonempty hbounded
      let F : ℝ → ℝ := fun x => p ⟨max x 0, le_max_right x 0⟩
      have hF : Continuous F := by
        apply p.continuous.comp
        exact (continuous_max.comp (continuous_id.prodMk continuous_const)).subtype_mk
          _
      have hFL : F L = p L := by
        unfold F
        congr 1
        exact Subtype.ext (max_eq_left L.property)
      have hcomp : Tendsto (fun n => F (dyadicLastExitCeilingTime n L))
          atTop (𝓝 (p L)) := by
        exact hFL.symm ▸ (hF.tendsto L).comp (dyadicLastExitCeilingTime_coe_tendsto L)
      have heval (n : ℕ) :
          F (dyadicLastExitCeilingTime n L) =
            p (dyadicLastExitCeilingTime n L) := by
        unfold F
        congr 1
        exact Subtype.ext (max_eq_left (dyadicLastExitCeilingTime n L).property)
      simpa [hlast, heval] using hcomp
    simpa [conditionedPositiveStateAt, neg_neg] using (continuousPath_dyadicLastExitCeiling_eval_tendsto).neg
  simpa using hstate.sub
    (tendsto_const_nhds : Tendsto (fun _ => c) atTop (𝓝 c))

/-!
# The conditioned path stays above the barrier after its last exit

The entrance state escapes every fixed lower interval in probability at deterministic integer
times. Thus it cannot stay below a fixed level forever. Combined with continuity and the finite
last-exit property, this determines the side of the barrier occupied after the last exit.
-/

/-- The positive coordinate lies below `c` at all sufficiently late positive integer times. -/
def conditionedPositiveEventuallyBelow (c : ℝ) : Set BrownianPath :=
  {p | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → -(p ((n + 1 : ℕ) : ℝ≥0)) ≤ c}

private def conditionedPositiveBelowAfter (c : ℝ) (N : ℕ) : Set BrownianPath :=
  {p | ∀ n : ℕ, N ≤ n → -(p ((n + 1 : ℕ) : ℝ≥0)) ≤ c}

/-- Deterministic-time entrance tails rule out being below a fixed positive level eventually. -/
theorem conditionedPositiveEventuallyBelow_measure_zero
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hν : 0 < ν) (c : ℝ) (hc : 0 < c) :
    P (conditionedPositiveEventuallyBelow c) = 0 := by
  let : IsProbabilityMeasure P := hP.2.1
  have hzero (N : ℕ) : P (conditionedPositiveBelowAfter c N) = 0 := by
    have hbound : ∀ᶠ n : ℕ in atTop, P.real (conditionedPositiveBelowAfter c N) ≤
        P.real {p | -p (n + 1 : ℕ) ≤ c} := by
      filter_upwards [eventually_ge_atTop N] with n hn
      exact measureReal_mono (fun p hp => hp n hn)
    have hreal := tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      ((conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop hP hν c hc).comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1)))
      (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      hbound)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hreal
  have heq : conditionedPositiveEventuallyBelow c =
      ⋃ N : ℕ, conditionedPositiveBelowAfter c N := by
    ext p
    simp [conditionedPositiveEventuallyBelow, conditionedPositiveBelowAfter]
  simpa [heq] using measure_iUnion_null hzero

/-- Almost surely, every time strictly after the last visit to `-c` has positive coordinate
strictly above `c`. The proof uses only deterministic-time tails and path continuity. -/
theorem ae_negativeConditionedPath_above_after_lastExit
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (c : ℝ≥0) (hc : 0 < c) :
    ∀ᵐ p ∂P, ∀ t : ℝ≥0,
      negativeLastExitTime p c < t → c < -p t := by
  filter_upwards [(ae_negativeConditionedLevelHitSet_nonempty_bddAbove
    hP hB hν c hc), (measure_eq_zero_iff_ae_notMem.mp (conditionedPositiveEventuallyBelow_measure_zero hP hν _ hc))] with p hp hpn
  rcases hp with ⟨hnonempty, hbounded⟩
  have hnohit : ∀ u : ℝ≥0, negativeLastExitTime p c < u →
      p u ≠ -c := by
    intro u hu hpu
    exact (not_le_of_gt hu) (le_csSup hbounded hpu)
  intro t ht
  by_contra hnot
  have hlt : -p t < c := by
    by_contra heq
    exact hnohit t ht (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  apply hpn
  refine ⟨N, fun n hn => ?_⟩
  let T := ((n + 1 : ℕ) : ℝ≥0)
  have htT : t ≤ T := by
    apply NNReal.coe_le_coe.mp
    dsimp [T]
    exact hN.le.trans (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))
  by_contra hT
  let f : ℝ≥0 → ℝ := fun s => -p s
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc
    (a := t) (f := f) htT p.continuous.neg.continuousOn
    ⟨hlt.le, (lt_of_not_ge hT).le⟩
  exact hnohit u (lt_of_lt_of_le ht hu.1) (by
    have hneg := congrArg (fun x : ℝ => -x) hfu
    simpa [f] using hneg)

/-!
# Last-exit cells are deterministic-time hit-and-avoid events

For a deterministic interval `[a,b)`, the event that the last visit to the barrier lies in that
interval agrees almost surely with a visit during the interval followed by strict rational
avoidance after `b`. The last exit itself is used only to index a cell; all conditioning is at `b`.
-/

/-- The event that the last visit to `-c` lies in the deterministic half-open interval `[a,b)`. -/
def negativeConditionedLastExitTimeCell (a b c : ℝ≥0) : Set BrownianPath :=
  {p | negativeLastExitTime p (c : ℝ) ∈ Set.Ico a b}

/-- The last-exit cell event is measurable on continuous path space. -/
theorem measurableSet_negativeConditionedLastExitTimeCell
    (a b c : ℝ≥0) :
    MeasurableSet (negativeConditionedLastExitTimeCell a b c) := by
  have hτ : Measurable (fun p => negativeLastExitTime p c) :=
    measurable_negativeLastExitTime_joint.comp
      ((measurable_const).prodMk measurable_id)
  measurability

/-- Almost surely, a last-exit cell is exactly a deterministic-time history hit followed by
strict rational avoidance of the future. -/
theorem negativeConditionedLastExitTimeCell_ae_eq_historyAvoidance
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (a b c : ℝ≥0)
    (hb : 0 < b) (hc : 0 < c) :
    negativeConditionedLastExitTimeCell a b c =ᵐ[P]
      conditionedPositiveHistoryHitsOnInterval a b c ∩
        conditionedPositiveFutureRationalAvoidance b c := by
  filter_upwards [(ae_negativeConditionedLevelHitSet_nonempty_bddAbove
    hP hB hν c hc), (ae_negativeConditionedPath_above_after_lastExit
    hP hB hν c hc), (ae_conditionedPositiveStateAt_ne hP b hb c), (measure_eq_zero_iff_ae_notMem.mp (conditionedPositiveFutureAvoidanceTouchEvent_measure_zero
      hP hB hν b hb c hc))] with p hp hafter hpneq hpnotouch
  rcases hp with ⟨hnonempty, hbounded⟩
  have hcelliff := negativeLastExitTime_mem_Ico_iff_deterministic_visits
    p _ a b hnonempty hbounded
  have hcellToHitAvoid :
      p ∈ negativeConditionedLastExitTimeCell a b c →
        p ∈ conditionedPositiveHistoryHitsOnInterval a b c ∧
          p ∈ conditionedPositiveFutureRationalAvoidance b c := by
    intro hcell
    have hvisit := hcelliff.mp hcell
    rcases hvisit with ⟨⟨u, hau, hpu⟩, hnohit⟩
    have hub := lt_of_not_ge (hnohit u · hpu)
    have hhistory : p ∈ conditionedPositiveHistoryHitsOnInterval a b c := by
      refine ⟨u, hau, hub.le, ?_⟩
      simpa [conditionedPositiveStateAt] using congrArg Neg.neg hpu
    have havoid : p ∈ conditionedPositiveFutureRationalAvoidance b c := by
      simp only [conditionedPositiveFutureRationalAvoidance, Set.mem_iInter]
      intro q
      by_cases hq : 0 < (q : ℝ)
      · rw [conditionedPositiveFutureAvoidanceCoordinate, dite_eq_left hq]
        change _ < _
        let qTime : ℝ≥0 := ⟨q, hq.le⟩
        let t := b + qTime
        have hLt : negativeLastExitTime p c < t := by
          exact hcell.2.trans (lt_add_of_pos_right b hq)
        have hstate := hafter t hLt
        conv_rhs => equals conditionedPositiveStateAt t p =>
          simp [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath,
            conditionedPositiveStateAt, t, qTime,
            max_eq_left hq.le]
        assumption
      · simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
    exact ⟨hhistory, havoid⟩
  have hhitAvoidToCell :
      p ∈ conditionedPositiveHistoryHitsOnInterval a b c ∩
          conditionedPositiveFutureRationalAvoidance b c →
        p ∈ negativeConditionedLastExitTimeCell a b c := by
    rintro ⟨hhistory, havoid⟩
    have hnohit : ∀ u : ℝ≥0, b ≤ u → p u ≠ -c := by
      intro u hub hpu
      by_cases hEq : u = b
      · subst u
        exact hpneq (by
          simpa [conditionedPositiveStateAt] using congrArg Neg.neg hpu)
      · exact hpnotouch (conditionedPositiveFutureAvoidance_hit_implies_touch b c p havoid
          ⟨u, lt_of_le_of_ne hub (hEq ·.symm), hpu⟩)
    rcases hhistory with ⟨u, hau, hub, hu⟩
    exact hcelliff.mpr ⟨⟨u, hau, (by
      have h := congrArg Neg.neg hu
      simpa [conditionedPositiveStateAt] using h)⟩, hnohit⟩
  grind

/-!
# The deterministic-time last-exit distribution identity

The last exit is at most a deterministic time precisely when the future avoids the level.
The full-history avoidance identity therefore gives the conditional last-exit distribution.
-/

/-- The last-exit CDF event agrees almost surely with strict rational future avoidance. -/
theorem negativeLastExitTime_le_ae_eq_futureAvoidance
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (t c : ℝ≥0)
    (ht : 0 < t) (hc : 0 < c) :
    {p : BrownianPath | negativeLastExitTime p c ≤ t} =ᵐ[P]
      conditionedPositiveFutureRationalAvoidance t c := by
  filter_upwards [(ae_negativeConditionedLevelHitSet_nonempty_bddAbove hP hB hν c hc), (ae_negativeConditionedPath_above_after_lastExit hP hB hν c hc), (measure_eq_zero_iff_ae_notMem.mp (conditionedPositiveFutureAvoidanceTouchEvent_measure_zero hP hB hν t ht c hc))] with p hp hafter hnt
  apply propext
  constructor
  · intro hL
    simp only [conditionedPositiveFutureRationalAvoidance, Set.mem_iInter]
    intro q
    by_cases hq : 0 < (q : ℝ)
    · rw [conditionedPositiveFutureAvoidanceCoordinate, dite_eq_left hq]
      let qTime : ℝ≥0 := ⟨q, hq.le⟩
      have htu : t < t + qTime := lt_add_of_pos_right t hq
      have hstate := hafter _ (lt_of_le_of_lt hL htu)
      simpa [conditionedPositiveFutureRationalEvals, conditionedPositiveFuturePath,
        conditionedPositiveStateAt, qTime, max_eq_left hq.le] using hstate
    · simp [conditionedPositiveFutureAvoidanceCoordinate, hq]
  · intro havoid
    apply (negativeLastExitTime_le_iff_no_future_visit p _ t hp.2).mpr
    intro u htu hpu
    exact hnt (conditionedPositiveFutureAvoidance_hit_implies_touch t c p havoid
      ⟨u, htu, hpu⟩)

/-- Conditional last-exit distribution given the entire history at a deterministic time. -/
theorem conditionedPositiveHistory_condExp_lastExit_le
    {ν : ℝ} {P B : Measure BrownianPath} [IsFiniteMeasure P] [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (t c : ℝ≥0)
    (ht : 0 < t) (hc : 0 < c) :
    P[({p : BrownianPath | negativeLastExitTime p c ≤ t}).indicator
      (fun _ => 1) | conditionedPositiveNaturalFiltration t] =ᵐ[P]
      fun p => lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) := by
  exact (condExp_congr_ae (by
    filter_upwards [(negativeLastExitTime_le_ae_eq_futureAvoidance hP hB hν t c ht hc)] with p hp
    by_cases hL : negativeLastExitTime p c ≤ t
    · have ha := hp ▸ hL
      simp [hL, ha]
    · simp [hL, hp ▸ hL])).trans
    (conditionedPositiveHistory_condExp_rationalFuture_avoidance_probability
      hP B hB t ht hν c hc)

/-!
# Bounded measurable tests for the entrance density limit

The finite Doob densities converge pointwise to the entrance density and both have unit mass.
Their overlap therefore tends to one, which upgrades pointwise convergence to convergence against
every bounded measurable test. This includes arbitrary Borel cylinder events, without a boundary
regularity restriction.
-/

/-- Probability densities converging pointwise transport every bounded measurable test. -/
theorem tendsto_lintegral_probabilityDensity_test
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : ℕ → E → ℝ≥0∞) (g : E → ℝ≥0∞)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hfm : ∀ n, (∫⁻ x, f n x ∂μ) = 1) (hgm : (∫⁻ x, g x ∂μ) = 1)
    (hfg : ∀ x, Tendsto (f · x) atTop (𝓝 (g x)))
    (F : E → ℝ≥0∞) (hF : Measurable F)
    (K : ℝ≥0∞) (hK : K ≠ ∞) (hbound : ∀ x, F x ≤ K) :
    Tendsto (fun n => ∫⁻ x, f n x * F x ∂μ) atTop
      (𝓝 (∫⁻ x, g x * F x ∂μ)) := by
  let A : ℕ → E → ℝ≥0∞ := fun n x => min (f n x) (g x)
  have hA (n : ℕ) : Measurable (A n) := (hf n).min hg
  have hAm (n : ℕ) : (∫⁻ x, A n x ∂μ) ≠ ∞ := ne_top_of_le_ne_top
    (hgm ▸ ENNReal.one_ne_top) (lintegral_mono (fun x => min_le_right _ _))
  have hAlim (x : E) : Tendsto (A · x) atTop (𝓝 (g x)) := by
    simpa using (hfg x).min (tendsto_const_nhds (x := g x))
  have hKg : Measurable (fun x => K * g x) := measurable_const.mul hg
  have hKgfin : (∫⁻ x, K * g x ∂μ) ≠ ∞ := by
    rw [lintegral_const_mul K hg, hgm, mul_one]
    exact hK
  have hAP (n : ℕ) : Measurable (fun x => A n x * F x) := (hA n).mul hF
  have hT : Tendsto (fun n => ∫⁻ x, A n x * F x ∂μ) atTop
      (𝓝 (∫⁻ x, g x * F x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence _ hAP ?_
      hKgfin ?_
    · intro n
      exact ae_of_all _ (fun x =>
        (mul_le_mul' (min_le_right _ _) (hbound x)).trans_eq (mul_comm _ _))
    · filter_upwards [ae_lt_top hg (hgm ▸ ENNReal.one_ne_top)] with x hx
      exact ENNReal.Tendsto.mul (hAlim x)
        (Or.inr (ne_top_of_le_ne_top hK (hbound x)))
        tendsto_const_nhds
        (Or.inr hx.ne)
  have hres : Tendsto (fun n => K * (1 - ∫⁻ x, A n x ∂μ)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.sub (tendsto_const_nhds) (hgm.symm ▸ tendsto_lintegral_of_dominated_convergence g hA
        (fun n => ae_of_all _ (fun x => min_le_right _ _))
        (hgm ▸ ENNReal.one_ne_top) (ae_of_all _ hAlim))
        (Or.inl ENNReal.one_ne_top)) (Or.inr hK)
    simpa only [tsub_self, mul_zero] using hh
  have hupper (n : ℕ) : (∫⁻ x, f n x * F x ∂μ) ≤
      (∫⁻ x, A n x * F x ∂μ) + K * (1 - ∫⁻ x, A n x ∂μ) := by
    conv_lhs => rhs; equals (fun x => A n x * F x + (f n x - A n x) * F x) =>
      funext x
      rw [← add_mul, add_tsub_cancel_of_le (min_le_left _ _)]
    rw [lintegral_add_left (hAP n)]
    apply add_le_add le_rfl
    refine le_of_le_of_eq (lintegral_mono (fun x =>
      (mul_le_mul' le_rfl (hbound x)).trans_eq (mul_comm _ _))) ?_
    have hm : Measurable (fun x => f n x - A n x) := (hf n).sub (hA n)
    rw [lintegral_const_mul K hm,
      lintegral_sub (hA n) (hAm n)
        (ae_of_all _ (fun x => min_le_left _ _)), hfm n]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT (by simpa using hT.add hres)
    (fun n => lintegral_mono (fun x =>
      mul_le_mul' (min_le_left _ _) le_rfl)) hupper

/-- The finite Doob density converges to the entrance density against any bounded measurable
test along positive starting states tending to zero. -/
theorem brownianDoobFinitePDF_lintegral_tendsto_entrance_test
    (P Q : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i)
    (xs : ℕ → ℝ) (hxs : ∀ k, 0 < xs k) (hxlim : Tendsto xs atTop (𝓝 0))
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (K : ℝ≥0∞) (hK : K ≠ ∞) (hbound : ∀ ys, F ys ≤ K) :
    Tendsto
      (fun k => ∫⁻ ys, brownianDoobFinitePDF ν n ds (xs k) ys * F ys
        ∂volume)
      atTop
      (𝓝 (∫⁻ ys, brownianEntranceFinitePDF ν n ds ys * F ys
        ∂volume)) := by
  exact tendsto_lintegral_probabilityDensity_test
    _
    _
    _
    (fun k => measurable_brownianDoobFinitePDF ν hν n ds hds _ (hxs k))
    (measurable_brownianEntranceFinitePDF ν hν n ds hds)
    (fun k => lintegral_brownianDoobFinitePDF_one P hB ν hν n ds hds
      _ (hxs k))
    (lintegral_brownianEntranceFinitePDF_one Q ν hν hQ n ds hds)
    (fun ys => (brownianDoobFinitePDF_tendsto_entrance ν hν n ds hds ys).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Filter.Eventually.of_forall hxs⟩))
    F hF K hK hbound

end DOZZ.Proofs
