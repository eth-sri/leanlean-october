/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitDyadicMixture
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Finite rational projections of the post-last-exit path

The dyadic cell mixture converges on every measurable finite rational projection. The selected
continuous paths themselves converge pointwise in path space, so the limiting post-last-exit path
has the same finite rational projection law as the entrance density.
-/

private theorem tendsto_map_of_ae_pointwise
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (Q : ProbabilityMeasure Ω) (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hlim : ∀ᵐ ω ∂(Q : Measure Ω),
      Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => Q.map (f n)) atTop (𝓝 (Q.map g)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  have hmap (n : ℕ) :
      (∫ x, test x ∂(Q.map (f n) : Measure E)) =
        ∫ ω, test (f n ω) ∂(Q : Measure Ω) :=
    integral_map (hf n).aemeasurable test.continuous.measurable.aestronglyMeasurable
  have hmapg :
      (∫ x, test x ∂(Q.map g : Measure E)) =
        ∫ ω, test (g ω) ∂(Q : Measure Ω) :=
    integral_map hg.aemeasurable test.continuous.measurable.aestronglyMeasurable
  simp_rw [hmap, hmapg]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖test‖)
  · intro n
    exact (test.continuous.measurable.comp (hf n)).aestronglyMeasurable
  · fun_prop
  · intro n
    exact ae_of_all _ fun ω => test.norm_coe_le_norm _
  · exact hlim.mono fun ω => test.continuous.continuousAt.tendsto.comp

/-- Every measurable finite projection at positive rational offsets of the post-last-exit path
has the conditioned entrance law. -/
theorem negativeConditionedPostLastExit_positiveRationalProjection
    {ν c : ℝ} {P B Q : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (hν : 0 < ν) (hc : 0 < c)
    (n : ℕ) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) :
    (P.map (fun p i => -(negativeConditionedPostLastExitPath c p
        (Real.toNNReal (offsets i : ℝ))))) =
      volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i)))) := by
  classical
  let := hP.2.1
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds : Fin n → ℝ≥0 := brownianFirstHitElapsed n ts
  have hts0 : ∀ i, 0 < ts i := fun i => Real.toNNReal_pos.mpr (hoff i)
  have htime (i : Fin n) :
      ⟨(offsets i), (hoff i).le⟩ = ts i := by
    apply Subtype.ext
    simp [ts, Real.coe_toNNReal _ (hoff i).le]
  let M := volume.withDensity (brownianEntranceFinitePDF ν n ds)
  have hMprob : IsProbabilityMeasure M := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa only [setLIntegral_univ] using
      lintegral_brownianEntranceFinitePDF_one Q ν hν hQ n ds (brownianFirstHitElapsed_pos n ts hts0 (by
        intro i j hij
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le,
          Real.coe_toNNReal _ (hoff j).le]
        exact_mod_cast hmono hij))
  let μ : ProbabilityMeasure (Fin n → ℝ) := ⟨M, hMprob⟩
  let f : BrownianPath → Fin n → ℝ := fun p i =>
    -negativeConditionedPostLastExitPath c p (ts i)
  let fdyad : ℕ → BrownianPath → Fin n → ℝ := fun k p i =>
    dyadicPositiveLastExitRationalEvals k c p (offsets i)
  have hfdyad : ∀ k, Measurable (fdyad k) := by
    intro k
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (offsets i)).comp
      (measurable_dyadicPositiveLastExitRationalEvals k c)
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((ContinuousMap.measurable_eval (ts i)).comp
      (measurable_negativeConditionedPostLastExitPath c)).neg
  let μdyad : ℕ → ProbabilityMeasure (Fin n → ℝ) := fun k =>
    ProbabilityMeasure.map ⟨P, hP.2.1⟩
      (fdyad k)
  let μpost :=
    ProbabilityMeasure.map ⟨P, hP.2.1⟩ f
  have hpoint : ∀ p, Tendsto (fdyad · p) atTop (𝓝 (f p)) := by
    intro p
    /- The dyadic path approximation converges continuously to the literal recentered post-last-exit
path, for every input continuous path. -/
    have hpath :
        Tendsto (dyadicLastExitPathApproximation · c p) atTop
          (𝓝 (negativeConditionedPostLastExitPath c p)) := by
      let τ := negativeLastExitTime p c
      have htimeReal := dyadicLastExitCeilingTime_coe_tendsto τ
      have htime :=
        NNReal.tendsto_coe.mp htimeReal
      have hpair : Tendsto
          (fun n => (dyadicLastExitCeilingTime n τ, p)) atTop (𝓝 (τ, p)) :=
        htime.prodMk_nhds tendsto_const_nhds
      have hcont : Tendsto
          (fun n => shiftPathAddConstant c (dyadicLastExitCeilingTime n τ, p))
          atTop (𝓝 (shiftPathAddConstant c (τ, p))) :=
        (continuous_shiftPathAddConstant c).continuousAt.tendsto.comp hpair
      assumption
    apply tendsto_pi_nhds.mpr
    intro i
    have heval : (fdyad · p i) =
        fun k => -dyadicLastExitPathApproximation k c p (ts i) := by
      funext k
      simp [fdyad, dyadicPositiveLastExitRationalEvals, brownianPathRationalEvals,
        max_eq_left (hoff i).le, htime i]
    exact (continuous_eval_const (ts i)).neg.continuousAt.tendsto.comp hpath
  have hprobEvent (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
      Tendsto (μdyad · A) atTop (𝓝 (μ A)) := by
    have hpre (k : ℕ) : fdyad k ⁻¹' A =
        dyadicPositiveLastExitRationalEvent k c
          {y | (fun i => y (offsets i)) ∈ A} := by
      ext p
      rfl
    have hreal : Tendsto
        (fun k => ((μdyad k : Measure (Fin n → ℝ)) A).toReal)
        atTop (𝓝 ((M A).toReal)) := by
      have heq (k : ℕ) :
          ((μdyad k : Measure (Fin n → ℝ)) A).toReal =
            P.real (dyadicPositiveLastExitRationalEvent k c
              {y | (fun i => y (offsets i)) ∈ A}) := by
        conv_lhs => rhs; equals P (fdyad k ⁻¹' A) =>
          change (P.map (fdyad k)) A = _
          rw [Measure.map_apply (hfdyad k) hA]
        rw [hpre]
        rfl
      simpa [M, ds] using Tendsto.congr'
        (Filter.Eventually.of_forall fun k => (heq k).symm) (negativeConditionedDyadicLastExit_finiteProjection_tendsto_entrance
          hP hB hν hQ ⟨c, hc.le⟩ hc n offsets hoff hmono A hA)
    have hfinite : ∀ k, (μdyad k : Measure (Fin n → ℝ)) A ≠ ∞ :=
      fun k => measure_ne_top _ _
    have hnn := (ENNReal.tendsto_toNNReal_iff (measure_ne_top M A) hfinite).2 ((ENNReal.tendsto_toReal_iff hfinite (measure_ne_top M A)).mp hreal)
    exact hnn
  have hweak : Tendsto μdyad atTop (𝓝 μ) := by
    apply IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
      (S := {U : Set (Fin n → ℝ) | @IsOpen (Fin n → ℝ) inferInstance U})
    · intro U hU V hV hne
      change IsOpen U at hU
      change IsOpen V at hV
      exact hU.inter hV
    · intro U hU
      change IsOpen U at hU
      exact hU.measurableSet
    · intro U hU x hx
      change IsOpen U at hU
      exact ⟨U, hU, hU.mem_nhds hx, Subset.rfl⟩
    · intro U hU
      change IsOpen U at hU
      exact hprobEvent U hU.measurableSet
  have hdsEq : ds = brownianFirstHitElapsed n
      (fun i => Real.toNNReal (offsets i)) := rfl
  have hμeq' :=
    congrArg (fun R : ProbabilityMeasure (Fin n → ℝ) => (R : Measure (Fin n → ℝ))) (tendsto_nhds_unique (tendsto_map_of_ae_pointwise ⟨P, hP.2.1⟩ fdyad f hfdyad hf
      (Filter.Eventually.of_forall hpoint)) hweak)
  assumption

/-- The finite positive rational projections of any conditioned path law are the same
entrance-density measures used by the dyadic mixture. -/
theorem negativeConditionedLaw_positiveRationalProjection
    {ν : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P) (hν : 0 < ν)
    {n : ℕ} (hn : 0 < n) (offsets : Fin n → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) :
    P.map (fun p i => -p (Real.toNNReal (offsets i))) =
      volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i)))) := by
  classical
  let ts : Fin n → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds := brownianFirstHitElapsed n ts
  have hts0 : ∀ i, 0 < ts i := fun i => Real.toNNReal_pos.mpr (hoff i)
  have htsmono : StrictMono ts := by
    intro i j hij
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le,
      Real.coe_toNNReal _ (hoff j).le]
    exact_mod_cast hmono hij
  have hpdf (x : Fin n → ℝ) :
      brownianEntranceFinitePDF ν n ds x =
        ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
          (List.ofFn fun i => ts i) (List.ofFn x))) := by
    rw [brownianEntranceFinitePDF_eq_conditionedPositiveFDDDensity ν hν n ds (brownianFirstHitElapsed_pos n ts hts0 htsmono) x, show brownianFirstHitTimes n ds = ts by
      cases n with
      | zero => simp at hn
      | succ m => exact brownianFirstHitTimes_elapsed m ts htsmono.monotone]
    simp
  rw [negativeConditionedLaw_positiveFDD hP n hn ts hts0 htsmono, show brownianEntranceFinitePDF ν n ds = fun x =>
          ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity ν
            (List.ofFn fun i => (ts i : ℝ)) (List.ofFn fun i => x i))) from funext hpdf]

private def postLastExitPositiveRationalEvals (p : BrownianPath) :
    {q : ℚ // 0 < (q : ℝ)} → ℝ := fun q =>
  -(p ⟨(q.val : ℝ), q.property.le⟩)

private def postLastExitRationalEvalRect
    (I : Finset {q : ℚ // 0 < (q : ℝ)})
    (S : {q : ℚ // 0 < (q : ℝ)} → Set ℝ) : Set BrownianPath :=
  {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q}

private def postLastExitRationalEvalRectangles : Set (Set BrownianPath) :=
  {A | ∃ I S, (∀ q, MeasurableSet (S q)) ∧
    A = postLastExitRationalEvalRect I S}

private theorem measurable_postLastExitPositiveRationalEvals :
    Measurable postLastExitPositiveRationalEvals := by
  apply measurable_pi_iff.mpr
  intro q
  let t : ℝ≥0 := ⟨q.val, q.property.le⟩
  exact (ContinuousMap.measurable_eval t).neg

private theorem postLastExitRationalEvalRectangles_piSystem :
    IsPiSystem postLastExitRationalEvalRectangles := by
  intro A hA B hB hne
  rcases hA with ⟨I, S, hS, rfl⟩
  rcases hB with ⟨J, T, hT, rfl⟩
  let U : {q : ℚ // 0 < (q : ℝ)} → Set ℝ := fun q =>
    (if q ∈ I then S q else Set.univ) ∩ (if q ∈ J then T q else Set.univ)
  refine ⟨I ∪ J, U, ?_, ?_⟩
  · intro q
    dsimp [U]
    split_ifs <;> simp [hS, hT]
  · ext p
    simp only [postLastExitRationalEvalRect, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · grind
    · grind

/-- Rational evaluations on positive times generate the Borel sigma algebra of continuous path
space. Every real evaluation is a pointwise limit of evaluations at rational times from above. -/
private theorem postLastExitRationalEvalRectangles_generate_measurableSpace :
    (inferInstance : MeasurableSpace BrownianPath) =
      MeasurableSpace.generateFrom postLastExitRationalEvalRectangles := by
  let mRat := MeasurableSpace.generateFrom postLastExitRationalEvalRectangles
  have hcoord (q : {q : ℚ // 0 < (q : ℝ)}) : Measurable[mRat]
      (postLastExitPositiveRationalEvals · q) := by
    intro s hs
    let S : {q : ℚ // 0 < (q : ℝ)} → Set ℝ := fun r =>
      if r = q then s else Set.univ
    have hS : ∀ r, MeasurableSet (S r) := by
      intro r
      by_cases hr : r = q
      · simp [S, hr, hs]
      · simp [S, hr]
    have hrect : postLastExitRationalEvalRect {q} S =
        {p | postLastExitPositiveRationalEvals p q ∈ s} := by
      ext p
      simp [postLastExitRationalEvalRect, S]
    change MeasurableSet {p | postLastExitPositiveRationalEvals p q ∈ s}
    exact hrect.symm ▸ MeasurableSpace.measurableSet_generateFrom ⟨{q}, S, hS, rfl⟩
  have hEval (t : ℝ≥0) : Measurable[mRat] (· t) := by
    let qfun := (Real.exists_seq_rat_strictAnti_tendsto t).choose
    have hqfun :=
      (Real.exists_seq_rat_strictAnti_tendsto t).choose_spec
    have hzeroLe : 0 ≤ (t : ℝ) := by exact_mod_cast t.property
    let rfun : ℕ → ℝ≥0 := fun n => ⟨(qfun n : ℝ),
      (lt_of_le_of_lt hzeroLe (hqfun.2.1 n)).le⟩
    let rfunQ : ℕ → {q : ℚ // 0 < (q : ℝ)} := fun n =>
      ⟨qfun n, lt_of_le_of_lt hzeroLe (hqfun.2.1 n)⟩
    have hlimit : ∀ p : BrownianPath,
        Tendsto (fun n => p (rfun n)) atTop (𝓝 (p t)) := by
      intro p
      exact p.continuous.continuousAt.tendsto.comp (NNReal.tendsto_coe.mp hqfun.2.2)
    exact measurable_of_tendsto_metrizable (by
      intro n
      have heq : (· (rfun n)) =
          fun p => -postLastExitPositiveRationalEvals p (rfunQ n) := by
        funext p
        simp [postLastExitPositiveRationalEvals, rfun, rfunQ]
      exact heq ▸ (hcoord (rfunQ n)).neg) (tendsto_pi_nhds.mpr hlimit)
  refine le_antisymm (by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    exact iSup_le fun t => (hEval t).comap_le) ?_
  apply MeasurableSpace.generateFrom_le
  intro A hA
  rcases hA with ⟨I, S, hS, rfl⟩
  change MeasurableSet[ContinuousMap.measurableSpace]
    {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q}
  rw [show {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q} =
    ⋂ q, ⋂ (_ : q ∈ I), {p | postLastExitPositiveRationalEvals p q ∈ S q} by
    ext p
    simp]
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro hq
  exact (hS q).preimage
    ((measurable_pi_apply q).comp measurable_postLastExitPositiveRationalEvals)

private theorem postLastExitRationalEvalRect_measure_eq
    {ν c : ℝ} {P : Measure BrownianPath}
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hν : 0 < ν) (hc : 0 < c)
    (I : Finset {q : ℚ // 0 < (q : ℝ)}) (hI : I.Nonempty)
    (S : {q : ℚ // 0 < (q : ℝ)} → Set ℝ) (hS : ∀ q, MeasurableSet (S q)) :
    (P.map (negativeConditionedPostLastExitPath c))
        (postLastExitRationalEvalRect I S) = P (postLastExitRationalEvalRect I S) := by
  classical
  let n := I.card
  have hn := Finset.card_pos.mpr hI
  let e := I.orderIsoOfFin rfl
  let qidx : Fin n → {q : ℚ // 0 < (q : ℝ)} := fun i => (e i).val
  let offsets : Fin n → ℚ := fun i => (qidx i).val
  have hoff : ∀ i, 0 < (offsets i : ℝ) := fun i => (qidx i).property
  have hmono : StrictMono offsets := by
    intro i j hij
    exact_mod_cast e.strictMono hij
  let rpost : BrownianPath → Fin n → ℝ := fun p i =>
    postLastExitPositiveRationalEvals
      (negativeConditionedPostLastExitPath c p) (qidx i)
  let rorig : BrownianPath → Fin n → ℝ := fun p i =>
    postLastExitPositiveRationalEvals p (qidx i)
  let : IsProbabilityMeasure wienerPathMeasure := isProbabilityMeasure_wienerPathMeasure
  let : IsFiniteMeasure wienerPathMeasure := ⟨by
    finiteness⟩
  let : SFinite wienerPathMeasure := by
    refine ⟨fun k => if k = 0 then wienerPathMeasure else 0, ?_, ?_⟩
    · intro k
      change IsFiniteMeasure (if k = 0 then wienerPathMeasure else 0)
      by_cases hk : k = 0
      · rw [ite_eq_left hk]
        exact ‹IsFiniteMeasure wienerPathMeasure›
      · rw [ite_eq_right hk]
        infer_instance
    · ext s hs
      rw [Measure.sum_apply _ hs, tsum_eq_single 0 (by
        intro k hk
        simp [hk])]
      simp
  have hpost := negativeConditionedPostLastExit_positiveRationalProjection
    hP wienerPathMeasure_isBrownian hP hν hc n offsets hoff hmono
  have htime (i : Fin n) :
      Real.toNNReal (offsets i) =
        ⟨(qidx i).val, (qidx i).property.le⟩ := by
    apply Subtype.ext
    simp [offsets, Real.coe_toNNReal _ (hoff i).le]
  have hfunpost : (fun p i =>
    -negativeConditionedPostLastExitPath c p
      (Real.toNNReal (offsets i))) = rpost := by
    funext p i
    exact congrArg (fun t => -negativeConditionedPostLastExitPath c p t)
      (htime i)
  have hfunorig : (fun p i =>
    -p (Real.toNNReal (offsets i))) = rorig := by
    funext p i
    exact congrArg (fun t => -p t) (htime i)
  have hpost' := hfunpost.symm ▸ hpost
  let A : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ S (qidx i)}
  have hA : MeasurableSet A := by
    unfold A
    convert MeasurableSet.iInter fun i =>
      (hS (qidx i)).preimage (measurable_pi_apply i) using 1
    ext x; simp
  have hprepost : rpost ⁻¹' A =
      (negativeConditionedPostLastExitPath c) ⁻¹' postLastExitRationalEvalRect I S := by
    ext p
    simp only [Set.mem_preimage, A, rpost, postLastExitRationalEvalRect,
      Set.mem_ofPred_eq]
    constructor
    · intro hp q hq
      let i := e.symm ⟨q, hq⟩
      have hqi : qidx i = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
      simpa [hqi] using hp i
    · grind
  have hpreorig : rorig ⁻¹' A = postLastExitRationalEvalRect I S := by
    ext p
    simp only [Set.mem_preimage, A, rorig, postLastExitRationalEvalRect,
      Set.mem_ofPred_eq]
    constructor
    · intro hp q hq
      let i := e.symm ⟨q, hq⟩
      have hqi : qidx i = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
      simpa [hqi] using hp i
    · grind
  have hRect : MeasurableSet (postLastExitRationalEvalRect I S) := by
    change MeasurableSet[ContinuousMap.measurableSpace]
      {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q}
    have hset : {p | ∀ q ∈ I, postLastExitPositiveRationalEvals p q ∈ S q} =
        ⋂ q, ⋂ (_ : q ∈ I), {p | postLastExitPositiveRationalEvals p q ∈ S q} := by
      ext p
      simp
    rw [hset]
    apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.iInter
    intro hq
    let t : ℝ≥0 := ⟨q.val, q.property.le⟩
    exact (hS q).preimage
      (ContinuousMap.measurable_eval t).neg
  rw [Measure.map_apply (measurable_negativeConditionedPostLastExitPath c) hRect, ← hprepost, (Measure.map_apply (by
      apply measurable_pi_iff.mpr
      intro i
      exact ((ContinuousMap.measurable_eval _).comp
        (measurable_negativeConditionedPostLastExitPath c)).neg) hA).symm,
    hpost'.trans (hfunorig.symm ▸ negativeConditionedLaw_positiveRationalProjection
      hP hν hn offsets hoff hmono).symm, Measure.map_apply (by
      apply measurable_pi_iff.mpr
      intro i
      exact (ContinuousMap.measurable_eval _).neg) hA,
    hpreorig]

/-- The post-last-exit recentering preserves the full conditioned path law. This proves
`DOZZ.negativeConditioned_postLastExit_law` by equality on positive rational evaluation
rectangles. -/
theorem negativeConditioned_postLastExit_law
    (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (P : Measure BrownianPath) (hP : IsNegativeConditionedBrownianLaw ν P) :
    AEMeasurable (negativeConditionedPostLastExitPath c) P ∧
      P.map (negativeConditionedPostLastExitPath c) = P := by
  classical
  /- In particular, the post-last-exit map `DOZZ.negativeConditionedPostLastExitPath` is
almost-everywhere measurable under any path measure. -/
  have hmap : AEMeasurable (negativeConditionedPostLastExitPath c) P := (measurable_negativeConditionedPostLastExitPath c).aemeasurable
  refine ⟨hmap, ?_⟩
  let : IsProbabilityMeasure (P.map (negativeConditionedPostLastExitPath c)) :=
    (Measure.isProbabilityMeasure_map_iff hmap).mpr hP.2.1
  let : IsProbabilityMeasure P := hP.2.1
  refine MeasureTheory.ext_of_generate_finite postLastExitRationalEvalRectangles
    postLastExitRationalEvalRectangles_generate_measurableSpace postLastExitRationalEvalRectangles_piSystem (by
      intro A hA
      rcases hA with ⟨I, S, hS, rfl⟩
      by_cases hI : I = ∅
      · simp [postLastExitRationalEvalRect, hI]
      · exact postLastExitRationalEvalRect_measure_eq hP hν hc I
          (Finset.nonempty_iff_ne_empty.mpr hI) S hS) (by simp)

/-!
# The discarded reflection mass after a last-exit cut

The tail beyond the last visit to the barrier is a translated one-sided entrance mass. This is
the pathwise input to the last-cut moment estimate; no independence between the retained and
discarded masses is used.
-/

/-- The mass discarded by cutting the two-sided integral at the negative-side last exit. -/
def twoSidedReflectionTailMass {Ω : Type*}
    (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Iio (-((negativeLastExitTime (B ω).2 c : ℝ))),
    ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s)) ∂Z ω

/-- The full mass is the sum of the retained cut and the discarded tail. -/
theorem twoSidedReflectionMass_eq_cut_add_tail {Ω : Type*}
    (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    twoSidedReflectionMass γ B Z ω =
      twoSidedReflectionCutMass γ c B Z ω + twoSidedReflectionTailMass γ c B Z ω := by
  let b := -((negativeLastExitTime (B ω).2 c : ℝ))
  let f : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
  conv_rhs => rhs; equals ∫⁻ s in (Ici b)ᶜ, f s ∂Z ω =>
    rw [show (Ici b)ᶜ = Iio b by simp]
    rfl
  conv_rhs => lhs; equals ∫⁻ s in Ici b, f s ∂Z ω =>
    unfold twoSidedReflectionCutMass
    rw [← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr_ae
    exact ae_of_all _ fun s => by rfl
  exact Eq.trans rfl (lintegral_add_compl f measurableSet_Ici).symm

/-- Reflect and shift the lateral measure so positive times measure distance past the cut. -/
def lastExitReflectedMeasure {Ω : Type*}
    (c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) : Measure ℝ :=
  (Z ω).map (fun s => -s - (negativeLastExitTime (B ω).2 c : ℝ))

/-- Random translation by the last-exit time, followed by reflection, preserves the lateral law
and remains independent of the negative-side path. -/
theorem lastExitReflectedMeasure_law_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable (fun ω => (B ω).2) P)
    (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun (fun ω => (B ω).2) Z P) :
    AEMeasurable (fun ω => lastExitReflectedMeasure c B Z ω) P ∧
      P.map (fun ω => lastExitReflectedMeasure c B Z ω) = P.map Z ∧
      IndepFun (fun ω => (B ω).2) (fun ω => lastExitReflectedMeasure c B Z ω) P := by
  let D : Ω → BrownianPath := fun ω => (B ω).2
  let T : BrownianPath → ℝ := fun p => negativeLastExitTime p c
  let Y : Ω → Measure ℝ := fun ω => (Z ω).map (· + T (D ω))
  let R : Measure ℝ → Measure ℝ := fun μ => μ.map (fun s => -s)
  let M : Ω → Measure ℝ := fun ω => R (Y ω)
  have hD : AEMeasurable D P := hB
  have hτ : Measurable (negativeLastExitTime · c) :=
    measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)
  have hT := NNReal.continuous_coe.measurable.comp hτ
  have hY := lateralGMC_random_translation P γ Z hZ D hD hInd T hT
  have hR : Measurable R := Measure.measurable_map _ (by fun_prop)
  have hM : AEMeasurable M P := hR.comp_aemeasurable hY.1
  have hIndM : IndepFun D M P := hY.2.2.comp measurable_id hR
  have hcomp (ω : Ω) : M ω = lastExitReflectedMeasure c B Z ω := by
    dsimp [M, R, Y, D, T, lastExitReflectedMeasure]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext s
    simp only [Function.comp_apply]
    ring_nf
  have hsymm : (P.map Z).map R = P.map Z := by
    rw [AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hZ.2.2.2.1]
    exact hZ.2.2.2.2.2.2.1
  have hMlaw : P.map M = P.map Z := by
    refine Eq.trans (AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hY.1).symm ?_
    exact hY.2.1 ▸ hsymm
  grind

/-- Changing variables from the discarded negative half-line to positive time gives the entrance
mass of the post-last-exit path, with the exact factor `exp (-γ c)`. -/
theorem twoSidedReflectionTailMass_eq_postLastExit_entranceMass {Ω : Type*}
    (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    twoSidedReflectionTailMass γ c B Z ω =
      ENNReal.ofReal (Real.exp (-γ * c)) *
        positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ω).2)
          (lastExitReflectedMeasure c B Z ω) := by
  let τ := (negativeLastExitTime (B ω).2 c : ℝ)
  let g : ℝ → ℝ := (-· - τ)
  let φ : ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (Real.exp (γ * negativeConditionedPostLastExitPath c (B ω).2
      (Real.toNNReal u)))
  have hg : Measurable g := by fun_prop
  have hφ : Measurable φ := by
    fun_prop
  have hpre : g ⁻¹' Ioi 0 = Iio (-τ) := by
    ext s
    simp only [mem_preimage, mem_Ioi, mem_Iio, g]
    constructor <;> intro h <;> linarith
  have hval (s : ℝ) (hs : s ∈ Iio (-τ)) :
      ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s)) =
        ENNReal.ofReal (Real.exp (-γ * c)) * φ (g s) := by
    have hs0 : s < 0 := by
      have hτ : 0 ≤ τ := by exact (negativeLastExitTime (B ω).2 c).2
      dsimp [Iio] at hs
      linarith
    have hpre_mem := Eq.symm hpre ▸ hs
    have hgpos : 0 < g s := hpre_mem
    conv_lhs => rhs; rhs; rhs; simp [twoSidedConditionedValue, not_le.mpr hs0]
    change _ =
      _ *
        ENNReal.ofReal _
    conv_rhs => arg 2; arg 1; arg 1; arg 2; equals (B ω).2 ⟨-s, by linarith⟩ + c =>
      change _ + c = _
      rw [show negativeLastExitTime (B ω).2 c + Real.toNNReal (g s) =
          ⟨-s, by linarith⟩ by
        apply Subtype.ext
        change negativeLastExitTime (B ω).2 c +
          Real.toNNReal (g s) = -s
        have hcoe := Real.coe_toNNReal _ hgpos.le
        rw [hcoe]
        ring]
    conv_lhs => rhs; rhs; equals (-γ * c) + γ * ((B ω).2 ⟨-s, by linarith⟩ + c) => ring
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  trans ∫⁻ s in Iio (-τ),
    ENNReal.ofReal (Real.exp (-γ * c)) * φ (g s) ∂Z ω
  · apply setLIntegral_congr_fun measurableSet_Iio
    assumption
  trans ENNReal.ofReal (Real.exp (-γ * c)) *
    ∫⁻ s in Iio (-τ), φ (g s) ∂Z ω
  · calc
      _ = ∫⁻ s, ENNReal.ofReal (Real.exp (-γ * c)) *
          (Iio (-τ)).indicator (φ ∘ g) s ∂Z ω := by
            rw [← lintegral_indicator measurableSet_Iio]
            apply lintegral_congr
            intro s
            by_cases hs : s ∈ Iio (-τ) <;> simp [hs]
      _ = ENNReal.ofReal (Real.exp (-γ * c)) *
          ∫⁻ s, (Iio (-τ)).indicator (φ ∘ g) s ∂Z ω :=
            lintegral_const_mul _ ((hφ.comp hg).indicator measurableSet_Iio)
      _ = _ := by
        simp
  congr 1
  exact (hpre.symm ▸ setLIntegral_map measurableSet_Ioi hφ hg).symm

/-- The subunit-power increment is controlled by the derivative at the left endpoint. This is
the pointwise estimate used with the inverse moment of the retained cut mass. -/
theorem real_rpow_add_increment_le_subunit (x d p : ℝ)
    (hx : 0 < x) (hd : 0 ≤ d) (hp : 0 < p) (hp1 : p ≤ 1) :
    (x + d) ^ p - x ^ p ≤ p * d * x ^ (p - 1) := by
  let t := d / x
  have ht := div_nonneg hd hx.le
  have hbern := rpow_one_add_le_one_add_mul_self (by linarith) hp.le hp1
  refine le_of_le_of_eq (b := x ^ p * (1 + p * t) - x ^ p) ?_ ?_
  · rw [show x + d = x * (1 + t) by
      dsimp [t]
      field_simp [hx.ne'],
      Real.mul_rpow hx.le (by positivity)]
    gcongr
  simp only [Real.rpow_sub hx p 1, t]
  field_simp [hx.ne']
  simp

/-- The superunit-power increment is controlled by the derivative at the right endpoint. This is
the pointwise estimate used with a positive moment of the full reflection mass. -/
theorem real_rpow_add_increment_le_superunit (x d p : ℝ)
    (hx : 0 < x) (hd : 0 ≤ d) (hp1 : 1 ≤ p) :
    (x + d) ^ p - x ^ p ≤ p * d * (x + d) ^ (p - 1) := by
  let y := x + d
  let t := d / y
  have hy : 0 < y := by linarith
  have ht0 := div_nonneg hd hy.le
  have htx : t ≤ 1 := by
    rw [div_le_one hy]
    linarith
  have hs : -1 ≤ -t := by linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hp1
  have hbern' : 1 - p * t ≤ (1 - t) ^ p := by
    grind
  refine le_of_le_of_eq (b := y ^ p - y ^ p * (1 - p * t)) ?_ ?_
  · refine sub_le_sub_left ?_ _
    rw [show x = y * (1 - t) by
      dsimp [t, y]
      field_simp [ne_of_gt hy]
      ring,
      Real.mul_rpow hy.le (by linarith)]
    exact mul_le_mul_of_nonneg_left hbern' (Real.rpow_nonneg hy.le p)
  rw [Real.rpow_sub hy p 1]
  dsimp [t]
  field_simp [ne_of_gt hy]
  simp

/-!
# The Gaussian boundary flux in the last-exit distribution

Expanding the killed Gaussian kernel and the avoidance harmonic function gives four heat tails.
Their derivatives cancel in pairs, leaving the boundary density `p(t,x,c) ν / h(c)`.
-/

/-- The explicit Gaussian primitive of the deterministic-time avoidance kernel. -/
def lastExitGaussianKernelCDF (ν c x t : ℝ) : ℝ :=
  (brownianHeatTail t (c-x-ν*t) -
    Real.exp (-2*ν*x) * brownianHeatTail t (c+x-ν*t) -
    Real.exp (2*ν*(c-x)) * brownianHeatTail t (c-x+ν*t) +
    Real.exp (2*ν*c) * brownianHeatTail t (c+x+ν*t)) / conditionedH ν x

private theorem harmonic_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  exact sub_pos.mpr (Real.exp_lt_one_iff.2 (by nlinarith))

/-- The two drift directions differ by the exact Gaussian exponential factor. -/
theorem brownianHeatDensity_opposite_drift (ν z t : ℝ) (ht : 0 < t) :
    Real.exp (2*ν*z) * brownianHeatDensity t (z+ν*t) =
      brownianHeatDensity t (z-ν*t) := by
  have hm := brownianHeatDensity_tilt (t := t) (ν := -ν) (z := z) ht
  conv at hm => rhs; rhs; ring
  rw [← hm, ← brownianHeatDensity_tilt ht, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The avoidance-weighted Doob transition expands into four ordinary Gaussian densities. -/
theorem conditionedTransition_avoidance_gaussian_expansion (ν c x t y : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hx : 0 < x) (ht : 0 < t) (hy : c < y) :
    conditionedPositiveTransitionDensity ν t x y * lastExitAvoidanceFactor ν c y =
      (brownianHeatDensity t (y-(x+ν*t)) -
        Real.exp (-2*ν*x) * brownianHeatDensity t (y-(-x+ν*t)) -
        Real.exp (2*ν*(c-x)) * brownianHeatDensity t (y-(x-ν*t)) +
        Real.exp (2*ν*c) * brownianHeatDensity t (y-(-x-ν*t))) / conditionedH ν x := by
  have hy0 := hc.trans hy
  have htilt1 := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y-x) ht
  have htilt2 : Real.exp (ν*(y-x)-ν^2*t/2) * brownianHeatDensity t (y+x) =
      Real.exp (-2*ν*x) * brownianHeatDensity t (y+x-ν*t) := by
    conv_lhs => arg 1; arg 1; equals -2*ν*x+(ν*(y+x)-ν^2*t/2) => ring
    rw [Real.exp_add, mul_assoc, brownianHeatDensity_tilt ht]
  conv_lhs => equals (Real.exp (ν*(y-x)-ν^2*t/2) *
    (brownianHeatDensity t (y-x)-brownianHeatDensity t (y+x)) *
    (1-Real.exp (-2*ν*(y-c)))) / conditionedH ν x =>
    simp only [conditionedPositiveTransitionDensity, lastExitAvoidanceFactor,
      ite_eq_left (show 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y from ⟨hν.le,ht,hx,hy0⟩),
      ite_eq_left hy]
    conv_lhs => arg 2; arg 1; equals 1-Real.exp (-2*ν*(y-c)) =>
      simp [conditionedH, ite_eq_right hν.ne']
    field_simp [(harmonic_pos hν hy0).ne', (harmonic_pos hν hx).ne']
  conv_lhs => lhs; lhs; equals brownianHeatDensity t (y-x-ν*t)-Real.exp (-2*ν*x)*brownianHeatDensity t (y+x-ν*t) =>
    grind
  rw [show (brownianHeatDensity t (y-x-ν*t)-Real.exp (-2*ν*x)*brownianHeatDensity t (y+x-ν*t)) *
    (1-Real.exp (-2*ν*(y-c))) =
    brownianHeatDensity t (y-x-ν*t)-Real.exp (-2*ν*x)*brownianHeatDensity t (y+x-ν*t)-
    brownianHeatDensity t (y-x-ν*t)*Real.exp (-2*ν*(y-c))+
    Real.exp (-2*ν*x)*brownianHeatDensity t (y+x-ν*t)*Real.exp (-2*ν*(y-c)) by ring]
  conv_lhs => lhs; lhs; rhs; equals Real.exp (2*ν*(c-x)) * brownianHeatDensity t (y-x+ν*t) =>
    rw [← brownianHeatDensity_opposite_drift ν (y-x) t ht, mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  conv_lhs => lhs; rhs; equals Real.exp (2*ν*c) * brownianHeatDensity t (y+x+ν*t) =>
    rw [← brownianHeatDensity_opposite_drift ν (y+x) t ht, ← mul_assoc, ← Real.exp_add,
      mul_assoc, mul_comm (brownianHeatDensity t (y+x+ν*t)), ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  ring

/-- The Gaussian primitive is the actual avoidance-weighted transition integral. -/
theorem integral_conditionedTransition_avoidance_eq_gaussianCDF (ν c x t : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hx : 0 < x) (ht : 0 < t) :
    (∫ y, conditionedPositiveTransitionDensity ν t x y * lastExitAvoidanceFactor ν c y) =
      lastExitGaussianKernelCDF ν c x t := by
  have h1 := (integrable_brownianHeatDensity_sub_const ht (x+ν*t)).integrableOn (s := Ioi c)
  have h2 := (integrable_brownianHeatDensity_sub_const ht (-x+ν*t)).integrableOn
    (s := Ioi c) |>.const_mul (Real.exp (-2*ν*x))
  have h3 := (integrable_brownianHeatDensity_sub_const ht (x-ν*t)).integrableOn
    (s := Ioi c) |>.const_mul (Real.exp (2*ν*(c-x)))
  have h4 := (integrable_brownianHeatDensity_sub_const ht (-x-ν*t)).integrableOn
    (s := Ioi c) |>.const_mul (Real.exp (2*ν*c))
  have h12 : IntegrableOn (fun y => brownianHeatDensity t (y-(x+ν*t)) -
      Real.exp (-2*ν*x) * brownianHeatDensity t (y-(-x+ν*t))) (Ioi c) := by
    exact (h1.sub h2).congr (ae_of_all _ fun _ => rfl)
  have h123 : IntegrableOn (fun y => brownianHeatDensity t (y-(x+ν*t)) -
      Real.exp (-2*ν*x) * brownianHeatDensity t (y-(-x+ν*t)) -
      Real.exp (2*ν*(c-x)) * brownianHeatDensity t (y-(x-ν*t))) (Ioi c) := by
    exact (h12.sub h3).congr (ae_of_all _ fun _ => rfl)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi c) (fun y hy => by
      have hy' : ¬ c < y := hy
      simp [lastExitAvoidanceFactor, hy'])]
  conv_lhs => equals ∫ y in Ioi c,
    (brownianHeatDensity t (y-(x+ν*t)) -
      Real.exp (-2*ν*x) * brownianHeatDensity t (y-(-x+ν*t)) -
      Real.exp (2*ν*(c-x)) * brownianHeatDensity t (y-(x-ν*t)) +
      Real.exp (2*ν*c) * brownianHeatDensity t (y-(-x-ν*t))) / conditionedH ν x =>
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact conditionedTransition_avoidance_gaussian_expansion ν c x t y hν hc hx ht hy
  rw [integral_div, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [integral_brownianHeatDensity_sub_const_Ioi ht]
  unfold lastExitGaussianKernelCDF
  ring

/-- The explicit primitive has precisely the last-exit boundary derivative. -/
theorem hasDerivAt_lastExitGaussianKernelCDF (ν c x t : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (lastExitGaussianKernelCDF ν c x)
      (conditionedPositiveTransitionDensity ν t x c * ν / conditionedH ν c) t := by
  have hd := (((hasDerivAt_brownianHeatTail_affine (c-x) (-ν) t ht).sub ((hasDerivAt_brownianHeatTail_affine (c+x) (-ν) t ht).const_mul
    (Real.exp (-2*ν*x)))).sub ((hasDerivAt_brownianHeatTail_affine (c-x) ν t ht).const_mul
    (Real.exp (2*ν*(c-x))))).add ((hasDerivAt_brownianHeatTail_affine (c+x) ν t ht).const_mul
    (Real.exp (2*ν*c))) |>.div_const (conditionedH ν x)
  have hcross2 : Real.exp (2*ν*c) * brownianHeatDensity t (c+x+ν*t) =
      Real.exp (-2*ν*x) * brownianHeatDensity t (c+x-ν*t) := by
    conv_lhs => lhs; rhs; equals -2*ν*x+2*ν*(c+x) => ring
    rw [Real.exp_add, mul_assoc, brownianHeatDensity_opposite_drift ν (c+x) t ht]
  convert hd using 1
  · funext u
    simp [lastExitGaussianKernelCDF, Pi.add_apply, Pi.neg_apply, neg_mul, sub_eq_add_neg]
  · simp only [conditionedPositiveTransitionDensity, ite_eq_left
      (show 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < c from ⟨hν.le,ht,hx,hc⟩)]
    rw [mul_sub, brownianHeatDensity_tilt ht]
    conv_lhs => lhs; lhs; lhs; lhs; rhs; equals Real.exp (-2*ν*x) * brownianHeatDensity t (c+x-ν*t) =>
      conv_lhs => arg 1; arg 1; equals -2*ν*x+(ν*(c+x)-ν^2*t/2) => ring
      rw [Real.exp_add, mul_assoc, brownianHeatDensity_tilt ht]
    have he1 : c-x+-ν*t = c-x-ν*t := by ring
    have he2 : c+x+-ν*t = c+x-ν*t := by ring
    simp only [he1, he2, neg_div, sub_neg_eq_add, ← mul_assoc (Real.exp (2*ν*(c-x))),
      brownianHeatDensity_opposite_drift ν (c-x) t ht, ← mul_assoc (Real.exp (2*ν*c)), hcross2]
    field_simp [(harmonic_pos hν hx).ne', (harmonic_pos hν hc).ne', ht.ne']
    ring

/-- Integrating the boundary density gives the increment of the avoidance kernel CDF on each
compact interval of positive elapsed times. -/
theorem integral_lastExit_boundaryDensity_Ioc (ν c x a b : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in Ioc a b, conditionedPositiveTransitionDensity ν u x c * ν / conditionedH ν c) =
      lastExitGaussianKernelCDF ν c x b - lastExitGaussianKernelCDF ν c x a := by
  have hcont : ContinuousOn
      (conditionedPositiveTransitionDensity ν · x c * ν / conditionedH ν c)
      (Icc a b) := by
    intro u hu
    have hu0 := ha.trans_le hu.1
    have he : (conditionedPositiveTransitionDensity ν · x c * ν / conditionedH ν c) =ᶠ[𝓝 u]
        (fun v => Real.exp (ν*(c-x)-ν^2*v/2) *
          (Real.exp (-(c-x)^2/(2*v))/Real.sqrt (2*Real.pi*v) -
            Real.exp (-(c+x)^2/(2*v))/Real.sqrt (2*Real.pi*v)) *
          conditionedH ν c / conditionedH ν x * ν / conditionedH ν c) := by
      filter_upwards [Ioi_mem_nhds hu0] with v hv
      change 0 < v at hv
      simp only [conditionedPositiveTransitionDensity,
        ite_eq_left (show 0 ≤ ν ∧ 0 < v ∧ 0 < x ∧ 0 < c from ⟨hν.le,hv,hx,hc⟩),
        brownianHeatDensity, ite_eq_left hv]
    refine (ContinuousAt.congr_of_eventuallyEq ?_ he).continuousWithinAt
    fun_prop (disch := positivity)
  have hi : IntervalIntegrable
      (conditionedPositiveTransitionDensity ν · x c * ν / conditionedH ν c)
      volume a b := hcont.intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (by
    intro u hu
    rw [uIcc_of_le hab] at hu
    exact hasDerivAt_lastExitGaussianKernelCDF ν c x u hν hc hx (ha.trans_le hu.1)) hi
  rwa [intervalIntegral.integral_of_le hab] at he

/-- The same boundary-density increment in absolute time coordinates after a fixed past time. -/
theorem integral_lastExit_boundaryDensity_shifted_Ioc (ν c x s a b : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hx : 0 < x) (ha : s < a) (hab : a ≤ b) :
    (∫ u in Ioc a b, conditionedPositiveTransitionDensity ν (u-s) x c * ν / conditionedH ν c) =
      lastExitGaussianKernelCDF ν c x (b-s) - lastExitGaussianKernelCDF ν c x (a-s) := by
  rw [← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_comp_sub_right
      (conditionedPositiveTransitionDensity ν · x c * ν / conditionedH ν c) s,
    intervalIntegral.integral_of_le (sub_le_sub_right hab s)]
  exact integral_lastExit_boundaryDensity_Ioc ν c x _ _ hν hc hx
    (sub_pos.mpr ha) (sub_le_sub_right hab s)

/-!
# Last-exit CDF with finite past observations

The full-history avoidance identity retains every finite past cylinder. The explicit Markov
factorization integrates its final state against the Gaussian last-exit primitive.
-/

/-- The scalar state kernel's avoidance integral is the explicit last-exit primitive. -/
theorem conditionedPastStateKernel_integral_avoidance (ν c dt : ℝ) (k : ℕ)
    (hν : 0 < ν) (hc : 0 < c) (hdt : 0 < dt) (x : Fin (k+1) → ℝ)
    (hx : 0 < x (Fin.last k)) :
    (∫ y, lastExitAvoidanceFactor ν c y ∂conditionedPastStateKernel ν dt k x) =
      lastExitGaussianKernelCDF ν c (x (Fin.last k)) dt := by
  rw [conditionedPastStateKernel, Kernel.withDensity_apply _
    (measurable_conditionedPastStateKernel_density _ _ _) x, Kernel.const_apply]
  have hm : Measurable (fun y => ENNReal.ofReal (max 0
      (conditionedPositiveTransitionDensity ν dt (x (Fin.last k)) y))) :=
    (measurable_conditionedPastStateKernel_density ν dt k).comp
      (measurable_const.prodMk measurable_id)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [show (∫ y, (ENNReal.ofReal (max 0
    (conditionedPositiveTransitionDensity ν dt (x (Fin.last k)) y))).toReal •
    lastExitAvoidanceFactor ν c y) =
    ∫ y, conditionedPositiveTransitionDensity ν dt (x (Fin.last k)) y *
      lastExitAvoidanceFactor ν c y by
    apply integral_congr_ae
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (le_max_left _ _),
      max_eq_right (conditionedPositiveTransitionDensity_nonneg hν.le hdt hx y), smul_eq_mul],
    integral_conditionedTransition_avoidance_eq_gaussianCDF ν c (x (Fin.last k)) dt hν hc hx hdt]

/-- The explicit last-exit primitive is measurable in its starting state. -/
theorem measurable_lastExitGaussianKernelCDF_state (ν c dt : ℝ) :
    Measurable (fun x => lastExitGaussianKernelCDF ν c x dt) := by
  have htail :=
    ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_brownianStandardHeatTail x).continuousAt).comp (continuous_id.div_const (Real.sqrt dt))).measurable
  unfold lastExitGaussianKernelCDF
  have hE2 : Measurable (fun x => Real.exp (-2*ν*x)) := by fun_prop
  refine ((((htail.comp ((measurable_const.sub measurable_id).sub measurable_const)).sub (hE2.mul (htail.comp ((measurable_const.add measurable_id).sub measurable_const)))).sub (Measurable.mul ?_ (htail.comp ((measurable_const.sub measurable_id).add measurable_const)))).add
    (measurable_const.mul (htail.comp ((measurable_const.add measurable_id).add measurable_const)))).div (measurable_conditionedH_ref ν)
  fun_prop

/-- The last-exit primitive is a probability weight at every positive starting state. -/
theorem lastExitGaussianKernelCDF_bounds (ν c x dt : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hx : 0 < x) (hdt : 0 < dt) :
    0 ≤ lastExitGaussianKernelCDF ν c x dt ∧ lastExitGaussianKernelCDF ν c x dt ≤ 1 := by
  have hp := integrable_conditionedPositiveTransitionDensity hν.le hdt hx
  rw [← integral_conditionedTransition_avoidance_eq_gaussianCDF ν c x dt hν hc hx hdt]
  constructor
  · exact integral_nonneg fun y => mul_nonneg
      (conditionedPositiveTransitionDensity_nonneg hν.le hdt hx y)
      (lastExitAvoidanceFactor_bounds hν hc).1
  · exact le_of_le_of_eq (integral_mono (hp.mul_bdd (measurable_lastExitAvoidanceFactor ν c).aestronglyMeasurable (by
    filter_upwards [] with y
    have hb := lastExitAvoidanceFactor_bounds (x := y) hν hc
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2)) hp (fun y => mul_le_of_le_one_right
      (conditionedPositiveTransitionDensity_nonneg hν.le hdt hx y)
      (lastExitAvoidanceFactor_bounds hν hc).2)) (conditionedPositiveTransitionDensity_integral_eq_one hν.le hdt hx)

/-- A finite past cylinder and a last-exit CDF event have the explicit final-transition CDF. -/
theorem negativeConditionedLaw_finitePast_lastExit_CDF
    {ν : ℝ} {P B : Measure BrownianPath} [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (c : ℝ≥0) (hc : 0 < (c : ℝ))
    (k : ℕ) (ss : Fin (k+1) → ℝ≥0) (hs : ∀ i, 0 < (ss i : ℝ))
    (hmono : StrictMono ss) (u : ℝ≥0) (hu : ss (Fin.last k) < u)
    (A : Set (Fin (k+1) → ℝ)) (hA : MeasurableSet A) :
    P.real {p : BrownianPath | (fun i => -(p (ss i))) ∈ A ∧
      negativeLastExitTime p (c : ℝ) ≤ u} =
      ∫ x in A, lastExitGaussianKernelCDF ν (c : ℝ) (x (Fin.last k))
        ((u : ℝ)-(ss (Fin.last k) : ℝ))
        ∂volume.withDensity
          (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ))) := by
  let : IsProbabilityMeasure P := hP.2.1
  let evalPast : BrownianPath → (Fin (k+1) → ℝ) := fun p i => -(p (ss i))
  let evalPair : BrownianPath → (Fin (k+1) → ℝ) × ℝ := fun p => (evalPast p, -(p u))
  let μ : Measure (Fin (k+1) → ℝ) := volume.withDensity
    (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ)))
  let κ := conditionedPastStateKernel ν ((u : ℝ)-(ss (Fin.last k) : ℝ)) k
  let U : Set BrownianPath := evalPast ⁻¹' A
  let E : Set BrownianPath := {p | negativeLastExitTime p (c : ℝ) ≤ u}
  let F : (Fin (k+1) → ℝ) × ℝ → ℝ :=
    (Prod.fst ⁻¹' A).indicator (fun z => lastExitAvoidanceFactor ν (c : ℝ) z.2)
  have hmPast : Measurable evalPast :=
    measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg
  have hmPair : Measurable evalPair := hmPast.prodMk (ContinuousMap.measurable_eval u).neg
  have hmF : Measurable F :=
    ((measurable_lastExitAvoidanceFactor ν (c : ℝ)).comp measurable_snd).indicator
      (hA.preimage measurable_fst)
  have hdt := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu)
  have hU : MeasurableSet[conditionedPositiveNaturalFiltration u] U := by
    let : MeasurableSpace BrownianPath := conditionedPositiveNaturalFiltration u
    have hmeval : Measurable evalPast := by
      apply measurable_pi_iff.mpr
      intro i
      apply Measurable.of_comap_le
      exact le_iSup_of_le (ss i) (le_iSup_of_le ((hmono.monotone (Fin.le_last i)).trans hu.le) le_rfl)
    exact hA.preimage hmeval
  have hE : MeasurableSet E := measurableSet_le
    (measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id))
    measurable_const
  /- The last-exit CDF factors against every event in the deterministic-time history. -/
  have hCDF :
      (∫ p in U, ({p : BrownianPath | negativeLastExitTime p c ≤ u}).indicator
        (fun _ => 1) p ∂P) =
        ∫ p in U, lastExitAvoidanceFactor ν c (conditionedPositiveStateAt u p) ∂P := by
    have hm : conditionedPositiveNaturalFiltration u ≤ ContinuousMap.measurableSpace := by
      refine iSup_le fun s => iSup_le fun _ => ?_
      exact (measurable_conditionedPositiveProcessValue s).comap_le
    have hτ : Measurable (negativeLastExitTime · (c : ℝ)) :=
      measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)
    exact Eq.trans (setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator (measurableSet_le hτ measurable_const)) hU).symm (setIntegral_congr_ae (hm U hU)
      ((conditionedPositiveHistory_condExp_lastExit_le hP hB hν u c ((hs (Fin.last k)).trans (NNReal.coe_lt_coe.mpr hu)) hc).mono
        fun p hp _ => hp))
  have hleft : (∫ p in U, E.indicator (fun _ => (1 : ℝ)) p ∂P) =
      P.real {p : BrownianPath | evalPast p ∈ A ∧ negativeLastExitTime p (c : ℝ) ≤ u} := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  /- The explicit finite past followed by a scalar deterministic-time state. -/
  have hj : P.map evalPair = μ ⊗ₘ κ :=
    by
    let future : Fin 1 → ℝ≥0 := fun _ => u
    let κ : Kernel (Fin (k+1) → ℝ) (Fin 1 → ℝ) :=
      (Kernel.const _ volume).withDensity
        (conditionedPositiveFutureVectorDensity ν (fun i => ss i) (fun _ => (u : ℝ)))
    have hκmeas := measurable_conditionedPositiveFutureVectorDensity ν
      (fun i => (ss i : ℝ)) (fun _ : Fin 1 => (u : ℝ))
    have : IsSFiniteKernel κ := by
      apply Kernel.IsSFiniteKernel.withDensity
      intro x y
      exact ENNReal.ofReal_ne_top
    have horder :=
      strictMono_finAppend_of_cross ss future hmono (Subsingleton.strictMono future)
        (fun i _ => (hmono.monotone (Fin.le_last i)).trans_lt hu)
    have hj := negativeConditionedLaw_finitePastFuture_compProd hP ss future hs
      (fun _ => (hs (Fin.last k)).trans (NNReal.coe_lt_coe.mpr hu)) horder
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique _
    have hmapKernel : κ.map e =
        conditionedPastStateKernel ν (u-ss (Fin.last k)) k := by
      ext x : 1
      have hslice : Measurable (conditionedPositiveFutureVectorDensity ν
          (fun i => ss i) (fun _ : Fin 1 => u) x) :=
        hκmeas.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.map_apply _ e.measurable, Kernel.withDensity_apply _ hκmeas x,
        Kernel.const_apply, map_withDensity_of_measurePreserving_equiv e volume volume
            (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)) _
            hslice,
        conditionedPastStateKernel, Kernel.withDensity_apply _
            (measurable_conditionedPastStateKernel_density _ _ _) x,
        Kernel.const_apply]
      congr 1
      funext y
      simp [conditionedPositiveFutureVectorDensity, conditionedPositiveTimeChainDensity,
        List.ofFn_succ, e]
    have hm : Measurable (fun p : BrownianPath =>
        ((fun i => -(p (ss i))), (fun _ : Fin 1 => -(p u)))) :=
      (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).neg).prodMk
        (measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg)
    have ht : Measurable (Prod.map (id : (Fin (k+1) → ℝ) → _) e) :=
      measurable_id.prodMap e.measurable
    trans (P.map (fun p =>
      ((fun i => -p (ss i)), (fun _ => -p u)))).map (Prod.map id e)
    · rw [Measure.map_map ht hm]
      rfl
    rw [hj, ← Measure.compProd_map e.measurable, hmapKernel]
  have hFint : Integrable F (P.map evalPair) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hmF.aestronglyMeasurable
    filter_upwards [] with z
    by_cases hz : z.1 ∈ A
    · have hb := lastExitAvoidanceFactor_bounds (x := z.2) hν hc
      have heF : F z = lastExitAvoidanceFactor ν (c : ℝ) z.2 :=
        Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' A from hz) _
      rw [heF, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    · simp [F, hz]
  rw [hj] at hFint
  have hpastLaw : P.map evalPast = μ :=
    negativeConditionedLaw_positiveFDD hP (k+1) (by omega) ss hs hmono
  have hxpos : ∀ᵐ x ∂μ, 0 < x (Fin.last k) := by
    exact hpastLaw.symm ▸ (ae_map_iff hmPast.aemeasurable
      (measurableSet_lt measurable_const (measurable_pi_apply _))).2
        (conditionedPositiveStateAt_pos_ae hP (ss (Fin.last k)) (hs (Fin.last k)))
  trans ∫ x, ∫ y, F (x,y) ∂κ x ∂μ
  · refine Eq.trans hleft.symm ?_
    refine Eq.trans hCDF ?_
    refine Eq.trans ?_ (Measure.integral_compProd hFint)
    rw [← hj, integral_map hmPair.aemeasurable hmF.aestronglyMeasurable,
      ← integral_indicator (hA.preimage hmPast)]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => rfl
  trans ∫ x in A, ∫ y, lastExitAvoidanceFactor ν (c : ℝ) y ∂κ x ∂μ
  · rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hxA : x ∈ A <;> simp [F, hxA]
  apply setIntegral_congr_ae hA
  filter_upwards [hxpos] with x hx _
  exact conditionedPastStateKernel_integral_avoidance ν (c : ℝ) _ k hν hc hdt x hx

/-!
# Last-exit density with finite past observations

Taking increments of the deterministic-time last-exit CDF identifies the joint lifetime density
while retaining every measurable finite past cylinder.
-/

end DOZZ.Proofs
