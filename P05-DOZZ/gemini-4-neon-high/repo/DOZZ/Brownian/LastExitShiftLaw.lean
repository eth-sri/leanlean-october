/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitDyadicMixture
public import DOZZ.Brownian.LastExitFinite
public import DOZZ.Brownian.LastExitPostPathMeasurability
public import DOZZ.Brownian.WienerExists
public import DOZZ.Brownian.ConditionedFDDUniqueness
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Finite rational projections of the post-last-exit path -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The post-last-exit recentering preserves the full conditioned path law. -/
theorem negativeConditioned_postLastExit_law
    (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (P : Measure BrownianPath) (hP : IsNegativeConditionedBrownianLaw ν P) :
    AEMeasurable (negativeConditionedPostLastExitPath c) P ∧
      P.map (negativeConditionedPostLastExitPath c) = P := by
  classical
  have hmap := aemeasurable_negativeConditionedPostLastExitPath c P
  refine ⟨hmap, ?_⟩
  let _ : IsProbabilityMeasure P := hP.2.1
  let _ : IsProbabilityMeasure (P.map (negativeConditionedPostLastExitPath c)) :=
    (Measure.isProbabilityMeasure_map_iff hmap).mpr hP.2.1
  let eval : BrownianPath → {q : ℚ // 0 < (q : ℝ)} → ℝ := fun p q => -(p ⟨(q.val : ℝ), q.property.le⟩)
  let rect (I : Finset {q : ℚ // 0 < (q : ℝ)}) (S : {q : ℚ // 0 < (q : ℝ)} → Set ℝ) : Set BrownianPath :=
    {p | ∀ q ∈ I, eval p q ∈ S q}
  let rects : Set (Set BrownianPath) := {A | ∃ I S, (∀ q, MeasurableSet (S q)) ∧ A = rect I S}
  have hevalM : Measurable eval := measurable_pi_iff.mpr fun q => (ContinuousMap.measurable_eval ⟨(q.val : ℝ), q.property.le⟩).neg
  have hgen : (inferInstance : MeasurableSpace BrownianPath) = MeasurableSpace.generateFrom rects := by
    let mRat := MeasurableSpace.generateFrom rects
    have hcoord (q : {q : ℚ // 0 < (q : ℝ)}) : Measurable[mRat] (fun p : BrownianPath => eval p q) := fun s hs => by
      let S : {q : ℚ // 0 < (q : ℝ)} → Set ℝ := fun r => if r = q then s else Set.univ
      rw [show eval · q ⁻¹' s = rect {q} S by ext p; simp [rect, S]]
      exact MeasurableSpace.measurableSet_generateFrom ⟨{q}, S, fun r => by dsimp [S]; split_ifs <;> simp [hs], rfl⟩
    refine le_antisymm (by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      refine iSup_le fun t => Measurable.comap_le ?_
      obtain ⟨qfun, _, hgt, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
      let rfun (n : ℕ) : ℝ≥0 := ⟨(qfun n : ℝ), (t.property.trans_lt (hgt n)).le⟩
      have hrfun : Tendsto rfun atTop (𝓝 t) := NNReal.tendsto_coe.mp hlim
      exact measurable_of_tendsto_metrizable
        (fun n => by
          have := (hcoord ⟨qfun n, t.property.trans_lt (hgt n)⟩).neg
          simpa only [eval, neg_neg] using this)
        (tendsto_pi_nhds.mpr fun p => p.continuous.continuousAt.tendsto.comp hrfun))
      (MeasurableSpace.generateFrom_le fun _ ⟨I, S, hS, rfl⟩ => by
        rw [show rect I S = ⋂ q, ⋂ (_ : q ∈ I), {p | eval p q ∈ S q} by ext p; simp [rect]]
        exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => (hS q).preimage ((measurable_pi_apply q).comp hevalM))
  have hpi : IsPiSystem rects := by
    rintro _ ⟨I, S, hS, rfl⟩ _ ⟨J, T, hT, rfl⟩ _
    refine ⟨I ∪ J, fun q => (if q ∈ I then S q else Set.univ) ∩ (if q ∈ J then T q else Set.univ),
      fun q => by split_ifs <;> simp [hS, hT], ?_⟩
    ext p; simp only [rect, mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ q hq => ⟨by split_ifs with hi; exact h1 q hi; trivial, by split_ifs with hj; exact h2 q hj; trivial⟩,
      fun h => ⟨fun q hq => by simpa [hq] using (h q (Or.inl hq)).1, fun q hq => by simpa [hq] using (h q (Or.inr hq)).2⟩⟩
  refine MeasureTheory.ext_of_generate_finite rects hgen hpi (fun _ ⟨I, S, hS, rfl⟩ => ?_) (by simp)
  by_cases hI : I = ∅
  · simp [rect, hI]
  let n := I.card; have hn : 0 < n := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
  let e : Fin n ≃o I := I.orderIsoOfFin rfl
  let qidx (i : Fin n) : {q : ℚ // 0 < (q : ℝ)} := (e i).val
  let offsets (i : Fin n) : ℚ := (qidx i).val
  have hoff (i : Fin n) : 0 < (offsets i : ℝ) := (qidx i).property
  have hmono : StrictMono offsets := fun _ _ hij => by exact_mod_cast e.strictMono hij
  let ts (i : Fin n) : ℝ≥0 := Real.toNNReal (offsets i : ℝ)
  have hts0 (i : Fin n) : 0 < ts i := Real.toNNReal_pos.mpr (hoff i)
  have htsmono : StrictMono ts := fun i j hij => by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le, Real.coe_toNNReal _ (hoff j).le]; exact_mod_cast hmono hij
  let ds : Fin n → ℝ≥0 := brownianFirstHitElapsed n ts
  have hds (i : Fin n) : 0 < ds i := brownianFirstHitElapsed_pos n ts hts0 htsmono i
  have htime (i : Fin n) : ts i = ⟨(offsets i : ℝ), (hoff i).le⟩ := Subtype.ext (Real.coe_toNNReal _ (hoff i).le)
  let rpost (p : BrownianPath) (i : Fin n) : ℝ := eval (negativeConditionedPostLastExitPath c p) (qidx i)
  let rorig (p : BrownianPath) (i : Fin n) : ℝ := eval p (qidx i)
  have hM : P.map rpost = volume.withDensity (brownianEntranceFinitePDF ν n ds) := by
    let M : Measure (Fin n → ℝ) := volume.withDensity (brownianEntranceFinitePDF ν n ds)
    have hMprob : IsProbabilityMeasure M := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ]
      simpa only [setLIntegral_univ] using lintegral_brownianEntranceFinitePDF_one P ν hν hP n ds hds⟩
    let μ : ProbabilityMeasure (Fin n → ℝ) := ⟨M, hMprob⟩
    let fdyad (k : ℕ) (p : BrownianPath) (i : Fin n) : ℝ := dyadicPositiveLastExitRationalEvals k c p (offsets i)
    have hfdyad (k : ℕ) : Measurable (fdyad k) := measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (offsets i)).comp (measurable_dyadicPositiveLastExitRationalEvals k c)
    have hrpostM : Measurable rpost := measurable_pi_iff.mpr fun _ =>
      ((ContinuousMap.measurable_eval _).comp (measurable_negativeConditionedPostLastExitPath c)).neg
    have hpathLaw : Tendsto (fun k => (⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map (fdyad k)) atTop
        (𝓝 ((⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map rpost)) := by
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun test => ?_
      simp_rw [show ∀ k, (∫ x, test x ∂((⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map (fdyad k) : Measure _)) =
          ∫ p, test (fdyad k p) ∂P from fun k => integral_map (hfdyad k).aemeasurable test.continuous.measurable.aestronglyMeasurable,
        show (∫ x, test x ∂((⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map rpost : Measure _)) =
          ∫ p, test (rpost p) ∂P from integral_map hrpostM.aemeasurable test.continuous.measurable.aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖test‖)
        (fun k => (test.continuous.measurable.comp (hfdyad k)).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun p => test.norm_coe_le_norm _) (ae_of_all _ fun p => ?_)
      have hpath : Tendsto (fun k => dyadicLastExitPathApproximation k c p) atTop (𝓝 (negativeConditionedPostLastExitPath c p)) := by
        have ht : Tendsto (fun k => dyadicLastExitCeilingTime k (negativeLastExitTime p c)) atTop (𝓝 (negativeLastExitTime p c)) :=
          NNReal.tendsto_coe.mp (dyadicLastExitCeilingTime_coe_tendsto (negativeLastExitTime p c))
        exact (continuous_shiftPathAddConstant c).continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
      refine test.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i => ?_)
      have hev : (fun k => fdyad k p i) = fun k => -(dyadicLastExitPathApproximation k c p ⟨(offsets i : ℝ), (hoff i).le⟩) :=
        funext fun k => by simp only [fdyad, dyadicPositiveLastExitRationalEvals, brownianPathRationalEvals, max_eq_left (hoff i).le]
      rw [hev]; exact (continuous_eval_const _).neg.continuousAt.tendsto.comp hpath
    have hB := wienerPathMeasure_isBrownian
    let _ : IsProbabilityMeasure wienerPathMeasure := isProbabilityMeasure_wienerPathMeasure
    have hmix := negativeConditionedDyadicLastExit_finiteProjection_tendsto_entrance hP hB hν hP ⟨c, hc.le⟩ hc n offsets hoff hmono
    have hweak : Tendsto (fun k => (⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map (fdyad k)) atTop (𝓝 μ) := by
      refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem (S := {U : Set (Fin n → ℝ) | IsOpen U})
        (fun _ hU _ hV _ => hU.inter hV) (fun _ hU => hU.measurableSet) (fun U hU _ hx => ⟨U, hU, hU.mem_nhds hx, Subset.rfl⟩)
        fun U hU => ?_
      have hreal : Tendsto (fun k => (((⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map (fdyad k) : Measure _) U).toReal) atTop (𝓝 (M U).toReal) := by
        have heq k : (((⟨P, hP.2.1⟩ : ProbabilityMeasure BrownianPath).map (fdyad k) : Measure _) U).toReal =
            P.real (dyadicPositiveLastExitRationalEvent k c {y | (fun i => y (offsets i)) ∈ U}) := by
          change (P.map (fdyad k) U).toReal = _; rw [Measure.map_apply (hfdyad k) hU.measurableSet]; rfl
        simpa [M, ds] using Tendsto.congr' (Eventually.of_forall fun k => (heq k).symm) (hmix U hU.measurableSet)
      exact (ENNReal.tendsto_toNNReal_iff (measure_ne_top M U) fun _ => measure_ne_top _ _).2
        ((ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top M U)).mp hreal)
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hpathLaw hweak)
  have horig : P.map rorig = volume.withDensity (brownianEntranceFinitePDF ν n ds) := by
    have htimes : brownianFirstHitTimes n ds = ts := by
      cases n with | zero => simp at hn | succ m => exact brownianFirstHitTimes_elapsed m ts htsmono.monotone
    have hfd := negativeConditionedLaw_positiveFDD hP n hn ts hts0 htsmono
    have heqR : rorig = fun p i => -(p (ts i)) := funext fun p i => by simp [rorig, eval, htime i]
    rw [heqR, hfd]
    congr 1; funext x
    rw [brownianEntranceFinitePDF_eq_conditionedPositiveFDDDensity ν hν n ds hds x, htimes, ENNReal.ofReal_max]; simp
  let A : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ S (qidx i)}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {x : Fin n → ℝ | x i ∈ S (qidx i)} by ext x; simp [A]]
    exact MeasurableSet.iInter fun i => (hS (qidx i)).preimage (measurable_pi_apply i)
  have hRect : MeasurableSet (rect I S) := by
    rw [show rect I S = ⋂ q, ⋂ (_ : q ∈ I), {p | eval p q ∈ S q} by ext p; simp [rect]]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => (hS q).preimage ((measurable_pi_apply q).comp hevalM)
  have hpre (f : BrownianPath → BrownianPath) : (fun p i => eval (f p) (qidx i)) ⁻¹' A = f ⁻¹' rect I S := by
    ext p; simp only [mem_preimage, A, rect, mem_ofPred_eq]
    exact ⟨fun hp q hq => by
      have hqi : qidx (e.symm ⟨q, hq⟩) = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
      simpa [hqi] using hp (e.symm ⟨q, hq⟩), fun hp i => hp (qidx i) (e i).property⟩
  rw [Measure.map_apply (measurable_negativeConditionedPostLastExitPath c) hRect, ← hpre (negativeConditionedPostLastExitPath c),
    ← Measure.map_apply (measurable_pi_iff.mpr fun _ => ((ContinuousMap.measurable_eval _).comp (measurable_negativeConditionedPostLastExitPath c)).neg) hA,
    hM, ← horig, Measure.map_apply (measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg) hA, hpre id]; rfl

end DOZZ.Proofs
