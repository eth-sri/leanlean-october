/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.Barrier.FirstHitDensity
public import DOZZ.Statements.Brownian.ConditionedH

/-! # The exact Williams thin-band identity on actual Brownian paths -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DOZZ.Proofs

/-- Staying strictly below a constant level is a measurable whole-path event. -/
theorem measurableSet_brownianPath_below (ε : ℝ) :
    MeasurableSet {p : BrownianPath | ∀ t : ℝ≥0, p t < ε} := by
  have hh := measurableSet_brownianPath_joint_hit.preimage
    (measurable_const.prodMk measurable_id : Measurable (fun p : BrownianPath => (ε, p)))
  convert hh.compl using 1; ext p; simp [not_le]

/-- The actual law of negative-drift Brownian motion conditioned below a positive upper level. -/
noncomputable def brownianBelowConditionedLaw (P : Measure BrownianPath) (ν ε : ℝ) :
    Measure BrownianPath :=
  (ENNReal.ofReal (conditionedH ν ε))⁻¹ •
    (P.restrict {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε}).map (driftedBrownianPath (-ν))

private lemma conditionedH_pos_tb {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) : 0 < conditionedH ν ε := by
  rw [conditionedH, ite_eq_right hν.ne']
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- The actual upper-conditioned future law is normalized, without an entrance-law assumption. -/
theorem isProbabilityMeasure_brownianBelowConditionedLaw (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    IsProbabilityMeasure (brownianBelowConditionedLaw P ν ε) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hM := aemeasurable_driftedBrownianMaximum P hB ν hν
  have hzero : P.map (driftedBrownianMaximum ν) {ε} = 0 := by
    rw [brownianPath_globalMaximum_map P hB ν hν]
    let _ := noAtoms_brownianMaximumReferenceLaw ν; exact measure_singleton ε
  have hne : ∀ᵐ x ∂P.map (driftedBrownianMaximum ν), x ≠ ε := by
    simpa only [ae_iff, Classical.not_not, Set.ofPred_eq_eq_singleton] using hzero
  have hi : P.map (driftedBrownianMaximum ν) (Ici ε) = P.map (driftedBrownianMaximum ν) (Ioi ε) :=
    measure_congr (hne.mono fun _ hx => propext (le_iff_lt_or_eq.trans (or_iff_left hx.symm)))
  have he : {p : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε} =ᵐ[P]
      driftedBrownianMaximum ν ⁻¹' Iio ε :=
    (brownianPath_negativeDrift_maximum_attained_ae P hB ν hν).mono fun p ⟨hb, σ, hσ⟩ => propext ⟨
      fun hh => by have hs := hh σ; change p σ + (-ν) * (σ : ℝ) < ε at hs; change driftedBrownianMaximum ν p < ε; linarith,
      fun hh t => by
        have ht := (le_csSup hb (mem_range_self t)).trans_lt hh
        change p t + (-ν) * (t : ℝ) < ε; linarith⟩
  have hmeas : P {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε} = ENNReal.ofReal (conditionedH ν ε) := by
    rw [measure_congr he, ← Measure.map_apply_of_aemeasurable hM measurableSet_Iio,
      ← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, hi,
      brownianPath_globalMaximum_Ioi P hB ν ε hν hε.le,
      conditionedH, ite_eq_right hν.ne', ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_⟩
  rw [brownianBelowConditionedLaw, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hmD MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, hmeas,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (conditionedH_pos_tb hν hε)).ne' ENNReal.ofReal_ne_top]

/-- Every test of the upper-conditioned law is its exact normalized avoidance integral. -/
theorem lintegral_brownianBelowConditionedLaw (P : Measure BrownianPath) (ν ε : ℝ)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε) =
      (ENNReal.ofReal (conditionedH ν ε))⁻¹ *
        ∫⁻ q in {q | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε},
          G (driftedBrownianPath (-ν) q) ∂P := by
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  rw [brownianBelowConditionedLaw, lintegral_smul_measure, smul_eq_mul, lintegral_map hG hmD]

/-- Conditioning below the band edge restores its exact harmonic mass for every nonnegative test. -/
theorem brownianPath_below_lintegral_eq_conditioned (P : Measure BrownianPath)
    (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q in {q | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε},
      G (driftedBrownianPath (-ν) q) ∂P) =
      ENNReal.ofReal (conditionedH ν ε) * ∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε := by
  rw [lintegral_brownianBelowConditionedLaw P ν ε G hG, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (conditionedH_pos_tb hν hε)).ne'
      ENNReal.ofReal_ne_top, one_mul]

/-- The exact source thin-band identity, including its normalized future law and both scalar factors. -/
theorem brownianPath_williams_thinBand_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν m ε : ℝ)
    (hν : 0 < ν) (hm : 0 < m) (hε : 0 < ε)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p in {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m + ε},
      F (positiveDriftFirstHitSegment (-ν) m p) *
        G (driftedBrownianPath (-ν) (brownianShiftPath
          (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2 * ν * m)) * ENNReal.ofReal (conditionedH ν ε) *
        (∫⁻ p, F (positiveDriftFirstHitSegment ν m p) ∂P) *
        ∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ℱ := brownianRawFiltration (fun t (p : BrownianPath) => p t) (fun t => ContinuousMap.measurable_eval t)
  let driftMark : ℝ → StoppedBrownianPath → StoppedBrownianPath :=
    fun a u => (u.1, stopBrownianPath (driftedBrownianPath a u.2) u.1)
  have hcontDM : ∀ a, Continuous (driftMark a) := fun a =>
    continuous_fst.prodMk (continuous_stopBrownianPath.comp (continuous_fst.prodMk
      (continuous_driftedBrownianPath.comp (continuous_const.prodMk continuous_snd))))
  have hDMstop : ∀ (a : ℝ) (τ : ℝ≥0) (p : BrownianPath),
      driftMark a (τ, stopBrownianPath p τ) = (τ, stopBrownianPath (driftedBrownianPath a p) τ) :=
    fun a τ p => Prod.ext rfl (ContinuousMap.ext fun t => by
      change p (min (min t τ) τ) + a * ((min t τ : ℝ≥0) : ℝ) = p (min t τ) + a * ((min t τ : ℝ≥0) : ℝ)
      rw [min_eq_left (min_le_right _ _)])
  have hmStopped : ∀ (τ : BrownianPath → ℝ≥0) (hτ : IsStoppingTime ℱ (fun p => (τ p : WithTop ℝ≥0))),
      Measurable[hτ.measurableSpace] (fun p => (τ p, stopBrownianPath p (τ p))) := fun τ hτ =>
    (measurable_finite_stoppingTime_stopped _ τ hτ).prodMk <| by
      have ha : StronglyAdapted ℱ (fun t p => stopBrownianPath p t) :=
        fun t => (measurable_stopBrownianPath_raw t).stronglyMeasurable
      have h := measurable_stoppedValue (ha.isStronglyProgressive_of_continuous fun p =>
        continuous_stopBrownianPath.comp (continuous_id.prodMk continuous_const)) hτ
      change Measurable[hτ.measurableSpace] (fun p => stopBrownianPath p ((τ p : WithTop ℝ≥0).untopA)) at h
      simpa only [WithTop.untopA, WithTop.untopD_coe] using h
  have hcapST : ∀ (a c : ℝ) (T : ℝ≥0),
      IsStoppingTime ℱ (fun p => (cappedBrownianFirstPassage c T (driftedBrownianPath a p) : WithTop ℝ≥0)) := by
    intro a c T s
    have hm' : Measurable[ℱ s] (fun p => driftedBrownianPath a (stopBrownianPath p s)) :=
      continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk (measurable_stopBrownianPath_raw s))
    have hcross : MeasurableSet[ℱ s] {p : BrownianPath | ∃ u ≤ s, c ≤ driftedBrownianPath a p u} := by
      have hh := ((ℱ.le s _ (measurableSet_brownianPath_crossing s c))).preimage hm'
      convert hh using 1; ext p; constructor
      · rintro ⟨u, hu, hcu⟩; exact ⟨u, hu, by change c ≤ p (min u s) + a * (u : ℝ); rwa [min_eq_left hu]⟩
      · rintro ⟨u, hu, hcu⟩; exact ⟨u, hu, by change c ≤ p (min u s) + a * (u : ℝ) at hcu; rwa [min_eq_left hu] at hcu⟩
    rw [show {p : BrownianPath | (cappedBrownianFirstPassage c T (driftedBrownianPath a p) : WithTop ℝ≥0) ≤ s} =
        if T ≤ s then univ else {p | ∃ u ≤ s, c ≤ driftedBrownianPath a p u} by
      ext p; simp only [WithTop.coe_le_coe, cappedBrownianFirstPassage_le_iff]
      by_cases hTs : T ≤ s
      · simp [hTs]
      · simp only [hTs, mem_ofPred_eq, false_or]
        exact ⟨fun ⟨u, hus, _, hcu⟩ => ⟨u, hus, hcu⟩,
          fun ⟨u, hus, hcu⟩ => ⟨u, hus, hus.trans (lt_of_not_ge hTs).le, hcu⟩⟩]
    split_ifs; · exact MeasurableSet.univ
    · exact hcross
  have hmD : ∀ a, Measurable (driftedBrownianPath a) := fun a =>
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  -- Finite-horizon restart + opposite-drift tilting for any test G'
  have hfinTilt : ∀ (T : ℝ≥0) (G' : BrownianPath → ℝ≥0∞), Measurable G' →
      (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T},
        F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p),
          stopBrownianPath (driftedBrownianPath (-ν) p) (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p))) *
        G' (driftedBrownianPath (-ν) (brownianShiftPath (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2 * ν * m)) *
        (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath ν p) < T},
          F (cappedBrownianFirstPassage m T (driftedBrownianPath ν p),
            stopBrownianPath (driftedBrownianPath ν p) (cappedBrownianFirstPassage m T (driftedBrownianPath ν p))) ∂P) *
        ∫⁻ q, G' (driftedBrownianPath (-ν) q) ∂P := by
    intro T G' hG'
    -- Part A: factor future G' at negative-drift stopping time τn
    let τn := fun p => cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)
    have hτn := hcapST (-ν) m T
    have hHn : MeasurableSet {p | τn p < T} :=
      measurableSet_lt (measurable_finite_brownian_stoppingTime _ τn hτn) measurable_const
    let Xn : BrownianPath → StoppedBrownianPath := fun p => (τn p, stopBrownianPath (driftedBrownianPath (-ν) p) (τn p))
    have hXn : Measurable[hτn.measurableSpace] Xn := by
      convert (hcontDM (-ν)).measurable.comp (hmStopped τn hτn) using 1; funext p; exact (hDMstop (-ν) _ p).symm
    have hmXn : Measurable Xn := hXn.mono hτn.measurableSpace_le le_rfl
    have hmVn : Measurable (fun p => brownianShiftPath (τn p) p) :=
      continuous_brownianShiftPath.measurable.comp
        ((measurable_finite_brownian_stoppingTime _ τn hτn).prodMk measurable_id)
    let F1 : StoppedBrownianPath → ℝ≥0∞ := (Prod.fst ⁻¹' Iio T).indicator F
    have hF1 : Measurable F1 := hF.indicator (measurableSet_Iio.preimage measurable_fst)
    have hfact : (∫⁻ p in {p | τn p < T}, F (Xn p) * G' (driftedBrownianPath (-ν) (brownianShiftPath (τn p) p)) ∂P) =
        (∫⁻ p in {p | τn p < T}, F (Xn p) ∂P) * ∫⁻ q, G' (driftedBrownianPath (-ν) q) ∂P := by
      have hJ : Measurable (fun z : StoppedBrownianPath × BrownianPath => F1 z.1 * G' (driftedBrownianPath (-ν) z.2)) :=
        (hF1.comp measurable_fst).mul (hG'.comp ((hmD (-ν)).comp measurable_snd))
      have h1 : (∫⁻ p, F1 (Xn p) * G' (driftedBrownianPath (-ν) (brownianShiftPath (τn p) p)) ∂P) =
          (∫⁻ p, F1 (Xn p) ∂P) * ∫⁻ q, G' (driftedBrownianPath (-ν) q) ∂P := by
        rw [← lintegral_map hJ (hmXn.prodMk hmVn),
          brownianPath_bounded_restart_joint_map P hB τn hτn T (fun _ => cappedBrownianFirstPassage_le m T _) Xn hXn,
          lintegral_prod_mul (f := F1) (g := fun q => G' (driftedBrownianPath (-ν) q))
            hF1.aemeasurable (hG'.comp (hmD (-ν))).aemeasurable, lintegral_map hF1 hmXn]
      rw [show (fun p => F1 (Xn p) * G' (driftedBrownianPath (-ν) (brownianShiftPath (τn p) p))) =
            {p | τn p < T}.indicator (fun p => F (Xn p) * G' (driftedBrownianPath (-ν) (brownianShiftPath (τn p) p))) by
          funext p; simp only [F1, Xn, Set.indicator_apply, mem_ofPred_eq, mem_preimage, mem_Iio]; split_ifs <;> simp,
        show (fun p => F1 (Xn p)) = {p | τn p < T}.indicator (fun p => F (Xn p)) by
          funext p; simp only [F1, Xn, Set.indicator_apply, mem_ofPred_eq, mem_preimage, mem_Iio],
        lintegral_indicator hHn, lintegral_indicator hHn] at h1
      exact h1
    -- Part B: tilt negative drift to positive drift on {τn < T}
    rw [hfact]; congr 1
    let τp := fun p => cappedBrownianFirstPassage m T (driftedBrownianPath ν p)
    have hτp := hcapST ν m T
    have hmτp := measurable_finite_brownian_stoppingTime _ τp hτp
    have hHp : MeasurableSet {p | τp p < T} := measurableSet_lt hmτp measurable_const
    let Xp : BrownianPath → StoppedBrownianPath := fun p => (τp p, stopBrownianPath (driftedBrownianPath ν p) (τp p))
    have hmXp : Measurable Xp := by
      have h : Measurable[hτp.measurableSpace] Xp := by
        convert (hcontDM ν).measurable.comp (hmStopped τp hτp) using 1; funext p; exact (hDMstop ν _ p).symm
      exact h.mono hτp.measurableSpace_le le_rfl
    let J : BrownianPath → ℝ≥0∞ := {p | τp p < T}.indicator (fun p => F (Xp p))
    have hJ : Measurable J := (hF.comp hmXp).indicator hHp
    have hJstop : ∀ p : BrownianPath, J (stopBrownianPath p T) = J p := fun p => by
      have ht : τp (stopBrownianPath p T) = τp p := by
        unfold τp cappedBrownianFirstPassage; congr 2; ext u
        change (u ≤ T ∧ m ≤ p (min u T) + ν * (u : ℝ)) ↔ (u ≤ T ∧ m ≤ p u + ν * (u : ℝ))
        by_cases hu : u ≤ T; · simp [min_eq_left hu]
        · simp [hu]
      have hsp : stopBrownianPath (driftedBrownianPath ν (stopBrownianPath p T)) (τp p) =
          stopBrownianPath (driftedBrownianPath ν p) (τp p) := ContinuousMap.ext fun t => by
        change p (min (min t (τp p)) T) + ν * ((min t (τp p) : ℝ≥0) : ℝ) =
          p (min t (τp p)) + ν * ((min t (τp p) : ℝ≥0) : ℝ)
        rw [min_eq_left ((min_le_right _ _).trans (cappedBrownianFirstPassage_le m T _))]
      simp only [J, Xp, Set.indicator_apply, mem_ofPred_eq, ht, hsp]
    have htilt := brownianFiniteTilt_stoppedPath_lintegral_all P hB.toIsPreBrownianReal (-2 * ν) T J hJ
    have hds : ∀ p, driftedBrownianPath ν (driftedBrownianPath (-2 * ν) p) = driftedBrownianPath (-ν) p :=
      fun p => ContinuousMap.ext fun t => by change (p t + (-2 * ν) * (t : ℝ)) + ν * (t : ℝ) = p t + (-ν) * (t : ℝ); ring
    rw [show (fun p => J (stopBrownianPath (driftedBrownianPath (-2 * ν) p) T)) =
          {p | τn p < T}.indicator (fun p => F (Xn p)) by
        funext p; rw [hJstop]; simp only [J, Xp, Xn, τp, τn, hds, Set.indicator_apply, mem_ofPred_eq],
      lintegral_indicator hHn] at htilt
    let L : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * ν * m))
    let F' : StoppedBrownianPath → ℝ≥0∞ := (Prod.fst ⁻¹' Iio T).indicator (fun u => L * F (driftMark ν u))
    have hF' : Measurable F' := (measurable_const.mul (hF.comp (hcontDM ν).measurable)).indicator
      (measurableSet_Iio.preimage measurable_fst)
    have hrem : (∫⁻ p, F' (τp p, stopBrownianPath p (τp p)) *
        brownianGaussianLikelihood (-2 * ν) (T - τp p) (brownianShiftPath (τp p) p (T - τp p)) ∂P) =
        ∫⁻ p, F' (τp p, stopBrownianPath p (τp p)) ∂P := by
      let X0 : BrownianPath → StoppedBrownianPath := fun p => (τp p, stopBrownianPath p (τp p))
      have hX0 := hmStopped τp hτp; have hmX0 := hX0.mono hτp.measurableSpace_le le_rfl
      have hmV0 : Measurable (fun p => brownianShiftPath (τp p) p) :=
        continuous_brownianShiftPath.measurable.comp (hmτp.prodMk measurable_id)
      let G0 : StoppedBrownianPath × BrownianPath → ℝ≥0∞ :=
        fun z => F' z.1 * brownianGaussianLikelihood (-2 * ν) (T - z.1.1) (z.2 (T - z.1.1))
      have hG0 : Measurable G0 := (hF'.comp measurable_fst).mul
        ((measurable_brownian_remainingLikelihood (-2 * ν) T).comp (measurable_fst.fst.prodMk measurable_snd))
      calc _ = ∫⁻ z, G0 z ∂P.map (fun p => (X0 p, brownianShiftPath (τp p) p)) :=
            (lintegral_map hG0 (hmX0.prodMk hmV0)).symm
        _ = ∫⁻ z, G0 z ∂(P.map X0).prod P := by
            rw [brownianPath_bounded_restart_joint_map P hB τp hτp T (fun _ => cappedBrownianFirstPassage_le m T _) X0 hX0]
        _ = ∫⁻ u, ∫⁻ p, G0 (u, p) ∂P ∂P.map X0 := lintegral_prod G0 hG0.aemeasurable
        _ = ∫⁻ u, F' u ∂P.map X0 := lintegral_congr fun u => by
            change (∫⁻ p, F' u * brownianGaussianLikelihood (-2 * ν) (T - u.1) (p (T - u.1)) ∂P) = F' u
            rw [lintegral_const_mul (F' u) (show Measurable (fun p : BrownianPath =>
              brownianGaussianLikelihood (-2 * ν) (T - u.1) (p (T - u.1))) from
              (measurable_brownianGaussianLikelihood (-2 * ν) (T - u.1)).comp (ContinuousMap.measurable_eval _)),
              brownian_lintegral_gaussianLikelihood_one P hB.toIsPreBrownianReal (-2 * ν) (T - u.1), mul_one]
        _ = _ := lintegral_map hF' hmX0
    have hr : (fun p => brownianGaussianLikelihood (-2 * ν) T (p T) * J (stopBrownianPath p T)) =ᵐ[P]
        fun p => F' (τp p, stopBrownianPath p (τp p)) *
          brownianGaussianLikelihood (-2 * ν) (T - τp p) (brownianShiftPath (τp p) p (T - τp p)) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with p hp0
      rw [hJstop]
      by_cases hp : τp p < T
      · have hτT := cappedBrownianFirstPassage_le m T (driftedBrownianPath ν p)
        have hv : p (τp p) + ν * (τp p : ℝ) = m :=
          cappedBrownianFirstPassage_value m T (driftedBrownianPath ν p)
            (by change p 0 + ν * (0 : ℝ) < m; simpa [hp0] using hm) hp
        have hfac : brownianGaussianLikelihood (-2 * ν) T (p T) = L *
            brownianGaussianLikelihood (-2 * ν) (T - τp p) (brownianShiftPath (τp p) p (T - τp p)) := by
          have he : p (τp p) + brownianShiftPath (τp p) p (T - τp p) = p T := by
            change p (τp p) + (p (τp p + (T - τp p)) - p (τp p)) = p T; rw [add_tsub_cancel_of_le hτT]; ring
          have hL : brownianGaussianLikelihood (-2 * ν) (τp p) (p (τp p)) = L := by
            unfold L brownianGaussianLikelihood; congr 2
            change (-2 * ν) * p (τp p) - (-2 * ν) ^ 2 * (τp p : ℝ) / 2 = -2 * ν * m
            rw [show (-2 * ν) * p (τp p) - (-2 * ν) ^ 2 * (τp p : ℝ) / 2 =
              (-2 * ν) * (p (τp p) + ν * (τp p : ℝ)) by ring, hv]
          rw [← hL, ← brownianGaussianLikelihood_add, add_tsub_cancel_of_le hτT, he]
        simp only [J, F', Xp, Set.indicator_apply, mem_ofPred_eq, mem_preimage, mem_Iio,
          ite_eq_left hp, hDMstop, hfac]
        exact mul_right_comm _ _ _
      · simp only [J, F', Set.indicator_apply, mem_ofPred_eq, mem_preimage, mem_Iio,
          ite_eq_right hp, mul_zero, zero_mul]
    calc _ = ∫⁻ p, brownianGaussianLikelihood (-2 * ν) T (p T) * J (stopBrownianPath p T) ∂P := htilt
      _ = ∫⁻ p, F' (τp p, stopBrownianPath p (τp p)) ∂P := (lintegral_congr_ae hr).trans hrem
      _ = L * ∫⁻ p in {p | τp p < T}, F (Xp p) ∂P := by
          rw [show (fun p => F' (τp p, stopBrownianPath p (τp p))) = fun p => L * J p by
            funext p; simp only [F', J, Xp, Set.indicator_apply, mem_ofPred_eq, mem_preimage, mem_Iio, hDMstop]
            split_ifs <;> simp, lintegral_const_mul L hJ, lintegral_indicator hHp]
  -- Infinite-horizon limit via monotone convergence on T = n + 1, applied to G' = E.indicator G
  let E : Set BrownianPath := {q | ∀ t : ℝ≥0, q t < ε}
  let G' : BrownianPath → ℝ≥0∞ := E.indicator G
  have hG' : Measurable G' := hG.indicator (measurableSet_brownianPath_below ε)
  let Ev : ℝ → Set BrownianPath := fun a => {p | ∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u}
  let S : ℝ → ℕ → Set BrownianPath := fun a n =>
    {p | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧ firstPassageTime (driftedBrownianPath a p) m < (n : ℝ≥0) + 1}
  have hcap_eq : ∀ (a : ℝ) (T : ℝ≥0) (H : ℝ≥0 × BrownianPath → ℝ≥0∞),
      (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath a p) < T},
        H (cappedBrownianFirstPassage m T (driftedBrownianPath a p), p) ∂P) =
      ∫⁻ p in {p | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧ firstPassageTime (driftedBrownianPath a p) m < T},
        H (firstPassageTime (driftedBrownianPath a p) m, p) ∂P := fun a T H => by
    have hiff : ∀ p : BrownianPath, cappedBrownianFirstPassage m T p < T ↔
        (∃ u : ℝ≥0, m ≤ p u) ∧ firstPassageTime p m < T := fun p => ⟨fun hc => by
      have hh : m ≤ p (cappedBrownianFirstPassage m T p) :=
        (cappedBrownianFirstPassage_mem m T p).elim (·.2) fun he => (hc.ne he).elim
      exact ⟨⟨_, hh⟩, firstPassageTime_eq_capped_of_hit p m T ⟨_, cappedBrownianFirstPassage_le m T p, hh⟩ ▸ hc⟩,
      fun ⟨hh, ht⟩ => firstPassageTime_eq_capped_of_hit p m T ⟨_, ht.le, firstPassageTime_mem p m hh⟩ ▸ ht⟩
    rw [show {p : BrownianPath | cappedBrownianFirstPassage m T (driftedBrownianPath a p) < T} =
        {p | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧ firstPassageTime (driftedBrownianPath a p) m < T} from
      Set.ext fun p => hiff _]
    refine setLIntegral_congr_fun ((measurableSet_brownianPath_joint_hit.preimage
      (measurable_const.prodMk (hmD a))).inter (measurableSet_lt
        (measurable_coe_nnreal_real.comp ((measurable_firstPassageTime m).comp (hmD a))) measurable_const)) fun p hp => ?_
    rw [firstPassageTime_eq_capped_of_hit _ m T ⟨_, hp.2.le, firstPassageTime_mem _ m hp.1⟩]
  have hmono : ∀ a, Monotone (S a) := fun a _ _ hnk _ hp =>
    ⟨hp.1, hp.2.trans_le (by exact_mod_cast Nat.add_le_add_right hnk 1)⟩
  have hunion : ∀ a, (⋃ n, S a n) = Ev a := fun a => Set.ext fun p => by
    simp only [S, Ev, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨_, hh, _⟩ => hh, fun hh => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (firstPassageTime (driftedBrownianPath a p) m : ℝ)
    exact ⟨n, hh, (by exact_mod_cast hn : firstPassageTime _ m < (n : ℝ≥0)).trans (lt_add_one _)⟩
  have hfull : (∫⁻ p in Ev (-ν), F (positiveDriftFirstHitSegment (-ν) m p) *
      G' (driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2 * ν * m)) * (∫⁻ p, F (positiveDriftFirstHitSegment ν m p) ∂P) *
        ∫⁻ q, G' (driftedBrownianPath (-ν) q) ∂P := by
    calc _ = ⨆ n, ∫⁻ p in S (-ν) n, F (positiveDriftFirstHitSegment (-ν) m p) *
            G' (driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P := by
          rw [← hunion (-ν)]; exact setLIntegral_iUnion_of_directed _ (hmono (-ν)).directed_le
      _ = ⨆ n, ENNReal.ofReal (Real.exp (-2 * ν * m)) *
            (∫⁻ p in S ν n, F (positiveDriftFirstHitSegment ν m p) ∂P) *
            ∫⁻ q, G' (driftedBrownianPath (-ν) q) ∂P := iSup_congr fun n => by
          dsimp only [S]
          have hL := hcap_eq (-ν) ((n : ℝ≥0) + 1) (fun z => F (z.1, stopBrownianPath (driftedBrownianPath (-ν) z.2) z.1) *
            G' (driftedBrownianPath (-ν) (brownianShiftPath z.1 z.2)))
          have hR := hcap_eq ν ((n : ℝ≥0) + 1) (fun z => F (z.1, stopBrownianPath (driftedBrownianPath ν z.2) z.1))
          exact hL.symm.trans ((hfinTilt ((n : ℝ≥0) + 1) G' hG').trans (by rw [hR]; rfl))
      _ = ENNReal.ofReal (Real.exp (-2 * ν * m)) * (∫⁻ p in Ev ν, F (positiveDriftFirstHitSegment ν m p) ∂P) *
            ∫⁻ q, G' (driftedBrownianPath (-ν) q) ∂P := by
          rw [← ENNReal.iSup_mul, ← ENNReal.mul_iSup,
            ← setLIntegral_iUnion_of_directed _ (hmono ν).directed_le, hunion ν]
      _ = _ := by
          have hEp : P.restrict (Ev ν) = P :=
            Measure.restrict_eq_self_of_ae_mem (brownianPath_positiveDrift_hits_ae P hB ν m hν)
          rw [hEp]
  -- Match band event with hit + avoidance, then normalize avoidance integral
  let B : Set BrownianPath := {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m + ε}
  let V : BrownianPath → BrownianPath := fun p => driftedBrownianPath (-ν)
    (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)
  have hEvM : MeasurableSet (Ev (-ν)) := measurableSet_brownianPath_joint_hit.preimage (measurable_const.prodMk (hmD (-ν)))
  have hBset : NullMeasurableSet B P := (aemeasurable_driftedBrownianMaximum P hB ν hν).nullMeasurableSet_preimage measurableSet_Ico
  have hl : (Ev (-ν)).indicator (fun p => F (positiveDriftFirstHitSegment (-ν) m p) * G' (V p)) =ᵐ[P]
      B.indicator (fun p => F (positiveDriftFirstHitSegment (-ν) m p) * G (V p)) := by
    filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν, hB.eval_zero_ae_eq_zero] with p ⟨hb, σ, hσ⟩ hp0
    let X := driftedBrownianPath (-ν) p; let τ := firstPassageTime X m
    have hX0 : X 0 < m := by change p 0 + (-ν) * (0 : ℝ) < m; simpa [hp0] using hm
    have hmax : ∀ t : ℝ≥0, p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p := fun t => le_csSup hb (mem_range_self t)
    have hband : p ∈ B ↔ p ∈ Ev (-ν) ∧ V p ∈ E := ⟨fun ⟨hlo, hhi⟩ => by
      have hh : ∃ u : ℝ≥0, m ≤ X u := ⟨σ, by change m ≤ p σ + (-ν) * (σ : ℝ); linarith⟩
      have hv : p τ + (-ν) * (τ : ℝ) = m := firstPassageTime_value_of_hit X m hX0 hh
      refine ⟨hh, fun t => ?_⟩
      have ht := (hmax (τ + t)).trans_lt hhi; rw [NNReal.coe_add] at ht
      change (p (τ + t) - p τ) + (-ν) * (t : ℝ) < ε; linarith,
      fun ⟨hh, hfut⟩ => by
        have hv : p τ + (-ν) * (τ : ℝ) = m := firstPassageTime_value_of_hit X m hX0 hh
        refine ⟨by linarith [hmax τ], ?_⟩
        by_cases hστ : σ ≤ τ
        · have hle : p σ + (-ν) * (σ : ℝ) ≤ m := by
            rcases hστ.eq_or_lt with rfl | hlt
            · exact hv.le
            · exact (not_le.mp fun h => (not_le.mpr hlt) (csInf_le (s := {u : ℝ≥0 | m ≤ X u}) (OrderBot.bddBelow _) h)).le
          linarith
        · have hτσ : τ ≤ σ := (lt_of_not_ge hστ).le
          have ht := hfut (σ - τ)
          change (p (τ + (σ - τ)) - p τ) + (-ν) * ((σ - τ : ℝ≥0) : ℝ) < ε at ht
          rw [add_tsub_cancel_of_le hτσ, NNReal.coe_sub hτσ] at ht; linarith⟩
    by_cases hhit : p ∈ Ev (-ν)
    · by_cases hav : V p ∈ E
      · simp only [Set.indicator_apply, ite_eq_left hhit, ite_eq_left hav, G', ite_eq_left (hband.mpr ⟨hhit, hav⟩)]
      · simp only [Set.indicator_apply, ite_eq_left hhit, ite_eq_right hav, G', mul_zero,
          ite_eq_right (fun h => hav (hband.mp h).2)]
    · simp only [Set.indicator_apply, ite_eq_right hhit, ite_eq_right (fun h => hhit (hband.mp h).1)]
  have hbelow : MeasurableSet {q : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε} :=
    (measurableSet_brownianPath_below ε).preimage (hmD (-ν))
  rw [← lintegral_indicator hEvM, lintegral_congr_ae hl, lintegral_indicator₀ hBset,
    show (fun q => G' (driftedBrownianPath (-ν) q)) =
        {q : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε}.indicator
          (fun q => G (driftedBrownianPath (-ν) q)) by funext q; simp only [G', E, Set.indicator_apply, mem_ofPred_eq],
    lintegral_indicator hbelow,
    brownianPath_below_lintegral_eq_conditioned P ν ε hν hε G hG] at hfull
  rw [hfull]; ring

end DOZZ.Proofs
