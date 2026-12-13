/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Williams.FirstHitSelector
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual lifetime-indexed first-hit reversal density
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology BigOperators CompactlySupported
namespace DOZZ.Proofs

private lemma killed_continuousAt (a : ℝ) (T : ℝ≥0) (x y : ℝ) (hT : T ≠ 0) :
    ContinuousAt (fun z : ℝ≥0 × (ℝ × ℝ) => brownianKilledTransitionPDF a z.1 z.2.1 z.2.2) (T,(x,y)) := by
  have heq : (fun z : ℝ≥0 × (ℝ × ℝ) => brownianKilledTransitionPDF a z.1 z.2.1 z.2.2) = fun z =>
      Real.exp (a*(z.2.2-z.2.1)-a^2*(z.1 : ℝ)/2)*
        (gaussianPDFReal 0 z.1 (max z.2.2 0-max z.2.1 0)-gaussianPDFReal 0 z.1 (max z.2.2 0+max z.2.1 0)) := by
    funext ⟨T',x',y'⟩
    by_cases hx : 0 < x'
    · by_cases hy : 0 < y'
      · simp only [brownianKilledTransitionPDF,ite_eq_left (show 0 < x' ∧ 0 < y' from ⟨hx,hy⟩),
          max_eq_left hx.le,max_eq_left hy.le]
      · simp only [brownianKilledTransitionPDF,ite_eq_right (show ¬(0 < x' ∧ 0 < y') from fun h => hy h.2),
          max_eq_right (not_lt.1 hy),zero_sub,zero_add,gaussianPDFReal,sub_zero,neg_sq,sub_self,mul_zero]
    · simp only [brownianKilledTransitionPDF,ite_eq_right (show ¬(0 < x' ∧ 0 < y') from fun h => hx h.1),
        max_eq_right (not_lt.1 hx),sub_zero,add_zero,sub_self,mul_zero]
  rw [heq]
  have h1 := (continuousAt_brownian_heatPDF T (max y 0-max x 0) hT).comp_of_eq (x := (T,(x,y)))
    (f := fun z : ℝ≥0 × (ℝ × ℝ) => (z.1, max z.2.2 0-max z.2.1 0))
    (continuous_fst.prodMk ((continuous_snd.snd.max continuous_const).sub
      (continuous_snd.fst.max continuous_const))).continuousAt rfl
  have h2 := (continuousAt_brownian_heatPDF T (max y 0+max x 0) hT).comp_of_eq (x := (T,(x,y)))
    (f := fun z : ℝ≥0 × (ℝ × ℝ) => (z.1, max z.2.2 0+max z.2.1 0))
    (continuous_fst.prodMk ((continuous_snd.snd.max continuous_const).add
      (continuous_snd.fst.max continuous_const))).continuousAt rfl
  exact (show Continuous (fun z : ℝ≥0 × (ℝ × ℝ) => Real.exp (a*(z.2.2-z.2.1)-a^2*(z.1 : ℝ)/2)) by
    fun_prop).continuousAt.mul (h1.sub h2)

private lemma finiteDensity_continuousAt (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (c : ℝ) (xs : Fin n → ℝ) (t : ℝ) (hds : ∀ i, 0 < ds i)
    (ht : (brownianFirstHitHorizon n ds : ℝ) < t) :
    ContinuousAt (fun z : (Fin n → ℝ≥0) × (ℝ × ((Fin n → ℝ) × ℝ)) =>
      (brownianFirstHitFinitePDF a n z.1 z.2.1 z.2.2.1 z.2.2.2).toReal) (ds,(c,(xs,t))) := by
  induction n generalizing c t with
  | zero =>
    change ContinuousAt (fun z : (Fin 0 → ℝ≥0) × (ℝ × ((Fin 0 → ℝ) × ℝ)) =>
      (ENNReal.ofReal (brownianFirstHitDensity a z.2.1 z.2.2.2)).toReal) _
    simp_rw [ENNReal.toReal_ofReal']
    exact ((continuousAt_brownianFirstHitDensity_joint a c t ht).comp_of_eq
      (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousAt rfl).max continuousAt_const
  | succ n ih =>
    have hd : Continuous (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => z.1 0) := by fun_prop
    have hx : Continuous (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => z.2.2.1 0) := by fun_prop
    have ht' : (brownianFirstHitHorizon n (Fin.tail ds) : ℝ) < t-(ds 0 : ℝ) := by
      change ((ds 0+brownianFirstHitHorizon n (Fin.tail ds) : ℝ≥0) : ℝ) < t at ht
      rw [NNReal.coe_add] at ht; linarith
    have hk := (killed_continuousAt (-a) (ds 0) c (xs 0) (hds 0).ne').comp_of_eq (x := (ds,(c,(xs,t))))
      (hd.prodMk (continuous_snd.fst.prodMk hx)).continuousAt rfl
    have hr := (ih (Fin.tail ds) (xs 0) (Fin.tail xs) (t-(ds 0 : ℝ)) (fun i => hds i.succ) ht').comp_of_eq
      (x := (ds,(c,(xs,t))))
      (((continuous_pi fun i => continuous_apply i.succ).comp continuous_fst).prodMk
        (hx.prodMk (((continuous_pi fun i => continuous_apply i.succ).comp continuous_snd.snd.fst).prodMk
          (continuous_snd.snd.snd.sub (NNReal.continuous_coe.comp hd))))).continuousAt rfl
    simp_rw [brownianFirstHitFinitePDF,ENNReal.toReal_mul,ENNReal.toReal_ofReal']
    exact (hk.max continuousAt_const).mul hr

private lemma measurable_brownianFirstHitFinitePDF_all (a : ℝ) (n : ℕ) :
    Measurable (fun z : (Fin n → ℝ≥0) × (ℝ × ((Fin n → ℝ) × ℝ)) =>
      brownianFirstHitFinitePDF a n z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  induction n with
  | zero =>
    exact (measurable_brownianFirstHitDensity_joint.comp
      (measurable_const.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).ennreal_ofReal
  | succ n ih =>
    have hd : Measurable (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => z.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have hx : Measurable (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => z.2.2.1 0) :=
      (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hdTail : Measurable (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => Fin.tail z.1) :=
      (continuous_pi (f := (Fin.tail : (Fin (n+1) → ℝ≥0) → Fin n → ℝ≥0)) fun i => continuous_apply i.succ).measurable.comp measurable_fst
    have hxTail : Measurable (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => Fin.tail z.2.2.1) :=
      (continuous_pi (f := (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ)) fun i => continuous_apply i.succ).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    exact ((measurable_brownianKilledTransitionPDF_time (-a)).comp
      (hd.prodMk ((measurable_fst.comp measurable_snd).prodMk hx))).ennreal_ofReal.mul
      (ih.comp (hdTail.prodMk (hx.prodMk (hxTail.prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
          (NNReal.continuous_coe.measurable.comp hd))))))

private lemma elapsed_continuous (n : ℕ) : Continuous (brownianFirstHitElapsed n) := by
  cases n with
  | zero => exact continuous_pi fun i => Fin.elim0 i
  | succ n =>
    exact continuous_pi fun i => Fin.cases (continuous_apply 0)
      (fun j => (continuous_apply j.succ).sub (continuous_apply j.castSucc)) i

/-- The source reversal density, in forward coordinate order, with its absolute lifetime retained. -/
noncomputable def brownianFirstHitReversedPDF (a c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (z : (Fin (n+1) → ℝ) × ℝ) : ℝ≥0∞ :=
  brownianFirstHitFinitePDF a (n+1)
    (brownianFirstHitElapsed (n+1) (fun i => Real.toNNReal z.2-ss i.rev)) c z.1 z.2

theorem measurable_brownianFirstHitReversedPDF (a c : ℝ) (n : ℕ) (ss : Fin (n+1) → ℝ≥0) :
    Measurable (brownianFirstHitReversedPDF a c n ss) :=
  (measurable_brownianFirstHitFinitePDF_all a (n+1)).comp
    (f := fun z : (Fin (n+1) → ℝ) × ℝ =>
      (brownianFirstHitElapsed (n+1) (fun i => Real.toNNReal z.2 - ss i.rev), (c, z)))
    (((elapsed_continuous (n+1)).measurable.comp
      (measurable_pi_iff.2 fun _ => (measurable_real_toNNReal.comp measurable_snd).sub measurable_const)).prodMk
      (measurable_const.prodMk measurable_id))

/-- The actual lifetime-indexed observations in the forward coordinate order used by the cell law. -/
noncomputable def brownianFirstHitReversedObservation (a c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => c-(p (firstPassageTime (driftedBrownianPath a p) c-ss i.rev)+
    a*((firstPassageTime (driftedBrownianPath a p) c-ss i.rev : ℝ≥0) : ℝ))),
    (firstPassageTime (driftedBrownianPath a p) c : ℝ))

private lemma reversal_elapsed_props {n : ℕ} {ss : Fin (n+1) → ℝ≥0} (hss : StrictMono ss)
    {v : ℝ≥0} (hv : ss (Fin.last n) < v) {t : ℝ} (hvt : (v : ℝ) - (ss 0 : ℝ) < t) :
    (∀ i, 0 < brownianFirstHitElapsed (n+1) (fun i => v - ss i.rev) i) ∧
    (brownianFirstHitHorizon (n+1) (brownianFirstHitElapsed (n+1) (fun i => v - ss i.rev)) : ℝ) < t := by
  have hts : StrictMono (fun i : Fin (n+1) => v - ss i.rev) := fun i j hij =>
    tsub_lt_tsub_left_of_le ((hss.monotone (Fin.le_last i.rev)).trans hv.le) (hss (Fin.rev_lt_rev.2 hij))
  refine ⟨brownianFirstHitElapsed_pos (n+1) _ (fun i => tsub_pos_iff_lt.2
      ((hss.monotone (Fin.le_last i.rev)).trans_lt hv)) hts, ?_⟩
  rw [brownianFirstHitHorizon_elapsed n _ hts.monotone,
    Fin.rev_last, NNReal.coe_sub ((hss.monotone (Fin.zero_le _)).trans hv.le)]
  exact hvt

/-- Exhausting the lifetime cutoffs gives the exact reversed observation/lifetime density on its full source domain. -/
theorem brownianPath_firstHit_reversed_observation_density_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0) :
    (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath a p) c}).map
      (brownianFirstHitReversedObservation a c n ss) =
      ((volume.prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | (ss (Fin.last n) : ℝ) < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss) := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hτm : Measurable (fun p : BrownianPath => firstPassageTime (driftedBrownianPath a p) c) :=
    (measurable_firstPassageTime c).comp
      (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable
  have hobs : Measurable (brownianFirstHitReversedObservation a c n ss) :=
    (measurable_pi_iff.2 fun i => by
      have ht := hτm.sub (measurable_const (a := ss i.rev))
      exact measurable_const.sub (((continuous_eval.measurable).comp (measurable_id.prodMk ht)).add
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp ht)))).prodMk
      (NNReal.continuous_coe.measurable.comp hτm)
  let A : ℝ≥0 → Set ((Fin (n+1) → ℝ) × ℝ) := fun u => {z | (u : ℝ) < z.2}
  have hA (u : ℝ≥0) : MeasurableSet (A u) := measurableSet_lt measurable_const measurable_snd
  have hloc (b : ℝ≥0) (hb : ss (Fin.last n) < b) :
      (P.restrict {p : BrownianPath | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}).map
        (brownianFirstHitReversedObservation a c n ss) =
        ((volume.prod volume).restrict (A b)).withDensity (brownianFirstHitReversedPDF a c n ss) := by
    let μ : Measure ((Fin (n+1) → ℝ) × ℝ) := (volume.prod volume).restrict (A b)
    let F : ℕ → ((Fin (n+1) → ℝ) × ℝ) → ℝ≥0∞ := fun m z =>
      brownianFirstHitFinitePDF a (n+1)
        (brownianFirstHitElapsed (n+1)
          (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2
    have hF (m : ℕ) : Measurable (F m) := measurable_brownianSelectedFirstHitPDF a c (n+1)
      (brownianLifetimeCellIndex m) (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
    have hconv_pt (z : (Fin (n+1) → ℝ) × ℝ) (hz : (b : ℝ) < z.2) :
        Tendsto (fun m => F m z) atTop (𝓝 (brownianFirstHitReversedPDF a c n ss z)) := by
      have hzc : (Real.toNNReal z.2 : ℝ) = z.2 := Real.coe_toNNReal z.2 ((NNReal.coe_nonneg b).trans hz.le)
      have ht : ss (Fin.last n) < Real.toNNReal z.2 := hb.trans (NNReal.coe_lt_coe.1 (by rwa [hzc]))
      obtain ⟨hd, hh⟩ := reversal_elapsed_props hss ht (t := z.2) (by linarith [NNReal.coe_pos.2 hs0])
      have hparam : Tendsto (fun m => (brownianFirstHitElapsed (n+1)
          (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2)), (c, (z.1, z.2))))
          atTop (𝓝 (brownianFirstHitElapsed (n+1) (fun i => Real.toNNReal z.2 - ss i.rev), (c, (z.1, z.2)))) :=
        (((elapsed_continuous (n+1)).tendsto _).comp
          (tendsto_pi_nhds.2 fun i => tendsto_brownianReversalGridTimes_selected n ss b z.2 hz i)).prodMk_nhds
          tendsto_const_nhds
      simpa only [Function.comp_def, ENNReal.ofReal_toReal (brownianFirstHitFinitePDF_ne_top a c (n+1) _ _ _),
        brownianFirstHitReversedPDF, F] using
        (ENNReal.continuous_ofReal.tendsto _).comp ((finiteDensity_continuousAt a (n+1) _ c z.1 z.2 hd hh).tendsto.comp hparam)
    have hmass_le : (∫⁻ z, brownianFirstHitReversedPDF a c n ss z ∂μ) ≤ 1 := by
      have hmass : Tendsto (fun m => ∫⁻ z, F m z ∂μ) atTop
          (𝓝 (P {p : BrownianPath | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)})) := by
        refine tendsto_const_nhds.congr' <|
          (tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hs0)).mono fun m hm => ?_
        simpa only [mul_one, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter] using
          brownianPath_firstHit_reversal_grid_lintegral P hB a c ha hc n ss hss b hb m hm (fun _ => 1) measurable_const
      calc _ = ∫⁻ z, liminf (fun m => F m z) atTop ∂μ :=
            lintegral_congr_ae ((ae_restrict_mem (hA b)).mono fun z hz => (hconv_pt z hz).liminf_eq.symm)
        _ ≤ liminf (fun m => ∫⁻ z, F m z ∂μ) atTop := lintegral_liminf_le hF
        _ = _ := hmass.liminf_eq
        _ ≤ 1 := prob_le_one
    have := isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top hmass_le)
    refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
    have hH : Continuous (fun z => (f z : ℝ≥0∞)) := ENNReal.continuous_coe.comp f.continuous
    obtain ⟨M, hM⟩ := (f.hasCompactSupport.isCompact_range f.continuous).bddAbove
    have hMz z : f z ≤ M := hM (mem_range_self z)
    have hleft : Tendsto (fun m => ∫⁻ p in {p | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)},
        (f (brownianSelectedFirstHitObservation a c (n+1) (brownianLifetimeCellIndex m)
          (brownianReversalGridTimes n ss b m) p) : ℝ≥0∞) ∂P) atTop
        (𝓝 (∫⁻ p in {p | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)},
          (f (brownianFirstHitReversedObservation a c n ss p) : ℝ≥0∞) ∂P)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ => (M : ℝ≥0∞))
        (fun m => hH.measurable.comp (measurable_brownianSelectedFirstHitObservation a c (n+1)
          (brownianLifetimeCellIndex m) (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)))
        (fun _ => ae_of_all _ fun _ => ENNReal.coe_le_coe.2 (hMz _))
        (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
        ((ae_restrict_mem (measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp hτm))).mono
          fun p hp => (hH.tendsto _).comp (tendsto_brownianSelectedFirstHitObservation_grid a c n ss b p hp))
    let ε : ℝ≥0 := ss 0 / 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hεs : ε < ss 0 := NNReal.coe_lt_coe.1 (by change (ss 0 : ℝ) / 2 < ss 0; linarith [NNReal.coe_pos.2 hs0])
    let Off : ℝ≥0 × ((Fin (n+1) → ℝ) × ℝ) → ℝ := fun w =>
      (brownianFirstHitFinitePDF a (n+1)
        (brownianFirstHitElapsed (n+1) (fun i => (Real.toNNReal w.2.2 + w.1) - ss i.rev)) c w.2.1 w.2.2).toReal
    have hOff : ContinuousOn Off (Icc 0 ε ×ˢ (tsupport f ∩ {z | (b : ℝ) ≤ z.2})) := fun w hw => by
      have hz0 : 0 ≤ w.2.2 := (NNReal.coe_nonneg b).trans hw.2.2
      have hzc : (Real.toNNReal w.2.2 : ℝ) = w.2.2 := Real.coe_toNNReal w.2.2 hz0
      have ht : ss (Fin.last n) < Real.toNNReal w.2.2 + w.1 :=
        hb.trans_le ((NNReal.coe_le_coe.1 (by rw [hzc]; exact hw.2.2)).trans le_self_add)
      obtain ⟨hd, hh⟩ := reversal_elapsed_props hss ht (t := w.2.2)
        (by rw [NNReal.coe_add, hzc]; linarith [NNReal.coe_lt_coe.2 (hw.1.2.trans_lt hεs)])
      have hm : Continuous (fun w : ℝ≥0 × ((Fin (n+1) → ℝ) × ℝ) =>
          (brownianFirstHitElapsed (n+1) (fun i => (Real.toNNReal w.2.2 + w.1) - ss i.rev),
            (c, (w.2.1, w.2.2)))) :=
        ((elapsed_continuous (n+1)).comp (continuous_pi fun i => by fun_prop)).prodMk
          (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))
      exact (ContinuousAt.comp'
        (g := fun d : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) =>
          (brownianFirstHitFinitePDF a (n+1) d.1 d.2.1 d.2.2.1 d.2.2.2).toReal)
        (f := fun w : ℝ≥0 × ((Fin (n+1) → ℝ) × ℝ) =>
          (brownianFirstHitElapsed (n+1) (fun i => (Real.toNNReal w.2.2 + w.1) - ss i.rev),
            (c, (w.2.1, w.2.2))))
        (finiteDensity_continuousAt a (n+1) _ c w.2.1 w.2.2 hd hh) hm.continuousAt).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (f.hasCompactSupport.inter_right
      (isClosed_le continuous_const continuous_snd))).bddAbove_image hOff
    let B : ((Fin (n+1) → ℝ) × ℝ) → ℝ≥0∞ := (tsupport f).indicator fun _ => ENNReal.ofReal (max C 0) * (M : ℝ≥0∞)
    have hfinB : ∫⁻ z, B z ∂μ ≠ ∞ := by
      rw [lintegral_indicator f.hasCompactSupport.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
        (ne_top_of_le_ne_top f.hasCompactSupport.measure_lt_top.ne (Measure.restrict_apply_le _ _))
    have hright : Tendsto (fun m => ∫⁻ z, F m z * (f z : ℝ≥0∞) ∂μ) atTop
        (𝓝 (∫⁻ z, brownianFirstHitReversedPDF a c n ss z * (f z : ℝ≥0∞) ∂μ)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence B
        (Eventually.of_forall fun m => (hF m).mul hH.measurable) ?_ hfinB
        ((ae_restrict_mem (hA b)).mono fun z hz => ENNReal.Tendsto.mul_const (hconv_pt z hz) (Or.inr ENNReal.coe_ne_top))
      filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hε)] with m hm
      filter_upwards [ae_restrict_mem (hA b)] with z hz
      by_cases hk : z ∈ tsupport f
      · rw [show B z = ENNReal.ofReal (max C 0) * (M : ℝ≥0∞) from Set.indicator_of_mem hk _]
        let r : ℝ≥0 := brownianLifetimeCeiling m z.2 - Real.toNNReal z.2
        have hr : r ≤ ε := tsub_le_iff_right.2 ((brownianLifetimeCeiling_upper m z.2).trans
          (by simpa only [add_comm] using add_le_add_left hm.le (Real.toNNReal z.2)))
        have hOffeq : Off (r, z) = (F m z).toReal := by
          dsimp [Off, F]
          rw [add_tsub_cancel_of_le (brownianLifetimeCeiling_lower m z.2)]
          congr 3; funext i; simp only [brownianReversalGridTimes, brownianLifetimeGridHorizon_selected b m z.2 hz]
        have hd : F m z ≤ ENNReal.ofReal (max C 0) := by
          have hne : F m z ≠ ∞ := brownianFirstHitFinitePDF_ne_top a c (n+1) _ _ _
          rw [← ENNReal.ofReal_toReal hne, ← hOffeq]
          exact ENNReal.ofReal_le_ofReal ((hC (mem_image_of_mem Off ⟨⟨zero_le, hr⟩, hk, hz.le⟩)).trans (le_max_left _ _))
        exact mul_le_mul' hd (ENNReal.coe_le_coe.2 (hMz z))
      · rw [image_eq_zero_of_notMem_tsupport hk, ENNReal.coe_zero, mul_zero]; exact zero_le
    have heq := tendsto_nhds_unique hleft (hright.congr' <|
      (tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hs0)).mono fun m hm =>
        (brownianPath_firstHit_reversal_grid_lintegral P hB a c ha hc n ss hss b hb m hm
          (fun z => (f z : ℝ≥0∞)) hH.measurable).symm)
    rw [← lintegral_map hH.measurable hobs] at heq
    have hden := lintegral_withDensity_eq_lintegral_mul μ (measurable_brownianFirstHitReversedPDF a c n ss) hH.measurable
    simp only [Pi.mul_apply] at hden
    rw [← hden] at heq
    have hint (ν : Measure ((Fin (n+1) → ℝ) × ℝ)) [IsFiniteMeasure ν] :
        Integrable (fun z => (f z : ℝ)) ν :=
      (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport (f.hasCompactSupport.comp_left rfl)
    rw [lintegral_coe_eq_integral _ (hint _), lintegral_coe_eq_integral _ (hint _)] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => NNReal.coe_nonneg _)
      (integral_nonneg fun _ => NNReal.coe_nonneg _)).1 heq
  let b : ℕ → ℝ≥0 := fun m => ss (Fin.last n) + (brownianDyadicMesh m)⁻¹
  have hb (m : ℕ) : ss (Fin.last n) < b m := lt_add_of_pos_right _ (inv_pos.2 (by unfold brownianDyadicMesh; positivity))
  have htend : Tendsto (fun m => (b m : ℝ)) atTop (𝓝 (ss (Fin.last n) : ℝ)) := by
    simpa only [b, Function.comp_def, NNReal.coe_add, NNReal.coe_zero, add_zero, NNReal.coe_inv] using
      (tendsto_const_nhds (x := (ss (Fin.last n) : ℝ))).add ((NNReal.continuous_coe.tendsto 0).comp tendsto_brownianLifetimeMesh_zero)
  have hUnion : (⋃ m, A (b m)) = A (ss (Fin.last n)) := by
    ext z; constructor
    · rintro ⟨_, ⟨m, rfl⟩, hm⟩; exact (NNReal.coe_lt_coe.2 (hb m)).trans hm
    · intro hz; obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hz)).exists; exact mem_iUnion.2 ⟨m, hm⟩
  have he : (P.map (brownianFirstHitReversedObservation a c n ss)).restrict (A (ss (Fin.last n))) =
      ((volume.prod volume).withDensity (brownianFirstHitReversedPDF a c n ss)).restrict (A (ss (Fin.last n))) := by
    rw [← hUnion, Measure.restrict_iUnion_congr]
    intro m
    rw [Measure.restrict_map hobs (hA (b m)), restrict_withDensity (hA (b m))]
    exact hloc (b m) (hb m)
  rw [Measure.restrict_map hobs (hA (ss (Fin.last n))), restrict_withDensity (hA (ss (Fin.last n)))] at he
  rwa [show {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath a p) c} =
    brownianFirstHitReversedObservation a c n ss ⁻¹' A (ss (Fin.last n)) by ext p; exact NNReal.coe_lt_coe.symm]

end DOZZ.Proofs
