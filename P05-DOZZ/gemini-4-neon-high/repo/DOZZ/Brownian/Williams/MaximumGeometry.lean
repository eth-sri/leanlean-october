/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Barrier.KilledMarkov
public import DOZZ.Brownian.WilliamsMaximumLaw
public import DOZZ.Statements.Brownian.BrownianPostMaximumPath
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

theorem brownianPath_negativeDrift_maximum_attained_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, BddAbove (range (fun t : ℝ≥0 => p t - ν * (t : ℝ))) ∧
      ∃ σ : ℝ≥0, p σ - ν * (σ : ℝ) = driftedBrownianMaximum ν p := by
  have hexp : ∀ c : ℝ, 0 < c → (∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ)))) ≠ ∞ := fun c hc => by
    simp_rw [show ∀ n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ))) = (ENNReal.ofReal (Real.exp (-c))) ^ n from
      fun n => by rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))).ne'
  have hA : (∑' n : ℕ, P {p : BrownianPath | ν * (n : ℝ) / 4 < p (n : ℝ≥0)}) ≠ ∞ :=
    ne_top_of_le_ne_top (hexp (ν ^ 2 / 32) (by positivity)) (ENNReal.tsum_le_tsum fun n => by
      have hb := brownian_terminal_event_bound hB.toIsPreBrownianReal (n : ℝ≥0) (-ν / 4) (-ν ^ 2 * (n : ℝ) / 16)
        {p : BrownianPath | ν * (n : ℝ) / 4 < p (n : ℝ≥0)} fun p hp => by
          nlinarith [mul_le_mul_of_nonpos_left hp.le (show -ν / 4 ≤ 0 by linarith)]
      convert hb using 2; congr 1; rw [NNReal.coe_natCast]; ring)
  have hC : (∑' n : ℕ, P {p : BrownianPath | ∃ u : ℝ≥0, ν * (n : ℝ) / 4 < p ((n : ℝ≥0) + u) - p (n : ℝ≥0) - ν * (u : ℝ)}) ≠ ∞ := by
    simp_rw [show ∀ n : ℕ, P {p : BrownianPath | ∃ u : ℝ≥0, ν * (n : ℝ) / 4 < p ((n : ℝ≥0) + u) - p (n : ℝ≥0) - ν * (u : ℝ)} =
      ENNReal.ofReal (Real.exp (-(ν ^ 2 / 2) * (n : ℝ))) from fun n => by
        convert negativeDriftBrownian_maximum_tail P (fun u p => p ((n : ℝ≥0) + u) - p (n : ℝ≥0))
          (hB.shift (n : ℝ≥0)) ν (ν * (n : ℝ) / 4) hν (by positivity) using 2; congr 1; ring]
    exact hexp (ν ^ 2 / 2) (by positivity)
  filter_upwards [ae_eventually_notMem hA, ae_eventually_notMem hC] with p hpA hpC
  have hesc : Tendsto (fun t : ℝ≥0 => p t - ν * (t : ℝ)) atTop atBot := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpA.and hpC)
    refine tendsto_atBot.mpr fun R => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (-2 * R / ν))
    have hnN : N ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
    have hR : -ν * (n : ℝ) / 2 ≤ R := by
      have hh := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) hν.le
      rw [show (-2 * R / ν) * ν = -2 * R by field_simp] at hh; linarith
    refine eventually_atTop.mpr ⟨(n : ℝ≥0), fun t ht => ?_⟩
    have hx : p (n : ℝ≥0) ≤ ν * (n : ℝ) / 4 := not_lt.mp (hN n hnN).1
    have hy : p ((n : ℝ≥0) + (t - (n : ℝ≥0))) - p (n : ℝ≥0) - ν * ((t - (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ ν * (n : ℝ) / 4 :=
      not_lt.mp fun h => (hN n hnN).2 ⟨t - (n : ℝ≥0), h⟩
    rw [add_tsub_cancel_of_le ht, NNReal.coe_sub ht, NNReal.coe_natCast] at hy; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_atBot.mp hesc) (p 0))
  obtain ⟨σ, hσ⟩ := brownianPath_runningMaximum_attained (driftedBrownianPath (-ν) p) T
  have hmax : ∀ t : ℝ≥0, p t - ν * (t : ℝ) ≤ p σ.1 - ν * (σ.1 : ℝ) := fun t => by
    by_cases ht : t ≤ T
    · have hh := le_ciSup (brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) T) (⟨t, ht⟩ : Iic T)
      rw [hσ] at hh; change p t + (-ν) * (t : ℝ) ≤ p σ.1 + (-ν) * (σ.1 : ℝ) at hh; linarith
    · have hh0 := le_ciSup (brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) T)
        (⟨(0 : ℝ≥0), (zero_le : (0 : ℝ≥0) ≤ T)⟩ : Iic T)
      rw [hσ] at hh0; change p 0 + (-ν) * (0 : ℝ) ≤ p σ.1 + (-ν) * (σ.1 : ℝ) at hh0
      linarith [hT t (le_of_not_ge ht)]
  have hb : BddAbove (range (fun t : ℝ≥0 => p t - ν * (t : ℝ))) := ⟨p σ.1 - ν * (σ.1 : ℝ), by rintro _ ⟨t, rfl⟩; exact hmax t⟩
  exact ⟨hb, σ.1, le_antisymm (le_csSup hb (mem_range_self σ.1)) (csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hmax t))⟩

theorem aemeasurable_driftedBrownianMaximum (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (driftedBrownianMaximum ν) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ := hDc.to_subtype
  exact (Measurable.iSup fun u : D => (ContinuousMap.measurable_eval u.1).sub measurable_const).aemeasurable.congr
    ((brownianPath_negativeDrift_maximum_attained_ae P hB ν hν).mono fun p hp =>
      hDd.ciSup (p.continuous.sub (continuous_const.mul NNReal.continuous_coe)) hp.1)

private theorem firstPassageTime_globalMaximum (ν : ℝ) (p : BrownianPath)
    (hb : BddAbove (range (fun t : ℝ≥0 => p t - ν * (t : ℝ)))) :
    firstPassageTime (driftedBrownianPath (-ν) p) (driftedBrownianMaximum ν p) =
      driftedBrownianMaximumTime ν p := by
  unfold firstPassageTime driftedBrownianMaximumTime; congr 1; ext t
  change driftedBrownianMaximum ν p ≤ p t + (-ν) * (t : ℝ) ↔ p t - ν * (t : ℝ) = driftedBrownianMaximum ν p
  have hh : p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p := le_csSup hb (mem_range_self t)
  simp only [neg_mul, ← sub_eq_add_neg]; exact ⟨fun h => le_antisymm hh h, fun h => h.ge⟩

theorem aemeasurable_driftedBrownianMaximumTime (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (driftedBrownianMaximumTime ν) P :=
  (measurable_firstPassageTime_joint.comp_aemeasurable
    ((aemeasurable_driftedBrownianMaximum P hB ν hν).prodMk
      (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable)).congr
    ((brownianPath_negativeDrift_maximum_attained_ae P hB ν hν).mono fun p hp =>
      firstPassageTime_globalMaximum ν p hp.1)

theorem aemeasurable_brownianPreMaximumSegment (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (brownianPreMaximumSegment ν) P := by
  have hσ := aemeasurable_driftedBrownianMaximumTime P hB ν hν
  have hd : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  convert hσ.prodMk (continuous_stopBrownianPath.measurable.comp_aemeasurable (hσ.prodMk hd.aemeasurable)) using 1
  funext p; dsimp only [brownianPreMaximumSegment, Function.comp_def]; congr 2; ext t
  change p t - ν * (t : ℝ) = p t + (-ν) * (t : ℝ); ring

theorem aemeasurable_brownianPostMaximumPath (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (brownianPostMaximumPath ν) P := by
  have hσ := aemeasurable_driftedBrownianMaximumTime P hB ν hν
  have hd : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hc : Continuous (fun z : (ℝ≥0 × BrownianPath) × ℝ => (⟨fun t => z.1.2 (z.1.1 + t) - z.2, by fun_prop⟩ : BrownianPath)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun z : ((ℝ≥0 × BrownianPath) × ℝ) × ℝ≥0 => z.1.1.2 (z.1.1.1 + z.2) - z.1.2)
      exact (continuous_eval.comp (continuous_fst.fst.snd.prodMk (continuous_fst.fst.fst.add continuous_snd))).sub continuous_fst.snd)
  convert hc.measurable.comp_aemeasurable ((hσ.prodMk hd.aemeasurable).prodMk (aemeasurable_driftedBrownianMaximum P hB ν hν)) using 1
  funext p; ext t
  change p (driftedBrownianMaximumTime ν p + t) - ν * ((driftedBrownianMaximumTime ν p + t : ℝ≥0) : ℝ) - driftedBrownianMaximum ν p =
    p (driftedBrownianMaximumTime ν p + t) + (-ν) * ((driftedBrownianMaximumTime ν p + t : ℝ≥0) : ℝ) - driftedBrownianMaximum ν p
  ring

theorem brownianPath_globalMaximum_Ioi (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hν : 0 < ν) (hx : 0 ≤ x) :
    P.map (driftedBrownianMaximum ν) (Ioi x) = ENNReal.ofReal (Real.exp (-2 * ν * x)) := by
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum P hB ν hν) measurableSet_Ioi]
  have he : (fun p => driftedBrownianMaximum ν p ∈ Ioi x) =ᵐ[P]
      (fun p : BrownianPath => ∃ t : ℝ≥0, x < p t - ν * (t : ℝ)) :=
    (brownianPath_negativeDrift_maximum_attained_ae P hB ν hν).mono fun p hp =>
      propext ⟨fun h => let ⟨σ, hσ⟩ := hp.2; ⟨σ, hσ ▸ h⟩,
        fun ⟨t, ht⟩ => ht.trans_le (le_csSup hp.1 (mem_range_self t))⟩
  exact (measure_congr he).trans (brownianPath_negativeDrift_maximum_tail P hB ν x hν hx)

theorem brownianPath_globalMaximum_nonneg_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, 0 ≤ driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν, hB.eval_zero_ae_eq_zero] with p hp hp0
  have hh := le_csSup hp.1 (mem_range_self (0 : ℝ≥0))
  change p 0 - ν * (0 : ℝ) ≤ driftedBrownianMaximum ν p at hh
  simpa only [mul_zero, sub_zero, hp0] using hh

theorem brownianPath_globalMaximum_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    P.map (driftedBrownianMaximum ν) = brownianMaximumReferenceLaw ν := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (show 0 < 2 * ν by positivity)
  rw [brownianMaximumReferenceLaw_eq_expMeasure]
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [← ofReal_cdf (expMeasure (2 * ν)) x, cdf_expMeasure_eq (by positivity : 0 < 2 * ν)]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      brownianPath_globalMaximum_Ioi P hB ν x hν hx, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact congrArg (fun r : ℝ => (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp r)) (by ring)
  · rw [ite_eq_right hx, ENNReal.ofReal_zero,
      Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum P hB ν hν) measurableSet_Iic]
    have hnull : P {p | driftedBrownianMaximum ν p < 0} = 0 := by
      have hh : ∀ᵐ p ∂P, ¬driftedBrownianMaximum ν p < 0 :=
        (brownianPath_globalMaximum_nonneg_ae P hB ν hν).mono fun _ => not_lt.mpr
      simpa only [ae_iff, Classical.not_not] using hh
    exact measure_mono_null (fun p hp => hp.trans_lt (lt_of_not_ge hx)) hnull

theorem noAtoms_brownianMaximumReferenceLaw (ν : ℝ) : NullSingletonClass (brownianMaximumReferenceLaw ν) := by
  unfold brownianMaximumReferenceLaw; infer_instance

theorem brownianPath_globalMaximumTime_attains_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, p (driftedBrownianMaximumTime ν p) - ν * (driftedBrownianMaximumTime ν p : ℝ) =
      driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν] with p hp
  have hh := firstPassageTime_mem (driftedBrownianPath (-ν) p) (driftedBrownianMaximum ν p)
    (let ⟨t, ht⟩ := hp.2; ⟨t, by change driftedBrownianMaximum ν p ≤ p t + (-ν) * (t : ℝ); linarith⟩)
  rw [firstPassageTime_globalMaximum ν p hp.1] at hh
  have hl : p (driftedBrownianMaximumTime ν p) - ν * (driftedBrownianMaximumTime ν p : ℝ) ≤ driftedBrownianMaximum ν p :=
    le_csSup hp.1 (mem_range_self _)
  change driftedBrownianMaximum ν p ≤ p (driftedBrownianMaximumTime ν p) + (-ν) * (driftedBrownianMaximumTime ν p : ℝ) at hh
  linarith

private theorem brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => firstPassageTime (driftedBrownianPath (-ν) p) (cs n))
        atTop (𝓝 (driftedBrownianMaximumTime ν p)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := noAtoms_brownianMaximumReferenceLaw ν
  let gap (s : ℝ≥0) (p : BrownianPath) : ℝ := (⨆ u : Iic s, p u - ν * (u : ℝ)) - (p s - ν * (s : ℝ))
  have hM := aemeasurable_driftedBrownianMaximum P hB ν hν
  let M := hM.mk (driftedBrownianMaximum ν)
  have hsingle (x : ℝ) : P {p | x = M p} = 0 := by
    have hh := congrArg (fun μ : Measure ℝ => μ {x})
      ((Measure.map_congr hM.ae_eq_mk.symm).trans (brownianPath_globalMaximum_map P hB ν hν))
    rw [Measure.map_apply hM.measurable_mk (measurableSet_singleton x)] at hh
    simpa only [Set.preimage, mem_singleton_iff, eq_comm, measure_singleton] using hh
  have hnotie (s : ℝ≥0) : ∀ᵐ p ∂P, gap s p ≠ driftedBrownianMaximum ν (brownianShiftPath s p) := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Iic s)
    let _ := hDc.to_subtype
    have hD : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t) (fun t => ContinuousMap.measurable_eval t) s] (gap s) := by
      have hmeas := (Measurable.iSup fun u : D => (measurable_brownianPath_eval_raw s u.1.1 u.1.2).sub (measurable_const (a := ν * (u.1.1 : ℝ)))).sub
        ((measurable_brownianPath_eval_raw s s le_rfl).sub (measurable_const (a := ν * (s : ℝ))))
      convert hmeas using 1; funext p; dsimp [gap]; congr 1
      have hb : BddAbove (range (fun u : Iic s => p u - ν * (u : ℝ))) := by
        have hh := brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) s
        change BddAbove (range fun u : Iic s => p u + (-ν) * (u : ℝ)) at hh
        simpa only [neg_mul, ← sub_eq_add_neg] using hh
      exact (hDd.ciSup ((p.continuous.sub (continuous_const.mul NNReal.continuous_coe)).comp continuous_subtype_val) hb).symm
    have hmS : Measurable (brownianShiftPath s) := continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
    have hE : MeasurableSet {z : ℝ × BrownianPath | z.1 = M z.2} := measurableSet_eq_fun measurable_fst (hM.measurable_mk.comp measurable_snd)
    have hz : P {p | gap s p = M (brownianShiftPath s p)} = 0 := by
      calc P {p | gap s p = M (brownianShiftPath s p)}
          = P.map (fun p => (gap s p, brownianShiftPath s p)) {z : ℝ × BrownianPath | z.1 = M z.2} :=
            (Measure.map_apply ((hD.mono ((brownianRawFiltration _ _).le s) le_rfl).prodMk hmS) hE).symm
        _ = (P.map (gap s)).prod P {z : ℝ × BrownianPath | z.1 = M z.2} := by
            rw [brownianPath_deterministic_restart_joint_map P hB s (gap s) hD]
        _ = 0 := by rw [Measure.prod_apply hE]; simp only [Set.preimage, mem_ofPred_eq, hsingle, lintegral_zero]
    have heq : ∀ᵐ p ∂P, driftedBrownianMaximum ν (brownianShiftPath s p) = M (brownianShiftPath s p) := by
      have hh : driftedBrownianMaximum ν =ᵐ[P.map (brownianShiftPath s)] M := by
        rw [brownianPath_bounded_restart_map P hB (fun _ => s) (isStoppingTime_const _ s) s fun _ => le_rfl]; exact hM.ae_eq_mk
      exact ae_eq_comp hmS.aemeasurable hh
    have hne : ∀ᵐ p ∂P, gap s p ≠ M (brownianShiftPath s p) := by simpa only [ae_iff, Classical.not_not] using hz
    filter_upwards [hne, heq] with p hp heq
    change ¬gap s p = M (brownianShiftPath s p) at hp; rwa [heq]
  have htie : ∀ (p : BrownianPath) (s u v : ℝ≥0), BddAbove (range (fun t : ℝ≥0 => p t - ν * (t : ℝ))) →
      u ≤ s → s ≤ v → p u - ν * (u : ℝ) = driftedBrownianMaximum ν p →
      p v - ν * (v : ℝ) = driftedBrownianMaximum ν p → gap s p = driftedBrownianMaximum ν (brownianShiftPath s p) := by
    intro p s u v hb hu hv hpu hpv
    have hmax (t : ℝ≥0) : p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p := le_csSup hb (mem_range_self t)
    have hbf (t : ℝ≥0) : brownianShiftPath s p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p - (p s - ν * (s : ℝ)) := by
      have hh := hmax (s + t); rw [NNReal.coe_add] at hh; change p (s + t) - p s - ν * (t : ℝ) ≤ _; linarith
    have hpast : (⨆ t : Iic s, p t - ν * (t : ℝ)) = driftedBrownianMaximum ν p := by
      have hbI : BddAbove (range fun u : Iic s => p u - ν * (u : ℝ)) := by
        have hh := brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) s
        change BddAbove (range fun u : Iic s => p u + (-ν) * (u : ℝ)) at hh
        simpa only [neg_mul, ← sub_eq_add_neg] using hh
      exact le_antisymm (ciSup_le fun t => hmax t) (hpu ▸ le_ciSup hbI (⟨u, hu⟩ : Iic s))
    have hfut : driftedBrownianMaximum ν (brownianShiftPath s p) = driftedBrownianMaximum ν p - (p s - ν * (s : ℝ)) :=
      le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hbf t)) (by
        have hh : brownianShiftPath s p (v - s) - ν * ((v - s : ℝ≥0) : ℝ) ≤ driftedBrownianMaximum ν (brownianShiftPath s p) :=
          le_csSup ⟨_, by rintro _ ⟨t, rfl⟩; exact hbf t⟩ (mem_range_self (v - s))
        change p (s + (v - s)) - p s - ν * ((v - s : ℝ≥0) : ℝ) ≤ _ at hh
        rw [add_tsub_cancel_of_le hv, NNReal.coe_sub hv] at hh; linarith)
    simp only [gap, hpast, hfut]
  filter_upwards [ae_all_iff.mpr fun q : ℚ => hnotie (Real.toNNReal (q : ℝ)),
    brownianPath_negativeDrift_maximum_attained_ae P hB ν hν,
    brownianPath_globalMaximumTime_attains_ae P hB ν hν] with p hp hb hσ cs hcs hlim
  have hunique : ∀ t : ℝ≥0, p t - ν * (t : ℝ) = driftedBrownianMaximum ν p → t = driftedBrownianMaximumTime ν p := fun t ht => by
    have hnot_lt : ∀ a b : ℝ≥0, p a - ν * (a : ℝ) = driftedBrownianMaximum ν p →
        p b - ν * (b : ℝ) = driftedBrownianMaximum ν p → ¬a < b := fun a b ha hb' hab => by
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (show (a : ℝ) < (b : ℝ) by exact_mod_cast hab)
      have hq0 : 0 ≤ (q : ℝ) := a.coe_nonneg.trans hqa.le
      exact hp q (htie p _ a b hb.1 (by exact_mod_cast (by rw [Real.coe_toNNReal _ hq0]; exact hqa.le : (a : ℝ) ≤ Real.toNNReal (q : ℝ)))
        (by exact_mod_cast (by rw [Real.coe_toNNReal _ hq0]; exact hqb.le : (Real.toNNReal (q : ℝ) : ℝ) ≤ b)) ha hb')
    exact le_antisymm (not_lt.mp (hnot_lt _ _ hσ ht)) (not_lt.mp (hnot_lt _ _ ht hσ))
  let X := driftedBrownianPath (-ν) p
  have hXmax (t : ℝ≥0) : X t ≤ driftedBrownianMaximum ν p := by
    have hh : p t - ν * (t : ℝ) ≤ driftedBrownianMaximum ν p := le_csSup hb.1 (mem_range_self t)
    change p t + (-ν) * (t : ℝ) ≤ _; linarith
  have hXσ : X (driftedBrownianMaximumTime ν p) = driftedBrownianMaximum ν p := by
    change p (driftedBrownianMaximumTime ν p) + (-ν) * (driftedBrownianMaximumTime ν p : ℝ) = _; linarith
  refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => Eventually.of_forall fun n =>
    (csInf_le (OrderBot.bddBelow _) (by change cs n ≤ X _; rw [hXσ]; exact hcs n)).trans_lt ht⟩
  obtain ⟨u, hu⟩ := brownianPath_runningMaximum_attained X t
  have hpast : (⨆ v : Iic t, X v) < driftedBrownianMaximum ν p := by
    rw [hu]; refine lt_of_le_of_ne (hXmax u) fun he => (not_le.mpr ht) ?_
    have hus := hunique u (by change p u + (-ν) * (u : ℝ) = _ at he; linarith)
    exact hus ▸ u.2
  filter_upwards [(tendsto_order.mp hlim).1 _ hpast] with n hn
  by_contra h
  exact not_le.mpr hn ((firstPassageTime_mem X (cs n) ⟨_, hXσ ▸ hcs n⟩).trans
    (le_ciSup (brownianPath_Iic_bddAbove X t) (⟨_, le_of_not_gt h⟩ : Iic t)))

theorem brownianPath_firstHitSegment_tendsto_preMaximum_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => positiveDriftFirstHitSegment (-ν) (cs n) p) atTop
        (𝓝 (brownianPreMaximumSegment ν p)) := by
  filter_upwards [brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae P hB ν hν] with p hp cs hcs hlim
  have hτ := hp cs hcs hlim
  have hh := hτ.prodMk_nhds (continuous_stopBrownianPath.continuousAt.tendsto.comp
    (hτ.prodMk_nhds (tendsto_const_nhds (x := driftedBrownianPath (-ν) p))))
  change Tendsto (fun n => positiveDriftFirstHitSegment (-ν) (cs n) p) atTop
    (𝓝 (driftedBrownianMaximumTime ν p, stopBrownianPath (driftedBrownianPath (-ν) p) (driftedBrownianMaximumTime ν p))) at hh
  convert hh using 1; apply congrArg nhds; refine Prod.ext rfl (ContinuousMap.ext fun t => ?_)
  change p (min t (driftedBrownianMaximumTime ν p)) - ν * ((min t (driftedBrownianMaximumTime ν p) : ℝ≥0) : ℝ) =
    p (min t (driftedBrownianMaximumTime ν p)) + (-ν) * ((min t (driftedBrownianMaximumTime ν p) : ℝ≥0) : ℝ)
  ring

theorem brownianPath_firstHitFuture_tendsto_postMaximum_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => driftedBrownianPath (-ν)
        (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) (cs n)) p))
        atTop (𝓝 (brownianPostMaximumPath ν p)) := by
  filter_upwards [brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae P hB ν hν,
    brownianPath_globalMaximumTime_attains_ae P hB ν hν] with p hp hσ cs hcs hlim
  have hs' : Tendsto (fun n => driftedBrownianPath (-ν)
      (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) (cs n)) p))
      atTop (𝓝 (driftedBrownianPath (-ν) (brownianShiftPath (driftedBrownianMaximumTime ν p) p))) := by
    simpa only [Function.comp_def, brownianShiftPath_drift] using
      continuous_brownianShiftPath.continuousAt.tendsto.comp
        ((hp cs hcs hlim).prodMk_nhds (tendsto_const_nhds (x := driftedBrownianPath (-ν) p)))
  convert hs' using 1; apply congrArg nhds; refine ContinuousMap.ext fun t => ?_
  change p (driftedBrownianMaximumTime ν p + t) - ν * ((driftedBrownianMaximumTime ν p + t : ℝ≥0) : ℝ) - driftedBrownianMaximum ν p =
    (p (driftedBrownianMaximumTime ν p + t) - p (driftedBrownianMaximumTime ν p)) + (-ν) * (t : ℝ)
  rw [NNReal.coe_add]; linarith only [hσ]

end DOZZ.Proofs
