/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Barrier.FirstHitFiniteDensity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-!
# The actual negative-drift maximum and its unique split

Summable endpoint and restarted-tail escape bounds imply escape to minus
infinity. Compact attainment then identifies the literal supremum. Its law is
the exact exponential reference measure, with no atoms.

At each deterministic rational cut, raw-past independence and the atomless
future maximum exclude a tie. Two distinct maximizing times would straddle
such a cut. This proves uniqueness on the original continuous Brownian paths.
The maximizing time and its literal pre/post path maps are almost surely
measurable. These are the geometric inputs for the thin-band proof; this
module does not assert the Williams disintegration itself.
-/

private theorem exponential_series_finite (c : ℝ) (hc : 0 < c) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-c*n))) ≠ ∞ := by
  have he (n : ℕ) : ENNReal.ofReal (Real.exp (-c*n)) = ENNReal.ofReal (Real.exp (-c))^n := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [he]
  rw [ENNReal.tsum_geometric]
  apply ENNReal.inv_ne_top.mpr
  exact ne_of_gt (tsub_pos_iff_lt.mpr (by
    simpa using Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))

/-- Negative-drift Brownian paths escape to minus infinity, uniformly on every sufficiently late tail. -/
theorem brownianPath_negativeDrift_tendsto_atBot (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, Tendsto (fun t : ℝ≥0 => p t-ν*(t : ℝ)) atTop atBot := by
  let A : ℕ → Set BrownianPath := fun n => {p | ν*(n : ℝ)/4 < p (n : ℝ≥0)}
  let C : ℕ → Set BrownianPath := fun n => {p | ∃ u : ℝ≥0,
    ν*(n : ℝ)/4 < p ((n : ℝ≥0)+u)-p (n : ℝ≥0)-ν*(u : ℝ)}
  have hC : (∑' n, P (C n)) ≠ ∞ := by
    have hc (n : ℕ) : P (C n) = ENNReal.ofReal (Real.exp (-(ν^2/2)*(n : ℝ))) := by
      convert negativeDriftBrownian_maximum_tail P
        _ (hB.shift (n : ℝ≥0)) ν (ν*(n : ℝ)/4) hν (by positivity) using 2
      congr 1
      ring
    simp_rw [hc]
    exact exponential_series_finite (ν^2/2) (by positivity)
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top
    (exponential_series_finite (ν^2/32) (by positivity))
    (ENNReal.tsum_le_tsum (fun n => by
        have hb := brownian_terminal_event_bound hB.toIsPreBrownianReal (n : ℝ≥0) (-ν/4)
          (-ν^2*(n : ℝ)/16) {p : BrownianPath | ν*(n : ℝ)/4 < p (n : ℝ≥0)} (fun p hp => by
            have hh := mul_le_mul_of_nonpos_left hp.le (show -ν/4 ≤ 0 by linarith)
            linarith)
        convert hb using 2
        congr 1
        rw [NNReal.coe_natCast]
        ring))),ae_eventually_notMem hC] with p hpA hpC
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hpA.and hpC)
  apply tendsto_atBot.mpr
  intro R
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (-2*R/ν))
  have hnN : N ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hR : -ν*(n : ℝ)/2 ≤ R := by
    have hh' := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) hν.le
    conv at hh' => lhs; equals -2*R => field_simp
    linarith only [hh']
  refine eventually_atTop.mpr ⟨(n : ℝ≥0),fun t ht => ?_⟩
  have hx := not_lt.mp (hN n hnN).1
  have hy :=
    not_lt.mp (fun h => (hN n hnN).2 ⟨t-(n : ℝ≥0),h⟩)
  rw [add_tsub_cancel_of_le ht,NNReal.coe_sub ht,NNReal.coe_natCast] at hy
  linarith

private theorem maximum_attained_of_escape (ν : ℝ) (p : BrownianPath)
    (hp : Tendsto (fun t => p t-ν*t) atTop atBot) :
    ∃ σ : ℝ≥0, ∀ t : ℝ≥0, p t-ν*t ≤ p σ-ν*(σ : ℝ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_atBot.mp hp) (p 0))
  let X := driftedBrownianPath (-ν) p
  obtain ⟨σ,hσ⟩ := brownianPath_runningMaximum_attained X T
  refine ⟨σ.1,fun t => ?_⟩
  by_cases ht : t ≤ T
  · have hh := le_ciSup (brownianPath_Iic_bddAbove X T) (⟨t,ht⟩ : Iic T)
    rw [hσ] at hh
    change p t+(-ν)*t ≤ p σ.1+(-ν)*(σ.1 : ℝ) at hh
    linarith
  · have hh0 := le_ciSup (brownianPath_Iic_bddAbove X T) (⟨(0 : ℝ≥0),(zero_le : (0 : ℝ≥0) ≤ T)⟩ : Iic T)
    rw [hσ] at hh0
    have hh := hT t (le_of_lt (lt_of_not_ge ht))
    rw [show X 0 = p 0 by
      change p 0+(-ν)*0 = p 0
      rw [mul_zero,add_zero]] at hh0
    change p 0 ≤ p σ.1+(-ν)*σ.1 at hh0
    linarith

/-- The global negative-drift maximum is attained and its entire range is bounded above almost surely. -/
theorem brownianPath_negativeDrift_maximum_attained_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, BddAbove (range (fun t : ℝ≥0 => p t-ν*t)) ∧
      ∃ σ : ℝ≥0, p σ-ν*σ = driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_tendsto_atBot P hB ν hν] with p hp
  obtain ⟨σ,hσ⟩ := maximum_attained_of_escape ν p hp
  have hb : BddAbove (range (fun t => p t-ν*t)) := ⟨p σ-ν*σ,by
    rintro y ⟨t,rfl⟩
    exact hσ t⟩
  refine ⟨hb,σ,?_⟩
  apply le_antisymm (le_csSup hb (mem_range_self σ))
  exact csSup_le (range_nonempty _) (by grind)

/-- The maximum `DOZZ.driftedBrownianMaximum` is measurable under any positive-drift Brownian
law. -/
theorem aemeasurable_driftedBrownianMaximum (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (driftedBrownianMaximum ν) P := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ := hDc.to_subtype
  have hm (u : D) : Measurable (fun p : BrownianPath => p u.1-ν*u.1) :=
    (ContinuousMap.measurable_eval u.1).sub measurable_const
  apply (Measurable.iSup hm).aemeasurable.congr
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν] with p hp
  exact hDd.ciSup (p.continuous.sub (continuous_const.mul NNReal.continuous_coe)) hp.1

/-- On a bounded path the first hit of the global maximum equals its maximizing time. -/
theorem firstPassageTime_globalMaximum (ν : ℝ) (p : BrownianPath)
    (hb : BddAbove (range (fun t => p t-ν*t))) :
    firstPassageTime (driftedBrownianPath (-ν) p) (driftedBrownianMaximum ν p) =
      driftedBrownianMaximumTime ν p := by
  unfold firstPassageTime driftedBrownianMaximumTime
  congr 1
  ext t
  change driftedBrownianMaximum ν p ≤ p t+(-ν)*t ↔
    p t-ν*t = driftedBrownianMaximum ν p
  have hh : p t-ν*t ≤ driftedBrownianMaximum ν p := le_csSup hb (mem_range_self t)
  grind

/-- The actual global maximizing time is measurable under the Brownian law. -/
theorem aemeasurable_driftedBrownianMaximumTime (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (driftedBrownianMaximumTime ν) P := by
  apply (measurable_firstPassageTime_joint.comp_aemeasurable ((aemeasurable_driftedBrownianMaximum P hB ν hν).prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable)).congr
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν] with p hp
  exact firstPassageTime_globalMaximum ν p hp.1

/-- The literal lifetime-marked path preceding the maximum is measurable. -/
theorem aemeasurable_brownianPreMaximumSegment (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (brownianPreMaximumSegment ν) P := by
  have hσ := aemeasurable_driftedBrownianMaximumTime P hB ν hν
  convert hσ.prodMk (continuous_stopBrownianPath.measurable.comp_aemeasurable
    (hσ.prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable)) using 1
  funext p
  dsimp only [brownianPreMaximumSegment,Function.comp_def]
  congr 1
  congr 1
  apply ContinuousMap.ext
  intro t
  change p t-ν*(t : ℝ) = p t+(-ν)*(t : ℝ)
  ring

/-- The literal path following and recentered at the global maximum is measurable. -/
theorem aemeasurable_brownianPostMaximumPath (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (brownianPostMaximumPath ν) P := by
  have hc : Continuous (fun z : (ℝ≥0 × BrownianPath) × ℝ =>
      (⟨fun t => z.1.2 (z.1.1+t)-z.2,by fun_prop⟩ : BrownianPath)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((ℝ≥0 × BrownianPath) × ℝ) × ℝ≥0 =>
      z.1.1.2 (z.1.1.1+z.2)-z.1.2)
    exact (continuous_eval.comp (continuous_fst.fst.snd.prodMk
      (continuous_fst.fst.fst.add continuous_snd))).sub continuous_fst.snd
  convert hc.measurable.comp_aemeasurable (((aemeasurable_driftedBrownianMaximumTime P hB ν hν).prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable).prodMk (aemeasurable_driftedBrownianMaximum P hB ν hν)) using 1
  funext p
  apply ContinuousMap.ext
  intro t
  change p (driftedBrownianMaximumTime ν p+t)-ν*((driftedBrownianMaximumTime ν p+t : ℝ≥0) : ℝ)-
      driftedBrownianMaximum ν p =
    p (driftedBrownianMaximumTime ν p+t)+(-ν)*((driftedBrownianMaximumTime ν p+t : ℝ≥0) : ℝ)-
      driftedBrownianMaximum ν p
  ring

/-- The global maximum has the exact exponential upper tail. -/
theorem brownianPath_globalMaximum_Ioi (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hν : 0 < ν) (hx : 0 ≤ x) :
    P.map (driftedBrownianMaximum ν) (Ioi x) = ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum P hB ν hν)
    measurableSet_Ioi]
  exact (measure_congr (by
    filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν] with p hp
    apply propext
    constructor
    · grind
    · rintro ⟨t,ht⟩
      exact ht.trans_le (le_csSup hp.1 (mem_range_self t)))).trans (brownianPath_negativeDrift_maximum_tail P hB ν x hν hx)

/-- A Brownian path's maximum is nonnegative almost surely. -/
theorem brownianPath_globalMaximum_nonneg_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, 0 ≤ driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν,
    hB.eval_zero_ae_eq_zero] with p hp hp0
  have hh := le_csSup hp.1 (mem_range_self 0)
  change p 0-ν*0 ≤ driftedBrownianMaximum ν p at hh
  linarith

/-- The literal maximum has the Williams reference law. -/
theorem brownianPath_globalMaximum_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    P.map (driftedBrownianMaximum ν) = brownianMaximumReferenceLaw ν := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (show 0 < 2*ν by positivity)
  rw [brownianMaximumReferenceLaw_eq_expMeasure]
  apply Measure.ext_of_Iic
  intro x
  rw [← ofReal_cdf (expMeasure (2*ν)) x, cdf_expMeasure_eq (by positivity : 0 < 2*ν)]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      brownianPath_globalMaximum_Ioi P hB ν x hν hx, ENNReal.ofReal_sub, ENNReal.ofReal_one]
    · ring
    · positivity
  · rw [ite_eq_right hx,ENNReal.ofReal_zero,Measure.map_apply_of_aemeasurable
      (aemeasurable_driftedBrownianMaximum P hB ν hν) measurableSet_Iic]
    apply measure_mono_null (t := {p | driftedBrownianMaximum ν p < 0})
    · grind
    · simpa [ae_iff,Classical.not_not] using (brownianPath_globalMaximum_nonneg_ae P hB ν hν).mono (fun p => not_lt.mpr)

/-- The maximum law has no atoms; ties against an independent past maximum have zero probability. -/
theorem noAtoms_brownianMaximumReferenceLaw (ν : ℝ) : NullSingletonClass (brownianMaximumReferenceLaw ν) := by
  unfold brownianMaximumReferenceLaw
  infer_instance

/-- The past maximum relative to the endpoint of a deterministic interval. -/
def brownianPastMaximumGap (ν : ℝ) (s : ℝ≥0) (p : BrownianPath) : ℝ :=
  (⨆ u : Iic s, p u-ν*(u : ℝ))-(p s-ν*(s : ℝ))

/-- A compact past maximum gap is measurable in the raw history. -/
theorem measurable_brownianPastMaximumGap_raw (ν : ℝ) (s : ℝ≥0) :
    Measurable[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval s] (brownianPastMaximumGap ν s) := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (Iic s)
  let _ := hDc.to_subtype
  have hm (u : D) : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
      ContinuousMap.measurable_eval s]
      (· u.1.1-ν*(u.1.1 : ℝ)) :=
    (measurable_brownianPath_eval_raw s _ u.1.2).sub measurable_const
  convert (Measurable.iSup hm).sub
    ((measurable_brownianPath_eval_raw s s le_rfl).sub (measurable_const (a := ν*s))) using 1
  funext p
  change (⨆ u : Iic s, p u-ν*u)-(p s-ν*s) =
    (⨆ u : D, p u.1.1-ν*u.1.1)-(p s-ν*s)
  congr 1
  have hb : BddAbove (range (fun u : Iic s => p u-ν*(u : ℝ))) := by
    have hh := brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) s
    change BddAbove (range (fun u : Iic s => p u+(-ν)*u)) at hh
    simpa only [neg_mul,← sub_eq_add_neg] using hh
  exact (hDd.ciSup ((p.continuous.sub (continuous_const.mul NNReal.continuous_coe)).comp
    continuous_subtype_val) hb).symm

/-- No deterministic cut has equal past and future maximum gaps. -/
theorem brownianPath_no_maximum_tie_at_cut (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) (s : ℝ≥0) :
    ∀ᵐ p ∂P, brownianPastMaximumGap ν s p ≠
      driftedBrownianMaximum ν (brownianShiftPath s p) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hM := aemeasurable_driftedBrownianMaximum P hB ν hν
  let M : BrownianPath → ℝ := hM.mk (driftedBrownianMaximum ν)
  have hmM : Measurable M := hM.measurable_mk
  let _ := noAtoms_brownianMaximumReferenceLaw ν
  have hsingle (x : ℝ) : P {p | x = M p} = 0 := by
    have hh := congrArg (· {x}) ((Measure.map_congr hM.ae_eq_mk.symm).trans (brownianPath_globalMaximum_map P hB ν hν))
    rw [Measure.map_apply hmM (measurableSet_singleton x)] at hh
    simpa only [Set.preimage,mem_singleton_iff,eq_comm,measure_singleton] using hh
  let D := brownianPastMaximumGap ν s
  have hD := measurable_brownianPastMaximumGap_raw ν s
  have hmD : Measurable D := hD.mono ((brownianRawFiltration _ _).le s) le_rfl
  have hmS : Measurable (brownianShiftPath s) :=
    continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
  let E : Set (ℝ × BrownianPath) := {z | z.1 = M z.2}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst (hmM.comp measurable_snd)
  have hz : P {p | D p = M (brownianShiftPath s p)} = 0 := by
    refine Eq.trans (Measure.map_apply (hmD.prodMk hmS) hE).symm ?_
    simp [brownianPath_deterministic_restart_joint_map P hB s D hD, Measure.prod_apply hE, E,
      Set.preimage, mem_ofPred_eq, hsingle]
  have heq : ∀ᵐ p ∂P, driftedBrownianMaximum ν (brownianShiftPath s p) = M (brownianShiftPath s p) := by
    have hh : driftedBrownianMaximum ν =ᵐ[P.map (brownianShiftPath s)] M := by
      rw [brownianPath_bounded_restart_map P hB _
        (isStoppingTime_const _ s) s (fun _ => le_rfl)]
      exact hM.ae_eq_mk
    exact ae_eq_comp hmS.aemeasurable hh
  have hne : ∀ᵐ p ∂P, D p ≠ M (brownianShiftPath s p) := by
    simpa [ae_iff,Classical.not_not] using hz
  filter_upwards [hne,heq] with p hp heq
  change ¬_ at hp
  rwa [heq]

/-- Two attained global maxima on opposite sides of a cut force equal maximum gaps. -/
theorem brownianPath_maximum_tie_of_two_hits (ν : ℝ) (p : BrownianPath) (s u v : ℝ≥0)
    (hb : BddAbove (range (fun t => p t-ν*t)))
    (hu : u ≤ s) (hv : s ≤ v)
    (hpu : p u-ν*u = driftedBrownianMaximum ν p)
    (hpv : p v-ν*v = driftedBrownianMaximum ν p) :
    brownianPastMaximumGap ν s p = driftedBrownianMaximum ν (brownianShiftPath s p) := by
  let M := driftedBrownianMaximum ν p
  have hmax (t : ℝ≥0) : p t-ν*t ≤ M := le_csSup hb (mem_range_self t)
  have hb' : BddAbove (range (fun t => brownianShiftPath s p t-ν*t)) := by
    refine ⟨M-(p s-ν*(s : ℝ)),?_⟩
    rintro y ⟨t,rfl⟩
    have hh := hmax (s+t)
    rw [NNReal.coe_add] at hh
    change p (s+t)-p s-ν*t ≤ _
    linarith only [hh]
  rw [brownianPastMaximumGap]
  conv_lhs => lhs; equals M =>
    apply le_antisymm (ciSup_le (fun t : Iic s => hmax t))
    change _ = M at hpu
    rw [← hpu]
    have hbI : BddAbove (range (fun u : Iic s => p u-ν*(u : ℝ))) := by
      have hh := brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) s
      change BddAbove (range (fun u : Iic s => p u+(-ν)*(u : ℝ))) at hh
      simpa only [neg_mul,← sub_eq_add_neg] using hh
    exact le_ciSup hbI (⟨u,hu⟩ : Iic s)
  conv_rhs => equals M-(p s-ν*(s : ℝ)) =>
    apply le_antisymm (csSup_le (range_nonempty _) (by
      rintro y ⟨t,rfl⟩
      have hh := hmax (s+t)
      rw [NNReal.coe_add] at hh
      change p (s+t)-p s-ν*(t : ℝ) ≤ _
      linarith))
    have hh := le_csSup hb' (mem_range_self (v-s))
    change p (s+(v-s))-p s-ν*(v-s : ℝ≥0) ≤
      driftedBrownianMaximum ν (brownianShiftPath s p) at hh
    rw [add_tsub_cancel_of_le hv,NNReal.coe_sub hv] at hh
    change _ = M at hpv
    change _ ≤ driftedBrownianMaximum ν _
    nlinarith only [hh,hpv]

/-- The maximizing time attains the global maximum almost surely. -/
theorem brownianPath_globalMaximumTime_attains_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, p (driftedBrownianMaximumTime ν p)-ν*(driftedBrownianMaximumTime ν p : ℝ) =
      driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν] with p hp
  have hh := firstPassageTime_mem (driftedBrownianPath (-ν) p) (driftedBrownianMaximum ν p)
    (by
      obtain ⟨t,ht⟩ := hp.2
      refine ⟨t,?_⟩
      change driftedBrownianMaximum ν p ≤ p t+(-ν)*(t : ℝ)
      linarith)
  rw [firstPassageTime_globalMaximum ν p hp.1] at hh
  have hl := le_csSup hp.1 (mem_range_self (driftedBrownianMaximumTime ν p))
  change _ ≤
    driftedBrownianMaximum ν p at hl
  apply le_antisymm hl
  change driftedBrownianMaximum ν p ≤ p (driftedBrownianMaximumTime ν p)+
    (-ν)*driftedBrownianMaximumTime ν p at hh
  linarith

/-- Negative-drift Brownian paths have a unique global maximizing time almost surely. -/
theorem brownianPath_globalMaximum_unique_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ t : ℝ≥0, p t-ν*t = driftedBrownianMaximum ν p →
      t = driftedBrownianMaximumTime ν p := by
  have hcuts : ∀ᵐ p ∂P, ∀ q : ℚ, brownianPastMaximumGap ν (Real.toNNReal q) p ≠
      driftedBrownianMaximum ν (brownianShiftPath (Real.toNNReal q) p) :=
    ae_all_iff.mpr (fun q => brownianPath_no_maximum_tie_at_cut P hB ν hν _)
  filter_upwards [hcuts,brownianPath_negativeDrift_maximum_attained_ae P hB ν hν,
    brownianPath_globalMaximumTime_attains_ae P hB ν hν] with p hp hb hσ
  intro t ht
  apply le_antisymm
  · by_contra h
    obtain ⟨q,hqσ,hqt⟩ := exists_rat_btwn (show
      (driftedBrownianMaximumTime ν p : ℝ) < t from by exact_mod_cast lt_of_not_ge h)
    have hq0 := (driftedBrownianMaximumTime ν p).coe_nonneg.trans hqσ.le
    apply hp q
    apply brownianPath_maximum_tie_of_two_hits ν p _ _ _ hb.1
    · exact_mod_cast (by rw [Real.coe_toNNReal _ hq0]; exact hqσ.le :
        driftedBrownianMaximumTime ν p ≤ (Real.toNNReal (q : ℝ) : ℝ))
    · exact_mod_cast (by simpa using hqt.le :
        Real.toNNReal (q : ℝ) ≤ (t : ℝ))
    · exact hσ
    · exact ht
  · by_contra h
    obtain ⟨q,hqt,hqσ⟩ := exists_rat_btwn (show
      (t : ℝ) < driftedBrownianMaximumTime ν p from by exact_mod_cast lt_of_not_ge h)
    apply hp q
    apply brownianPath_maximum_tie_of_two_hits ν p _ _ _ hb.1
    · exact_mod_cast (by rw [Real.coe_toNNReal _ (t.coe_nonneg.trans hqt.le)]; exact hqt.le :
        t ≤ (Real.toNNReal (q : ℝ) : ℝ))
    · exact_mod_cast (by simpa using hqσ.le :
        Real.toNNReal (q : ℝ) ≤ (driftedBrownianMaximumTime ν p : ℝ))
    · exact ht
    · exact hσ

/-- Approaching the value of a unique attained maximum forces first-hit times to its location. -/
theorem firstPassageTime_tendsto_unique_maximum (p : BrownianPath) (M : ℝ) (σ : ℝ≥0)
    (hmax : ∀ t : ℝ≥0, p t ≤ M) (hσ : p σ = M)
    (hunique : ∀ t : ℝ≥0, p t = M → t = σ)
    (cs : ℕ → ℝ) (hcs : ∀ n, cs n ≤ M) (hlim : Tendsto cs atTop (𝓝 M)) :
    Tendsto (fun n => firstPassageTime p (cs n)) atTop (𝓝 σ) := by
  have hupper (n : ℕ) :=
    csInf_le (s := {u : ℝ≥0 | cs n ≤ p u}) (OrderBot.bddBelow _) (by change _ ≤ p σ; exact hσ ▸ hcs n)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p t
    have hpast : (⨆ v : Iic t, p v) < M := by
      rw [hu]
      apply lt_of_le_of_ne (hmax u)
      intro he
      exact (not_le.mpr ht) ((hunique u he) ▸ u.2)
    filter_upwards [(tendsto_order.mp hlim).1 _ hpast] with n hn
    by_contra h
    have hhit := firstPassageTime_mem p _ ⟨σ,hσ ▸ hcs n⟩
    have hpast := le_ciSup (brownianPath_Iic_bddAbove p t) (⟨_,le_of_not_gt h⟩ : Iic t)
    grind
  · intro t ht
    exact Filter.Eventually.of_forall (fun n => (hupper n).trans_lt ht)

/-- The first hits of levels approaching the actual maximum converge to its unique maximizing time. -/
theorem brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => firstPassageTime (driftedBrownianPath (-ν) p) (cs n))
        atTop (𝓝 (driftedBrownianMaximumTime ν p)) := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν,
    brownianPath_globalMaximumTime_attains_ae P hB ν hν,
    brownianPath_globalMaximum_unique_ae P hB ν hν] with p hp hσ hu
  intro cs hcs hlim
  apply firstPassageTime_tendsto_unique_maximum _
    _ _ ?_ ?_ ?_ cs hcs hlim
  · intro t
    have hh := le_csSup hp.1 (mem_range_self t)
    change _ ≤ driftedBrownianMaximum ν p at hh
    change p t+_ ≤ _
    linarith
  · change p (driftedBrownianMaximumTime ν p)+(-ν)*driftedBrownianMaximumTime ν p = _
    grind
  · intro t ht
    apply hu t
    change p t+(-ν)*t = driftedBrownianMaximum ν p at ht
    grind

/-- The actual lower-level lifetime-marked prefixes converge in the stopped-path topology. -/
theorem brownianPath_firstHitSegment_tendsto_preMaximum_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => positiveDriftFirstHitSegment (-ν) (cs n) p) atTop
        (𝓝 (brownianPreMaximumSegment ν p)) := by
  filter_upwards [brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae P hB ν hν] with p hp
  intro cs hcs hlim
  have hτ := hp cs hcs hlim
  have hh := hτ.prodMk_nhds (continuous_stopBrownianPath.continuousAt.tendsto.comp
    (hτ.prodMk_nhds (tendsto_const_nhds (x := driftedBrownianPath (-ν) p))))
  change Tendsto (fun n => positiveDriftFirstHitSegment (-ν) (cs n) p) atTop
    (𝓝 (driftedBrownianMaximumTime ν p,stopBrownianPath (driftedBrownianPath (-ν) p)
      (driftedBrownianMaximumTime ν p))) at hh
  convert hh using 1
  apply congrArg nhds
  apply Prod.ext
  · rfl
  apply ContinuousMap.ext
  intro t
  change p (min t (driftedBrownianMaximumTime ν p))-ν*min t (driftedBrownianMaximumTime ν p) =
    p (min t (driftedBrownianMaximumTime ν p))+(-ν)*min t (driftedBrownianMaximumTime ν p)
  ring

/-- The actual shifted first-hit futures converge to the post-maximum path. -/
theorem brownianPath_firstHitFuture_tendsto_postMaximum_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => driftedBrownianPath (-ν)
        (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) (cs n)) p))
        atTop (𝓝 (brownianPostMaximumPath ν p)) := by
  filter_upwards [brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae P hB ν hν,
    brownianPath_globalMaximumTime_attains_ae P hB ν hν] with p hp hσ
  intro cs hcs hlim
  have hτ := hp cs hcs hlim
  have hs' := continuous_brownianShiftPath.continuousAt.tendsto.comp
    (hτ.prodMk_nhds (tendsto_const_nhds (x := driftedBrownianPath (-ν) p)))
  simp [Function.comp_def,brownianShiftPath_drift] at hs'
  convert hs' using 1
  apply congrArg nhds
  apply ContinuousMap.ext
  intro t
  change p (driftedBrownianMaximumTime ν p+t)-
      ν*((driftedBrownianMaximumTime ν p+t : ℝ≥0) : ℝ)-driftedBrownianMaximum ν p =
    (p (driftedBrownianMaximumTime ν p+t)-p (driftedBrownianMaximumTime ν p))+(-ν)*(t : ℝ)
  rw [NNReal.coe_add]
  linarith

/-!
# The exact Williams thin-band identity on actual Brownian paths

The entire lifetime-marked stopped prefix is measurable in its stopping
history. Bounded raw restart removes the remaining Gaussian likelihood for
all nonnegative prefix tests. Finite-horizon Gaussian tilting then changes
positive to negative drift with constant first-hit likelihood exp(-2νm).
Increasing lifetime cutoffs removes the cap without an integrability premise.

The actual maximum band is precisely a hit of its lower edge followed by
avoidance of its upper edge. Restart factors the full marked prefix and the
full future path. The avoidance mass is the literal harmonic factor, and
normalization defines the actual Brownian law conditioned below the band
width. The final theorem is the source thin-band equation with both scalar
factors retained. Identifying the zero-width entrance limit and integrating
the bands into the Williams disintegration are separate remaining steps.
-/

/-- The entire stopped path is measurable in its stopping-time sigma algebra. -/
theorem measurable_stopBrownianPath_stopped (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p)) :
    Measurable[hτ.measurableSpace] (fun p => stopBrownianPath p (τ p)) := by
  have ha : StronglyAdapted (brownianRawFiltration _
      ContinuousMap.measurable_eval) (fun t p => stopBrownianPath p t) :=
    fun t => (measurable_stopBrownianPath_raw t).stronglyMeasurable
  have hc (p : BrownianPath) : Continuous (stopBrownianPath p) :=
    continuous_stopBrownianPath.comp (continuous_id.prodMk continuous_const)
  have hm := measurable_stoppedValue (ha.isStronglyProgressive_of_continuous hc) hτ
  assumption

/-- A raw stopped lifetime and its entire stopped path are jointly measurable. -/
theorem measurable_brownianStoppedMark_stopped (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p)) :
    Measurable[hτ.measurableSpace] (fun p => (τ p,stopBrownianPath p (τ p))) :=
  (measurable_finite_stoppingTime_stopped _ τ hτ).prodMk (measurable_stopBrownianPath_stopped τ hτ)

/-- The whole lifetime-marked stopped prefix can select the remaining Gaussian likelihood. -/
theorem brownianPath_bounded_restart_remainingLikelihood_marked (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) (a : ℝ)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (τ p,stopBrownianPath p (τ p))*brownianGaussianLikelihood a (T-τ p)
      (brownianShiftPath (τ p) p (T-τ p)) ∂P) =
      ∫⁻ p, F (τ p,stopBrownianPath p (τ p)) ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X : BrownianPath → StoppedBrownianPath := fun p => (τ p,stopBrownianPath p (τ p))
  have hX := measurable_brownianStoppedMark_stopped τ hτ
  have hmX := hX.mono hτ.measurableSpace_le le_rfl
  let G : StoppedBrownianPath × BrownianPath → ℝ≥0∞ :=
    fun z => F z.1*brownianGaussianLikelihood a (T-z.1.1) (z.2 (T-z.1.1))
  have hG :=
    (hF.comp (f := Prod.fst) measurable_fst).mul
      ((measurable_brownian_remainingLikelihood a T).comp
       
        (measurable_fst.fst.prodMk measurable_snd))
  calc
    _ = ∫⁻ z, G z ∂P.map (fun p => (X p,brownianShiftPath (τ p) p)) :=
      (lintegral_map hG (hmX.prodMk (continuous_brownianShiftPath.measurable.comp ((measurable_finite_brownian_stoppingTime _ τ hτ).prodMk measurable_id)))).symm
    _ = ∫⁻ z, G z ∂(P.map X).prod P := by rw [brownianPath_bounded_restart_joint_map P hB τ hτ T hτT X hX]
    _ = ∫⁻ u, ∫⁻ p, G (u,p) ∂P ∂P.map X := lintegral_prod G hG.aemeasurable
    _ = ∫⁻ u, F u ∂P.map X := by
      apply lintegral_congr
      intro u
      change (∫⁻ p, F u*brownianGaussianLikelihood a (T-u.1) (p (T-u.1)) ∂P) = _
      rw [lintegral_const_mul _
        (show Measurable (fun p : BrownianPath => brownianGaussianLikelihood a (T-u.1) (p _)) from
          (measurable_brownianGaussianLikelihood a _).comp (ContinuousMap.measurable_eval _)),
        brownian_lintegral_gaussianLikelihood_one P hB.toIsPreBrownianReal a _,mul_one]
  exact lintegral_map hF hmX

/-- Drifted capped first passage is a stopping time of the original raw Brownian history. -/
theorem cappedBrownianFirstPassage_drift_isStoppingTime (a c : ℝ) (T : ℝ≥0) :
    IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval)
      (fun p => cappedBrownianFirstPassage c T (driftedBrownianPath a p)) := by
  intro s
  have hm : Measurable[brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval s]
      (fun p => driftedBrownianPath a (stopBrownianPath p s)) :=
    continuous_driftedBrownianPath.measurable.comp
      (measurable_const.prodMk (measurable_stopBrownianPath_raw s))
  conv => rhs; equals if T ≤ s then univ else {p | ∃ u ≤ s, c ≤ driftedBrownianPath a p u} =>
    ext p
    simp only [WithTop.coe_le_coe,cappedBrownianFirstPassage_le_iff]
    by_cases hTs : T ≤ s
    · simp [hTs]
    · simp only [hTs,mem_ofPred_eq,false_or]
      grind
  split_ifs
  · exact MeasurableSet.univ
  · have hglobal :=
      ((brownianRawFiltration _ _).le s) _ (measurableSet_brownianPath_crossing s c)
    convert hglobal.preimage hm using 1
    ext p
    constructor
    · rintro ⟨u,hu,hcu⟩
      refine ⟨u,hu,?_⟩
      change c ≤ p (min u s)+a*u
      rw [min_eq_left hu]
      exact hcu
    · rintro ⟨u,hu,hcu⟩
      refine ⟨u,hu,?_⟩
      change c ≤ p (min u s)+a*u at hcu
      rwa [min_eq_left hu] at hcu

/-- Adding drift to a stopped mark clips that drift at the literal marked lifetime. -/
def brownianDriftStoppedMark (a : ℝ) (u : StoppedBrownianPath) : StoppedBrownianPath :=
  (u.1,stopBrownianPath (driftedBrownianPath a u.2) u.1)

/-- Drift addition on lifetime-marked stopped paths is continuous. -/
theorem continuous_brownianDriftStoppedMark (a : ℝ) : Continuous (brownianDriftStoppedMark a) :=
  continuous_fst.prodMk (continuous_stopBrownianPath.comp (continuous_fst.prodMk
    (continuous_driftedBrownianPath.comp (continuous_const.prodMk continuous_snd))))

/-- Stopping before the marked time commutes with adding a clipped drift. -/
theorem brownianDriftStoppedMark_stop (a : ℝ) (τ : ℝ≥0) (p : BrownianPath) :
    brownianDriftStoppedMark a (τ,stopBrownianPath p τ) = (τ,stopBrownianPath (driftedBrownianPath a p) τ) := by
  unfold brownianDriftStoppedMark
  apply Prod.ext
  · rfl
  dsimp only [Prod.fst,Prod.snd]
  apply ContinuousMap.ext
  intro t
  change p (min (min t τ) τ)+a*min t τ = p (min t τ)+a*min t τ
  simp

/-- The lifetime-marked drifted prefix is measurable in its genuine stopping history. -/
theorem measurable_brownianDriftStoppedMark_stopped (a : ℝ) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p)) :
    Measurable[hτ.measurableSpace] (fun p => (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p))) := by
  convert (continuous_brownianDriftStoppedMark a).measurable.comp
    (measurable_brownianStoppedMark_stopped τ hτ) using 1
  funext p
  exact (brownianDriftStoppedMark_stop a _ p).symm

/-- Capping the Brownian input at the terminal time preserves drifted capped first passage. -/
theorem cappedBrownianFirstPassage_drift_stop (a c : ℝ) (T : ℝ≥0) (p : BrownianPath) :
    cappedBrownianFirstPassage c T (driftedBrownianPath a (stopBrownianPath p T)) =
      cappedBrownianFirstPassage c T (driftedBrownianPath a p) := by
  unfold cappedBrownianFirstPassage
  congr 1
  congr 1
  ext u
  change (u ≤ T ∧ c ≤ p (min u T)+a*u) ↔ (u ≤ T ∧ c ≤ p u+a*u)
  grind

/-- Stopping a drifted prefix no later than the cap ignores all later changes to the Brownian input. -/
theorem stopBrownianPath_drift_stop (a : ℝ) (τ T : ℝ≥0) (p : BrownianPath) (hτ : τ ≤ T) :
    stopBrownianPath (driftedBrownianPath a (stopBrownianPath p T)) τ =
      stopBrownianPath (driftedBrownianPath a p) τ := by
  apply ContinuousMap.ext
  intro t
  change p (min (min t τ) T)+a*min t τ = p (min t τ)+a*min t τ
  grind

/-- Successive literal drift translations add their parameters. -/
theorem driftedBrownianPath_add (a b : ℝ) (p : BrownianPath) :
    driftedBrownianPath a (driftedBrownianPath b p) = driftedBrownianPath (a+b) p := by
  apply ContinuousMap.ext
  intro t
  change (p t+b*t)+a*t = p t+(a+b)*t
  ring

/-- Finite first-hit prefixes change from positive to negative drift by the exact constant likelihood. -/
theorem brownianPath_oppositeDrift_firstHit_marked_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν m : ℝ) (hm : 0 < m) (T : ℝ≥0)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T},
      F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p),
        stopBrownianPath (driftedBrownianPath (-ν) p)
          (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p))) ∂P) =
      ENNReal.ofReal (Real.exp (-2*ν*m))*
        ∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath ν p) < T},
          F (cappedBrownianFirstPassage m T (driftedBrownianPath ν p),
            stopBrownianPath (driftedBrownianPath ν p)
              (cappedBrownianFirstPassage m T (driftedBrownianPath ν p))) ∂P := by
  classical
  let τ : BrownianPath → ℝ≥0 := fun p => cappedBrownianFirstPassage m T (driftedBrownianPath ν p)
  have hτ := cappedBrownianFirstPassage_drift_isStoppingTime ν m T
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  let H : Set BrownianPath := {p | τ p < T}
  have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
  let A : BrownianPath → StoppedBrownianPath :=
    fun p => (τ p,stopBrownianPath (driftedBrownianPath ν p) (τ p))
  let J := H.indicator (fun p => F (A p))
  have hJ : Measurable J := (hF.comp ((measurable_brownianDriftStoppedMark_stopped ν τ hτ).mono
    hτ.measurableSpace_le le_rfl)).indicator hH
  have hJstop (p : BrownianPath) : J (stopBrownianPath p T) = J p := by
    have htime : τ (stopBrownianPath p T) = τ p := cappedBrownianFirstPassage_drift_stop ν m T p
    simp only [J,H,A,Set.indicator_apply,mem_ofPred_eq,htime,stopBrownianPath_drift_stop ν (τ p) T p (cappedBrownianFirstPassage_le m T _)]
  have htilt := brownianFiniteTilt_stoppedPath_lintegral_all P hB.toIsPreBrownianReal (-2*ν) T J hJ
  have hds : ∀ p : BrownianPath, driftedBrownianPath ν (driftedBrownianPath (-2*ν) p) =
      driftedBrownianPath (-ν) p := by
    intro p
    rw [driftedBrownianPath_add]
    congr 1
    ring
  have hl : (fun p => J (stopBrownianPath (driftedBrownianPath (-2*ν) p) T)) =
      {p : BrownianPath | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T}.indicator
        (fun p => F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p),
          stopBrownianPath (driftedBrownianPath (-ν) p)
            (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)))) := by
    funext p
    simp only [hJstop, J, H, A, τ, hds, Set.indicator_apply, mem_ofPred_eq]
  let L := ENNReal.ofReal (Real.exp (-2*ν*m))
  let F' :=
    (Prod.fst ⁻¹' Iio T).indicator (fun u => L*F (brownianDriftStoppedMark ν u))
  have hrem := brownianPath_bounded_restart_remainingLikelihood_marked P hB τ hτ T
    (fun p => cappedBrownianFirstPassage_le m T _) (-2*ν) F' ((measurable_const.mul
      (hF.comp (continuous_brownianDriftStoppedMark ν).measurable)).indicator
        (measurableSet_Iio.preimage measurable_fst))
  have hr : (fun p => brownianGaussianLikelihood (-2*ν) T (p T)*J (stopBrownianPath p T)) =ᵐ[P]
      (fun p => F' (τ p,stopBrownianPath p (τ p))*brownianGaussianLikelihood (-2*ν) (T-τ p)
        (brownianShiftPath (τ p) p (T-τ p))) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp0
    rw [hJstop]
    by_cases hp : τ p < T
    · have brownianPath_oppositeDrift_likelihood_factor :
          brownianGaussianLikelihood (-2*ν) T (p T) = ENNReal.ofReal (Real.exp (-2*ν*m))*
            brownianGaussianLikelihood (-2*ν) (T-cappedBrownianFirstPassage m T (driftedBrownianPath ν p))
              (brownianShiftPath (cappedBrownianFirstPassage m T (driftedBrownianPath ν p)) p
                (T-cappedBrownianFirstPassage m T (driftedBrownianPath ν p))) := by
        let τ := cappedBrownianFirstPassage m T (driftedBrownianPath ν p)
        have hτT := cappedBrownianFirstPassage_le m T (driftedBrownianPath ν p)
        have hv := cappedBrownianFirstPassage_value m T _ (by
          change p 0+ν*0 < m
          simpa only [mul_zero,add_zero] using (hp0 ▸ hm)) hp
        change p τ+ν*τ = m at hv
        trans brownianGaussianLikelihood (-2*ν) τ (p τ)*
          brownianGaussianLikelihood (-2*ν) (T-τ) (brownianShiftPath τ p (T-τ))
        · rw [← brownianGaussianLikelihood_add, add_tsub_cancel_of_le hτT, show p τ+brownianShiftPath τ p (T-τ) = p T by
            change p τ+(p (τ+(T-τ))-p τ) = p T
            rw [add_tsub_cancel_of_le hτT]
            ring]
        congr 1
        unfold brownianGaussianLikelihood
        grind
      simp only [J,H,F',A,Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio,
        ite_eq_left hp,brownianDriftStoppedMark_stop]
      rw [brownianPath_oppositeDrift_likelihood_factor]
      ring
    · simp only [J,H,F',Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio,
        ite_eq_right hp,mul_zero,zero_mul]
  rw [hl] at htilt
  have hneg : MeasurableSet {p : BrownianPath | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T} :=
    measurableSet_lt (measurable_finite_brownian_stoppingTime _ _
      (cappedBrownianFirstPassage_drift_isStoppingTime _ m T)) measurable_const
  rw [lintegral_indicator hneg] at htilt
  refine Eq.trans htilt ?_
  rw [lintegral_congr_ae hr]
  refine Eq.trans hrem ?_
  conv_lhs => arg 2; equals (L*J ·) =>
    funext p
    simp only [F',J,H,A,Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio,
      brownianDriftStoppedMark_stop]
    split_ifs <;> simp only [mul_zero]
  rw [lintegral_const_mul L hJ]
  simp only [J,lintegral_indicator hH]
  rfl

/-- Restart factors every marked stopped prefix and every full drifted future test. -/
theorem brownianPath_bounded_restart_marked_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) (a : ℝ)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p, F (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p))*
      G (driftedBrownianPath a (brownianShiftPath (τ p) p)) ∂P) =
      (∫⁻ p, F (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p)) ∂P)*
        ∫⁻ q, G (driftedBrownianPath a q) ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X : BrownianPath → StoppedBrownianPath :=
    fun p => (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p))
  have hX := measurable_brownianDriftStoppedMark_stopped a τ hτ
  have hmX : Measurable X := hX.mono hτ.measurableSpace_le le_rfl
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  have hmV :=
    continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
  have hmD : Measurable (driftedBrownianPath a) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  let J : StoppedBrownianPath × BrownianPath → ℝ≥0∞ := fun z => F z.1*G (driftedBrownianPath a z.2)
  calc
    _ = ∫⁻ z, J z ∂P.map (fun p => (X p,brownianShiftPath (τ p) p)) :=
      (lintegral_map ((hF.comp measurable_fst).mul (hG.comp (hmD.comp measurable_snd))) (hmX.prodMk hmV)).symm
    _ = ∫⁻ z, J z ∂(P.map X).prod P := by
      rw [brownianPath_bounded_restart_joint_map P hB τ hτ T hτT X hX]
    _ = (∫⁻ u, F u ∂P.map X)*∫⁻ q, G (driftedBrownianPath a q) ∂P := lintegral_prod_mul (hF.aemeasurable) (hG.comp hmD).aemeasurable
  rw [lintegral_map hF hmX]

/-- Finite first-hit band tests factor at the genuine negative-drift stopping time. -/
theorem brownianPath_oppositeDrift_firstHit_marked_future_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν m : ℝ) (hm : 0 < m) (T : ℝ≥0)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T},
      F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p),
        stopBrownianPath (driftedBrownianPath (-ν) p)
          (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)))*
      G (driftedBrownianPath (-ν) (brownianShiftPath
        (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2*ν*m))*
        (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath ν p) < T},
          F (cappedBrownianFirstPassage m T (driftedBrownianPath ν p),
            stopBrownianPath (driftedBrownianPath ν p)
              (cappedBrownianFirstPassage m T (driftedBrownianPath ν p))) ∂P)*
        ∫⁻ q, G (driftedBrownianPath (-ν) q) ∂P := by
  classical
  let τ : BrownianPath → ℝ≥0 := fun p => cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)
  have hτ := cappedBrownianFirstPassage_drift_isStoppingTime (-ν) m T
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  let H := {p | τ p < T}
  have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
  let F' := (Prod.fst ⁻¹' Iio T).indicator F
  have he := brownianPath_bounded_restart_marked_lintegral P hB τ hτ T
    (fun p => cappedBrownianFirstPassage_le m T _) (-ν) F' (hF.indicator (measurableSet_Iio.preimage measurable_fst)) G hG
  conv at he => lhs; rhs; equals H.indicator (fun p => F (τ p,stopBrownianPath (driftedBrownianPath (-ν) p) (τ p))*
    G (driftedBrownianPath (-ν) (brownianShiftPath (τ p) p))) =>
    funext p
    simp only [F',H,Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio]
    split_ifs <;> simp only [zero_mul]
  conv at he => rhs; lhs; rhs; equals H.indicator (fun p => F (τ p,stopBrownianPath (driftedBrownianPath (-ν) p) (τ p))) =>
    funext p
    simp only [F',H,Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio]
  rw [lintegral_indicator hH, lintegral_indicator hH] at he
  exact he.trans (by rw [brownianPath_oppositeDrift_firstHit_marked_lintegral P hB ν m hm T F hF])

/-- The preterminal capped-hit event excludes the no-hit value zero. -/
theorem cappedBrownianFirstPassage_lt_iff_hit (p : BrownianPath) (m : ℝ) (T : ℝ≥0) :
    cappedBrownianFirstPassage m T p < T ↔
      (∃ u : ℝ≥0, m ≤ p u) ∧ firstPassageTime p m < T := by
  constructor
  · intro hc
    have hh : m ≤ p (cappedBrownianFirstPassage m T p) := by
      rcases cappedBrownianFirstPassage_mem m T p with hh | he
      · exact hh.2
      · exact (hc.ne he).elim
    have he := firstPassageTime_eq_capped_of_hit p m T
      ⟨_,(cappedBrownianFirstPassage_le m T p),hh⟩
    grind
  · rintro ⟨hh,ht⟩
    exact (firstPassageTime_eq_capped_of_hit p m T
      ⟨firstPassageTime p m,ht.le,firstPassageTime_mem p m hh⟩) ▸ ht

/-- Every preterminal capped hit test is the actual first-hit test on its actual hitting event. -/
theorem brownianPath_capped_hit_setLIntegral_eq (P : Measure BrownianPath)
    (a m : ℝ) (T : ℝ≥0) (F : ℝ≥0 × BrownianPath → ℝ≥0∞) :
    (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath a p) < T},
      F (cappedBrownianFirstPassage m T (driftedBrownianPath a p),p) ∂P) =
      ∫⁻ p in {p | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧
        firstPassageTime (driftedBrownianPath a p) m < T},
        F (firstPassageTime (driftedBrownianPath a p) m,p) ∂P := by
  conv_lhs => lhs; rhs; equals {p | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧
    firstPassageTime (driftedBrownianPath a p) m < T} =>
    ext p
    exact cappedBrownianFirstPassage_lt_iff_hit _ m T
  have hmD : Measurable (driftedBrownianPath a) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {p : BrownianPath | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧
      firstPassageTime (driftedBrownianPath a p) m < T} :=
    (measurableSet_brownianPath_joint_hit.preimage (measurable_const.prodMk hmD)).inter
      (measurableSet_lt (measurable_coe_nnreal_real.comp ((measurable_firstPassageTime m).comp hmD)) measurable_const)
  apply setLIntegral_congr_fun hset
  intro p hp
  have hh := firstPassageTime_eq_capped_of_hit _ m T
    ⟨_,hp.2.le,firstPassageTime_mem _ m hp.1⟩
  simp_all

/-- Infinite-horizon restart and opposite-drift likelihood hold for the entire actual first-hit prefix. -/
theorem brownianPath_oppositeDrift_firstHit_full_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν m : ℝ) (hν : 0 < ν) (hm : 0 < m)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p in {p | ∃ u : ℝ≥0, m ≤ driftedBrownianPath (-ν) p u},
      F (positiveDriftFirstHitSegment (-ν) m p)*
        G (driftedBrownianPath (-ν) (brownianShiftPath
          (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2*ν*m))*
        (∫⁻ p, F (positiveDriftFirstHitSegment ν m p) ∂P)*
        ∫⁻ q, G (driftedBrownianPath (-ν) q) ∂P := by
  let E : ℝ → Set BrownianPath := fun a => {p | ∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u}
  let S : ℝ → ℕ → Set BrownianPath := fun a n =>
    {p | (∃ u : ℝ≥0, m ≤ driftedBrownianPath a p u) ∧
      firstPassageTime (driftedBrownianPath a p) m < n+1}
  have hmono (a : ℝ) : Monotone (S a) := by
    intro n k hnk p hp
    exact ⟨hp.1,hp.2.trans_le (by gcongr)⟩
  have hunion (a : ℝ) : (⋃ n, S a n) = E a := by
    ext p
    simp only [S,E,mem_iUnion,mem_ofPred_eq]
    constructor
    · grind
    · intro hh
      obtain ⟨n,hn⟩ := exists_nat_gt (firstPassageTime (driftedBrownianPath a p) m : ℝ)
      refine ⟨n,hh,lt_trans ?_ (lt_add_one _)⟩
      exact_mod_cast hn
  let J : BrownianPath → ℝ≥0∞ := fun p => F (positiveDriftFirstHitSegment (-ν) m p)*
    G (driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p))
  let K : BrownianPath → ℝ≥0∞ := fun p => F (positiveDriftFirstHitSegment ν m p)
  have he (n : ℕ) : (∫⁻ p in S (-ν) n, J p ∂P) = (ENNReal.ofReal (Real.exp (-2*ν*m)))*(∫⁻ p in S ν n, K p ∂P)*(∫⁻ q, G (driftedBrownianPath (-ν) q) ∂P) := (brownianPath_capped_hit_setLIntegral_eq P (-ν) m ((n : ℝ≥0)+1)
    (fun z => F (z.1,stopBrownianPath (driftedBrownianPath (-ν) z.2) z.1)*
      G (driftedBrownianPath (-ν) (brownianShiftPath z.1 z.2)))).symm.trans ((brownianPath_oppositeDrift_firstHit_marked_future_lintegral P hB ν m hm
    _ F hF G hG).trans (by rw [brownianPath_capped_hit_setLIntegral_eq P ν m ((n : ℝ≥0)+1)
    (fun z => F (z.1,stopBrownianPath (driftedBrownianPath ν z.2) z.1))]; rfl))
  have hEp : P.restrict (E ν) = P := Measure.restrict_eq_self_of_ae_mem
    (brownianPath_positiveDrift_hits_ae P hB ν m hν)
  trans ⨆ n, ∫⁻ p in S (-ν) n, J p ∂P
  · change (∫⁻ p in E (-ν), J p ∂P) = _
    exact (hunion (-ν)).symm ▸ setLIntegral_iUnion_of_directed J (hmono (-ν)).directed_le
  simp_rw [he]
  rw [← ENNReal.iSup_mul, ← ENNReal.mul_iSup,
    ← setLIntegral_iUnion_of_directed K (hmono ν).directed_le, hunion ν, hEp]

/-- Staying strictly below a constant level is a measurable whole-path event. -/
theorem measurableSet_brownianPath_below (ε : ℝ) :
    MeasurableSet {p : BrownianPath | ∀ t : ℝ≥0, p t < ε} := by
  convert (measurableSet_brownianPath_joint_hit.preimage
    (measurable_const.prodMk measurable_id : Measurable (fun p => (ε,p)))).compl using 1
  grind

/-- A thin maximum band is exactly a first hit followed by avoidance of the upper edge. -/
theorem brownianPath_maximum_band_iff (ν m ε : ℝ) (p : BrownianPath)
    (hm : p 0 < m) (hε : 0 < ε)
    (hb : BddAbove (range (fun t => p t-ν*t)))
    (hat : ∃ σ : ℝ≥0, p σ-ν*σ = driftedBrownianMaximum ν p) :
    (m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε) ↔
      (∃ u : ℝ≥0, m ≤ driftedBrownianPath (-ν) p u) ∧
        ∀ t : ℝ≥0, driftedBrownianPath (-ν)
          (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p) t < ε := by
  let X := driftedBrownianPath (-ν) p
  let τ := firstPassageTime X m
  have hX0 : X 0 < m := by
    change p 0+(-ν)*0 < m
    simpa only [mul_zero,add_zero] using hm
  have hmax (t : ℝ≥0) : p t-ν*t ≤ driftedBrownianMaximum ν p := le_csSup hb (mem_range_self t)
  constructor
  · rintro ⟨hlo,hhi⟩
    have hh : ∃ u : ℝ≥0, m ≤ X u := by
      obtain ⟨σ,hσ⟩ := hat
      refine ⟨σ,?_⟩
      change m ≤ _+_
      simpa only [neg_mul,← sub_eq_add_neg] using hσ ▸ hlo
    refine ⟨hh,fun t => ?_⟩
    have hv := firstPassageTime_value_of_hit X m hX0 hh
    change p τ+(-ν)*τ = m at hv
    have ht := (hmax (τ+t)).trans_lt hhi
    rw [NNReal.coe_add] at ht
    change (p (τ+t)-p τ)+(-ν)*t < ε
    linarith
  · rintro ⟨hh,hfuture⟩
    have hv := firstPassageTime_value_of_hit X m hX0 hh
    have hlo : m ≤ driftedBrownianMaximum ν p := by
      have hl := hmax τ
      change p τ+(-ν)*τ = m at hv
      linarith only [hl,hv]
    refine ⟨hlo,?_⟩
    obtain ⟨σ,hσ⟩ := hat
    by_cases hστ : σ ≤ τ
    · have hl : X σ ≤ m := by
        /- Every point no later than an actual first hit lies at or below its level. -/
        rcases hστ.eq_or_lt with hστ | hστ
        · rw [hστ,firstPassageTime_value_of_hit X m hX0 hh]
        · exact (not_le.mp (by
            intro h
            exact (not_le.mpr hστ) (csInf_le (OrderBot.bddBelow _) h))).le
      change _+_ ≤ m at hl
      bound
    · have hτσ := (lt_of_not_ge hστ).le
      have ht := hfuture (σ-τ)
      change (p (τ+(σ-τ))-p τ)+(-ν)*(σ-τ : ℝ≥0) < ε at ht
      rw [add_tsub_cancel_of_le hτσ,NNReal.coe_sub hτσ] at ht
      change p τ+(-ν)*τ = m at hv
      linarith

/-- Whole-path upper avoidance has exactly the harmonic survival probability. -/
theorem brownianPath_below_measure (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    P {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε} =
      ENNReal.ofReal (conditionedH ν ε) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hzero : P.map (driftedBrownianMaximum ν) {ε} = 0 := by
    rw [brownianPath_globalMaximum_map P hB ν hν]
    let _ := noAtoms_brownianMaximumReferenceLaw ν
    exact measure_singleton ε
  have hne : ∀ᵐ x ∂P.map (driftedBrownianMaximum ν), x ≠ ε := by
    simpa [ae_iff,Classical.not_not,Set.ofPred_eq_eq_singleton] using hzero
  have hi : P.map (driftedBrownianMaximum ν) (Ici ε) =
      P.map (driftedBrownianMaximum ν) (Ioi ε) := by
    apply measure_congr
    filter_upwards [hne] with x hx
    exact propext (le_iff_lt_or_eq.trans (or_iff_left hx.symm))
  have he : {p : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε} =ᵐ[P]
      driftedBrownianMaximum ν ⁻¹' Iio ε := by
    filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν] with p hp
    apply propext
    constructor
    · intro hh
      obtain ⟨σ,hσ⟩ := hp.2
      have hs := hh σ
      change _+_ < ε at hs
      change driftedBrownianMaximum ν p < ε
      linarith
    · intro hh t
      change _ < ε at hh
      change _+_ < ε
      have hh' := (le_csSup hp.1 (mem_range_self t)).trans_lt hh
      linarith
  rw [measure_congr he,
    ← Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum P hB ν hν) measurableSet_Iio,
    ← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, hi,
    brownianPath_globalMaximum_Ioi P hB ν ε hν hε.le, conditionedH, ite_eq_right hν.ne',
    ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]

/-- The actual law of negative-drift Brownian motion conditioned below a positive upper level. -/
def brownianBelowConditionedLaw (P : Measure BrownianPath) (ν ε : ℝ) :
    Measure BrownianPath :=
  (ENNReal.ofReal (conditionedH ν ε))⁻¹ •
    (P.restrict {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε}).map (driftedBrownianPath (-ν))

/-- The actual upper-conditioned future law is normalized, without an entrance-law assumption. -/
theorem isProbabilityMeasure_brownianBelowConditionedLaw (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    IsProbabilityMeasure (brownianBelowConditionedLaw P ν ε) := by
  have hh : 0 < conditionedH ν ε := by
    rw [conditionedH,ite_eq_right hν.ne']
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hn : ENNReal.ofReal (conditionedH ν ε) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hh)
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_⟩
  rw [brownianBelowConditionedLaw,Measure.smul_apply,smul_eq_mul,Measure.map_apply hmD MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    brownianPath_below_measure P hB ν ε hν hε,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]

/-- Every test of the upper-conditioned law is its exact normalized avoidance integral. -/
theorem lintegral_brownianBelowConditionedLaw (P : Measure BrownianPath) (ν ε : ℝ)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε) =
      (ENNReal.ofReal (conditionedH ν ε))⁻¹*
        ∫⁻ q in {q | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε},
          G (driftedBrownianPath (-ν) q) ∂P := by
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  rw [brownianBelowConditionedLaw,lintegral_smul_measure,smul_eq_mul,lintegral_map hG hmD]

/-- Conditioning below the band edge restores its exact harmonic mass for every nonnegative test. -/
theorem brownianPath_below_lintegral_eq_conditioned (P : Measure BrownianPath)
    (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q in {q | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε},
      G (driftedBrownianPath (-ν) q) ∂P) =
      ENNReal.ofReal (conditionedH ν ε)*∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε := by
  rw [lintegral_brownianBelowConditionedLaw P ν ε G hG,← mul_assoc,
    ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (by
      rw [conditionedH,ite_eq_right hν.ne']
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))) ENNReal.ofReal_ne_top,one_mul]

/-- The exact source thin-band identity, including its normalized future law and both scalar factors. -/
theorem brownianPath_williams_thinBand_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν m ε : ℝ)
    (hν : 0 < ν) (hm : 0 < m) (hε : 0 < ε)
    (F : StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p in {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε},
      F (positiveDriftFirstHitSegment (-ν) m p)*
        G (driftedBrownianPath (-ν) (brownianShiftPath
          (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2*ν*m))*ENNReal.ofReal (conditionedH ν ε)*
        (∫⁻ p, F (positiveDriftFirstHitSegment ν m p) ∂P)*
        ∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε := by
  /- The exact thin-band identity on actual paths, with its full stopped prefix and future. -/
  have brownianPath_maximum_band_lintegral :
      (∫⁻ p in {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε},
        F (positiveDriftFirstHitSegment (-ν) m p)*
          G (driftedBrownianPath (-ν) (brownianShiftPath
            (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P) =
        ENNReal.ofReal (Real.exp (-2*ν*m))*(∫⁻ p, F (positiveDriftFirstHitSegment ν m p) ∂P)*
          ∫⁻ q in {q | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε},
            G (driftedBrownianPath (-ν) q) ∂P := by
    classical
    let E : Set BrownianPath := {q | ∀ t : ℝ≥0, q t < ε}
    have hE : MeasurableSet E := measurableSet_brownianPath_below ε
    let G' : BrownianPath → ℝ≥0∞ := E.indicator G
    have hG' : Measurable G' := hG.indicator hE
    have he := brownianPath_oppositeDrift_firstHit_full_lintegral P hB ν m hν hm F hF G' hG'
    let H : Set BrownianPath := {p | ∃ u : ℝ≥0, m ≤ driftedBrownianPath (-ν) p u}
    have hmD : Measurable (driftedBrownianPath (-ν)) :=
      continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
    have hH : MeasurableSet H := measurableSet_brownianPath_joint_hit.preimage (measurable_const.prodMk hmD)
    let B : Set BrownianPath := {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε}
    have hM := aemeasurable_driftedBrownianMaximum P hB ν hν
    have hBset : NullMeasurableSet B P := hM.nullMeasurableSet_preimage measurableSet_Ico
    let V : BrownianPath → BrownianPath := fun p => driftedBrownianPath (-ν)
      (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)
    have hl : H.indicator (fun p => F (positiveDriftFirstHitSegment (-ν) m p)*G' (V p)) =ᵐ[P]
        B.indicator (fun p => F (positiveDriftFirstHitSegment (-ν) m p)*G (V p)) := by
      filter_upwards [brownianPath_negativeDrift_maximum_attained_ae P hB ν hν,hB.eval_zero_ae_eq_zero]
        with p hp hp0
      have hb := brownianPath_maximum_band_iff ν m ε p (hp0 ▸ hm) hε hp.1 hp.2
      change (p ∈ B ↔ p ∈ H ∧ V p ∈ E) at hb
      by_cases hhit : p ∈ H
      · by_cases hav : V p ∈ E
        · simp [Set.indicator_apply,ite_eq_left hhit,ite_eq_left hav,G',ite_eq_left (hb.mpr ⟨hhit,hav⟩)]
        · simp only [Set.indicator_apply,ite_eq_left hhit,ite_eq_right hav,G',mul_zero,
            ite_eq_right (fun h => hav (hb.mp h).2)]
      · simp [Set.indicator_apply,ite_eq_right hhit,ite_eq_right (fun h => hhit (hb.mp h).1)]
    have hbelow : MeasurableSet {q : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε} := hE.preimage hmD
    rw [show (fun q => G' (driftedBrownianPath (-ν) q)) =
        {q : BrownianPath | ∀ t : ℝ≥0, driftedBrownianPath (-ν) q t < ε}.indicator
          (fun q => G (driftedBrownianPath (-ν) q)) by
      funext q
      simp only [G',E,Set.indicator_apply,mem_ofPred_eq],
      lintegral_indicator hbelow] at he
    rw [← lintegral_indicator hH] at he
    rw [lintegral_congr_ae hl,lintegral_indicator₀ hBset] at he
    exact he
  rw [brownianPath_maximum_band_lintegral,
    brownianPath_below_lintegral_eq_conditioned P ν ε hν hε G hG]
  ring

end DOZZ.Proofs
