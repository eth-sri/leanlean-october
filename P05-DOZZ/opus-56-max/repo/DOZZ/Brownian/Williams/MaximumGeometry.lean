module

public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DOZZ.Proofs

theorem exponential_series_finite (c : ℝ) (hc : 0 < c) :
     ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c*n))  ≠ ∞ := by
  have he (n : ℕ) : ENNReal.ofReal (Real.exp (-c*n)) =  ENNReal.ofReal (Real.exp (-c)) ^n := by
    rw [← ENNReal.ofReal_pow (by positivity),← Real.exp_nat_mul]
    ring_nf
  simp_rw [he]
  rw [ENNReal.tsum_geometric]
  apply ENNReal.inv_ne_top.mpr
  exact ne_of_gt (tsub_pos_iff_lt.mpr (by
    simp_all))

variable {P : Measure BrownianPath} {p : BrownianPath} {ν : ℝ} {s : ℝ≥0}
  (hb : BddAbove (range (fun t : ℝ≥0 => p t-ν*(t : ℝ)))) (hν : 0 < ν)

theorem maximum_attained_of_escape (hp : Tendsto (fun t  => p t-ν*t) atTop atBot) :
    ∃ σ , ∀ t , p t-ν*t ≤ p σ-ν*σ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_atBot.mp hp) (p 0))
  let X  := driftedBrownianPath (-ν) p
  obtain ⟨σ,hσ⟩ := brownianPath_runningMaximum_attained X T
  refine ⟨σ.1,fun t => ?_⟩
  by_cases ht : t ≤ T
  · have hh := le_ciSup (brownianPath_Iic_bddAbove X T) ⟨t,ht⟩
    rw [hσ] at hh
    change p t+ _ *(t : ℝ) ≤ _+ _ at hh
    linarith
  · have hh0 := le_ciSup (brownianPath_Iic_bddAbove X T) ⟨(0 : ℝ≥0),by simp⟩
    rw [hσ] at hh0
    have hh  := hT t (le_of_lt (lt_of_not_ge ht))
    rw [show X 0 = p 0 by
        change _+ _ *(0 : ℝ) = _
        simp] at hh0
    change _ ≤ _+ _ *(σ.1 : ℝ) at hh0
    linarith

include hν

/-- The global negative-drift maximum is attained and its entire range is bounded above almost surely. -/
theorem brownianPath_negativeDrift_maximum_attained_ae (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, BddAbove (range (fun t : ℝ≥0 => p t-ν*t)) ∧
      ∃ σ , p σ-ν*σ = driftedBrownianMaximum ν p := by
  filter_upwards [ show ∀ᵐ p ∂P, Tendsto (fun t : ℝ≥0 => p t-ν*(t : ℝ)) atTop atBot by
      let C : ℕ → Set BrownianPath := fun n => {p | ∃ u ,
        ν*n/4 < p (n+u)-p n-ν*u}
      have hC :  ∑' n, P (C n)  ≠ ∞ := by
        have hc n : P (C n) = ENNReal.ofReal (Real.exp (-(ν^2/2)*n)) := by
          have hh := negativeDriftBrownian_maximum_tail (ν*n/4) hν (hB.shift n) (by positivity)
          grind
        simp_rw [hc]
        apply exponential_series_finite <;> positivity
      filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top
                                  (exponential_series_finite (ν^2/32) (by positivity))
                                  (ENNReal.tsum_le_tsum (by
          intro n
          convert  brownian_terminal_event_bound (a := -ν/4) (-ν^2*n/16) n {p  | ν*n/4 < p n} hB.toIsPreBrownianReal fun p hp => by
           have hh := mul_le_mul_of_nonpos_left hp.le (show -ν/4 ≤ 0 by linarith)
           linarith  using 2
          congr 1
          rw [NNReal.coe_natCast]
          ring))),ae_eventually_notMem hC] with p hpA hpC
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hpA.and hpC)
      apply tendsto_atBot.mpr
      intro R
      obtain ⟨n,hn⟩ := exists_nat_gt (max (N : ℝ) (-2*R/ν))
      have hnN : N ≤ n := by exact_mod_cast (le_max_left ..).trans hn.le
      have hR : -ν*n/2 ≤ R := by
        have hh := (le_max_right ..).trans hn.le
        have hh' := mul_le_mul_of_nonneg_right hh hν.le
        have hcancel :  -2*R/ν *ν = -2*R := by field_simp
        linarith
      refine eventually_atTop.mpr ⟨n,fun t ht => ?_⟩
      have hx  := not_lt.mp (hN n hnN).1
      have hy  :=
        not_lt.mp fun h => (hN n hnN).2 ⟨t-n,h⟩
      rw [add_tsub_cancel_of_le ht,NNReal.coe_sub ht,NNReal.coe_natCast] at hy
      linarith ] with p hp
  obtain ⟨σ,hσ⟩ := maximum_attained_of_escape hp
  have hb : BddAbove (range fun t  => p t-ν*t) := ⟨p σ-ν*σ,by
    rintro y ⟨t,rfl⟩
    grind⟩
  refine ⟨hb,σ,?_⟩
  apply le_antisymm (le_csSup hb (mem_range_self σ))
  grind [csSup_le, range_nonempty]

/-- The maximum `DOZZ.driftedBrownianMaximum` is measurable under any positive-drift Brownian
law. -/
theorem aemeasurable_driftedBrownianMaximum (hB : IsBrownianReal (fun t p => p t) P) :
    AEMeasurable (driftedBrownianMaximum ν) P := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ := hDc.to_subtype
  have hm (u : D) : Measurable  fun p : BrownianPath => p u.1-ν*(u.1 : ℝ)  :=
    (ContinuousMap.measurable_eval u.1).sub measurable_const
  apply (Measurable.iSup hm).aemeasurable.congr
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB] with p hp
  exact hDd.ciSup (by fun_prop) hp.1

omit hν in
include hb in
/-- On a bounded path the first hit of the global maximum equals its maximizing time. -/
theorem firstPassageTime_globalMaximum :
    firstPassageTime (driftedBrownianPath (-ν) p) (driftedBrownianMaximum ν p) =
      driftedBrownianMaximumTime ν p := by
  unfold firstPassageTime driftedBrownianMaximumTime
  congr 1
  ext t
  change _ ≤ _+ _ *(t : ℝ) ↔
    _ = _
  have hh : _ ≤ driftedBrownianMaximum .. := le_csSup hb (mem_range_self t)
  grind

/-- The actual global maximizing time is measurable under the Brownian law. -/
theorem aemeasurable_driftedBrownianMaximumTime (hB : IsBrownianReal (fun t p => p t) P) :
    AEMeasurable (driftedBrownianMaximumTime ν) P := by
  apply (measurable_firstPassageTime_joint.comp_aemeasurable ((aemeasurable_driftedBrownianMaximum hν hB).prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable)).congr
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB] with p hp
  exact firstPassageTime_globalMaximum hp.1

/-- The literal lifetime-marked path preceding the maximum is measurable. -/
theorem aemeasurable_brownianPreMaximumSegment (hB : IsBrownianReal (fun t p => p t) P) :
    AEMeasurable (brownianPreMaximumSegment ν) P := by
  have hσ := aemeasurable_driftedBrownianMaximumTime hν hB
  convert hσ.prodMk (continuous_stopBrownianPath.measurable.comp_aemeasurable
    (hσ.prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable)) using 1
  funext p
  dsimp only [brownianPreMaximumSegment,Function.comp_def]
  congr 1
  congr 1
  apply ContinuousMap.ext
  intro t
  change _-_ = p t+ -ν *_
  ring

/-- The literal path following and recentered at the global maximum is measurable. -/
theorem aemeasurable_brownianPostMaximumPath (hB : IsBrownianReal (fun t p => p t) P) :
    AEMeasurable (brownianPostMaximumPath ν) P := by
  convert (show Continuous  fun z : (ℝ≥0 × BrownianPath) × ℝ =>
      (⟨fun t => z.1.2 (z.1.1+t)-z.2,by fun_prop⟩ : BrownianPath)  by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous fun z : ((ℝ≥0 × BrownianPath) × ℝ) × ℝ≥0 =>
       z.1.1.2 (z.1.1.1+z.2)-z.1.2
      fun_prop).measurable.comp_aemeasurable (((aemeasurable_driftedBrownianMaximumTime hν hB).prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable).prodMk (aemeasurable_driftedBrownianMaximum hν hB)) using 1
  funext p
  apply ContinuousMap.ext
  intro t
  change p _-ν*((driftedBrownianMaximumTime ..+t : ℝ≥0) : ℝ)-
      driftedBrownianMaximum .. =
    p (driftedBrownianMaximumTime ..+t)+ -ν *((driftedBrownianMaximumTime ..+t : _) : ℝ)-
      driftedBrownianMaximum ..
  ring

/-- The global maximum has the exact exponential upper tail. -/
theorem brownianPath_globalMaximum_Ioi (hB : IsBrownianReal (fun t p => p t) P) {x : ℝ} (hx : 0 ≤ x) :
    P.map (driftedBrownianMaximum ν) (Ioi x) = ENNReal.ofReal (Real.exp (-2*ν*x)) := by
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_driftedBrownianMaximum hν hB)
    measurableSet_Ioi]
  exact (measure_congr (by
      filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB] with p hp
      apply propext
      constructor
      · grind
      · rintro ⟨t,ht⟩
        exact ht.trans_le (le_csSup hp.1 (mem_range_self t)))).trans (brownianPath_negativeDrift_maximum_tail x hν hB hx)

/-- A Brownian path's maximum is nonnegative almost surely. -/
theorem brownianPath_globalMaximum_nonneg_ae (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, 0 ≤ driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB,
    hB.eval_zero_ae_eq_zero] with p hp hp0
  have hh := le_csSup hp.1 (mem_range_self (0 : ℝ≥0))
  change _-ν*(0 : ℝ) ≤ driftedBrownianMaximum .. at hh
  linarith

/-- The literal maximum has the Williams reference law. -/
theorem brownianPath_globalMaximum_map (hB : IsBrownianReal (fun t p => p t) P) :
    P.map (driftedBrownianMaximum ν) = brownianMaximumReferenceLaw ν := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (show 0 < 2*ν by positivity)
  rw [brownianMaximumReferenceLaw_eq_expMeasure]
  apply Measure.ext_of_Iic
  intro x
  rw [← ofReal_cdf (expMeasure (2*ν)) x, cdf_expMeasure_eq (by positivity)]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx,← compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi,
      brownianPath_globalMaximum_Ioi hν hB hx, ENNReal.ofReal_sub 1,ENNReal.ofReal_one]
    · simp
    positivity
  · rw [ite_eq_right hx,ENNReal.ofReal_zero,Measure.map_apply_of_aemeasurable
      (aemeasurable_driftedBrownianMaximum hν hB) measurableSet_Iic]
    apply measure_mono_null (t := {p | driftedBrownianMaximum ν p < 0})
    · grind
    · simpa only [ae_iff,Classical.not_not] using  (brownianPath_globalMaximum_nonneg_ae hν hB).mono fun p => not_lt.mpr

omit hν

/-- The maximum law has no atoms; ties against an independent past maximum have zero probability. -/
theorem noAtoms_brownianMaximumReferenceLaw : NullSingletonClass (brownianMaximumReferenceLaw ν) := by
  unfold brownianMaximumReferenceLaw
  infer_instance

/-- The past maximum relative to the endpoint of a deterministic interval. -/
def brownianPastMaximumGap (ν : ℝ) (s : ℝ≥0) (p : BrownianPath) : ℝ :=
  (⨆ u : Iic s, p u-ν*(u : ℝ))-(p s-ν*(s : ℝ))

include hν in
/-- No deterministic cut has equal past and future maximum gaps. -/
theorem brownianPath_no_maximum_tie_at_cut (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, brownianPastMaximumGap ν s p ≠
      driftedBrownianMaximum ν (brownianShiftPath s p) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hM := aemeasurable_driftedBrownianMaximum hν hB
  let M : BrownianPath → ℝ := hM.mk (driftedBrownianMaximum ν)
  let _ := noAtoms_brownianMaximumReferenceLaw (ν := ν)
  have hsingle x : P {p | x = M p} = 0 := by
    have hh := congrArg (fun μ : Measure ℝ => μ {x}) ((Measure.map_congr hM.ae_eq_mk.symm).trans (brownianPath_globalMaximum_map hν hB))
    rw [Measure.map_apply hM.measurable_mk (measurableSet_singleton x)] at hh
    simpa only [Set.preimage,mem_singleton_iff,eq_comm,measure_singleton] using hh
  let D := brownianPastMaximumGap ν s
  have hD : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t) (fun t => ContinuousMap.measurable_eval t) s] (brownianPastMaximumGap ν s) := by
      obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (Iic s)
      let _ := hDc.to_subtype
      have hm (u : D) : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
          _ s]
          (fun p : BrownianPath => _-ν*(u.1.1 : ℝ)) :=
        (measurable_brownianPath_eval_raw s u.1.2).sub measurable_const
      convert ((Measurable.iSup hm).sub
    ((measurable_brownianPath_eval_raw s le_rfl).sub (measurable_const (a := ν*(s : ℝ))))) using 1
      funext p
      change _-_ =
        (⨆ u : D, _)-(p s-ν*_)
      congr 1
      have hb : BddAbove (range fun u : Iic s => p u-ν*(u : ℝ)) := by
        have hh := brownianPath_Iic_bddAbove (driftedBrownianPath (-ν) p) s
        change BddAbove (range fun u : Iic s => _+_*(u : ℝ)) at hh
        grind
      exact (hDd.ciSup (by fun_prop) hb).symm
  have hmD : Measurable D := hD.mono ((brownianRawFiltration ..).le s) le_rfl
  have hmS : Measurable (fun p : BrownianPath => brownianShiftPath s p) :=
    continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
  let E : Set (ℝ × BrownianPath) := {z | z.1 = M z.2}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst (hM.measurable_mk.comp measurable_snd)
  have heq : ∀ᵐ p ∂P, driftedBrownianMaximum ν (brownianShiftPath s p) = M (brownianShiftPath s p) := by
    have hj := brownianPath_bounded_restart_map s hB (isStoppingTime_const _ s) fun _ => le_rfl
    have hh : driftedBrownianMaximum ν =ᵐ[P.map (brownianShiftPath s)] M := by
      rw [hj]
      exact hM.ae_eq_mk
    exact ae_eq_comp hmS.aemeasurable hh
  have hne : ∀ᵐ p ∂P, D p ≠ M (brownianShiftPath s p) := by
    simpa only [ae_iff,Classical.not_not] using (by
        exact ((Measure.map_apply (hmD.prodMk hmS) hE).symm.trans (by rw [brownianPath_deterministic_restart_joint_map s hB hD])).trans (by
                simp [Measure.prod_apply hE, E, hsingle]))
  filter_upwards [hne,heq] with p hp heq
  grind

include hb in
/-- Two attained global maxima on opposite sides of a cut force equal maximum gaps. -/
theorem brownianPath_maximum_tie_of_two_hits {u v : ℝ≥0} (hu : u ≤ s) (hv : s ≤ v) (hpu : p u-ν*u = driftedBrownianMaximum ν p) (hpv : p v-ν*v = driftedBrownianMaximum ν p) :
    brownianPastMaximumGap ν s p = driftedBrownianMaximum ν (brownianShiftPath s p) := by
  let M := driftedBrownianMaximum ν p
  let X  := driftedBrownianPath (-ν) p
  have hmax (t : ℝ≥0) : _ ≤ M := le_csSup hb (mem_range_self t)
  have hb' : BddAbove (range fun t  => brownianShiftPath s p t-ν*t) := by
    refine ⟨M-(p s-ν*s),?_⟩
    rintro y ⟨t,rfl⟩
    have hh := hmax (s+t)
    rw [NNReal.coe_add] at hh
    change p _-p s-ν*(t : ℝ) ≤ _
    linarith
  have hpast :  ⨆ t : Iic s, p t-ν*t  = M := by
    apply le_antisymm (ciSup_le fun t : Iic s => hmax t)
    change _ = M at hpu
    rw [← hpu]
    have hbI : BddAbove (range fun u : Iic s => p u-ν*(u : ℝ)) := by
      have hh := brownianPath_Iic_bddAbove X s
      change BddAbove (range fun u : Iic s => _+ _ *(u : ℝ)) at hh
      grind
    exact le_ciSup hbI (⟨u,hu⟩ : Iic s)
  have hfuture : driftedBrownianMaximum ν (brownianShiftPath s p) = M-(p s-ν*s) := by
    apply le_antisymm (csSup_le (range_nonempty _) (by
      rintro y ⟨t,rfl⟩
      have hh := hmax (s+t)
      rw [NNReal.coe_add] at hh
      change p _-p s-ν*(t : ℝ) ≤ _
      linarith))
    have hh := le_csSup hb' (mem_range_self (v-s))
    change p _-p s-ν*((v-s : ℝ≥0) : ℝ) ≤
      driftedBrownianMaximum .. at hh
    rw [add_tsub_cancel_of_le hv,NNReal.coe_sub hv] at hh
    grind [driftedBrownianMaximum]
  grind [brownianPastMaximumGap]

include hν in
/-- The maximizing time attains the global maximum almost surely. -/
theorem brownianPath_globalMaximumTime_attains_ae (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, p (driftedBrownianMaximumTime ν p)-ν*(driftedBrownianMaximumTime ν p) =
      driftedBrownianMaximum ν p := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB] with p hp
  have hh := firstPassageTime_mem (driftedBrownianPath (-ν) p) (driftedBrownianMaximum ..)
    (by
      obtain ⟨t,ht⟩ := hp.2
      refine ⟨t,?_⟩
      change _ ≤ _+ _ *(t : ℝ)
      linarith)
  rw [firstPassageTime_globalMaximum hp.1] at hh
  have hl := le_csSup hp.1 (mem_range_self (driftedBrownianMaximumTime ν p))
  change p _-ν*(driftedBrownianMaximumTime .. : ℝ) ≤
    driftedBrownianMaximum .. at hl
  apply le_antisymm hl
  change _ ≤ p _+
     -ν *(driftedBrownianMaximumTime .. : ℝ) at hh
  linarith

/-- Approaching the value of a unique attained maximum forces first-hit times to its location. -/
theorem firstPassageTime_tendsto_unique_maximum {M : ℝ} {σ : ℝ≥0} (hmax : ∀ t , p t ≤ M) (hσ : p σ = M) (hunique : ∀ t , p t = M → t = σ) {cs : ℕ → ℝ} (hcs : ∀ n, cs n ≤ M) (hlim : Tendsto cs atTop (𝓝 M)) :
    Tendsto (fun n => firstPassageTime p (cs n)) atTop (𝓝 σ) := by
  have hupper n : firstPassageTime .. ≤ σ :=
    csInf_le (s := {u : ℝ≥0 | cs n ≤ p u}) (OrderBot.bddBelow _) (by grind)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained p t
    have hpast :  ⨆ v : Iic t, p v  < M := by
      grind
    filter_upwards [(tendsto_order.mp hlim).1 _ hpast] with n hn
    by_contra h
    have hhit  := firstPassageTime_mem p _ ⟨σ,hσ ▸ hcs n⟩
    have hpast := le_ciSup (brownianPath_Iic_bddAbove p t) ⟨_,le_of_not_gt h⟩
    grind
  · intro t ht
    apply Filter.Eventually.of_forall <;> grind

include hν

/-- The first hits of levels approaching the actual maximum converge to its unique maximizing time. -/
theorem brownianPath_firstPassageTime_tendsto_globalMaximumTime_ae (hB : IsBrownianReal (fun t p => p t) P) :
    ∀ᵐ p ∂P, ∀ cs : ℕ → ℝ, (∀ n, cs n ≤ driftedBrownianMaximum ν p) →
      Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν p)) →
      Tendsto (fun n => firstPassageTime (driftedBrownianPath (-ν) p) (cs n))
        atTop (𝓝 (driftedBrownianMaximumTime ν p)) := by
  filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB,
    brownianPath_globalMaximumTime_attains_ae hν hB,
     show ∀ᵐ p ∂P, ∀ t : ℝ≥0, p t-ν*(t : ℝ) = driftedBrownianMaximum .. → t = driftedBrownianMaximumTime ν p by
      have hcuts : ∀ᵐ p ∂P, ∀ q : ℚ, brownianPastMaximumGap ν (Real.toNNReal q) p ≠
          driftedBrownianMaximum .. :=
        ae_all_iff.mpr fun q => brownianPath_no_maximum_tie_at_cut hν hB
      filter_upwards [hcuts,brownianPath_negativeDrift_maximum_attained_ae hν hB,
        brownianPath_globalMaximumTime_attains_ae hν hB] with p hp hb hσ
      intro t ht
      apply le_antisymm
      · by_contra h
        obtain ⟨q,hqσ,hqt⟩ := exists_rat_btwn (show
          (driftedBrownianMaximumTime .. : ℝ) < (t : ℝ) from by exact_mod_cast lt_of_not_ge h)
        have hq0  := (driftedBrownianMaximumTime ..).coe_nonneg.trans hqσ.le
        apply hp q
        apply brownianPath_maximum_tie_of_two_hits hb.1
        · exact_mod_cast (by grind [Real.coe_toNNReal] :
             driftedBrownianMaximumTime ν p  ≤ (Real.toNNReal q : ℝ))
        · exact_mod_cast (by grind [Real.coe_toNNReal] :
            (Real.toNNReal q : ℝ) ≤ (t : ℝ))
        · assumption
        assumption
      · by_contra h
        obtain ⟨q,hqt,hqσ⟩ := exists_rat_btwn (show
          (t : ℝ) < (driftedBrownianMaximumTime .. : ℝ) from by exact_mod_cast lt_of_not_ge h)
        have hq0  := t.coe_nonneg.trans hqt.le
        apply hp q
        apply brownianPath_maximum_tie_of_two_hits hb.1
        · exact_mod_cast (by grind [Real.coe_toNNReal] :
            t ≤ (Real.toNNReal q : ℝ))
        · exact_mod_cast (by grind [Real.coe_toNNReal] :
            (Real.toNNReal q : ℝ) ≤  driftedBrownianMaximumTime ν p )
        · assumption
        assumption ] with p hp hσ hu
  intro cs hcs hlim
  apply firstPassageTime_tendsto_unique_maximum ?_ ?_ ?_ hcs hlim
  · intro t
    have hh := le_csSup hp.1 (mem_range_self t)
    change _ ≤ driftedBrownianMaximum .. at hh
    change _+ _ ≤ driftedBrownianMaximum ..
    linarith
  · change p _+ -ν *(driftedBrownianMaximumTime .. : ℝ) = _
    grind
  · intro t ht
    apply hu t
    change _+ _ = driftedBrownianMaximum .. at ht
    grind

end DOZZ.Proofs
