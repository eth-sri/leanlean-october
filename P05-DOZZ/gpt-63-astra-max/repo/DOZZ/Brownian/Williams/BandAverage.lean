/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Williams.EntranceLimit
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

/-!
# Actual lifetime-indexed first-hit reversal density

This module closes the first density calculation in the first-hit reversal.
It uses the existing exact dyadic lifetime-cell law and the pathwise
convergence of the complete observation/lifetime tuple. No restart is applied
at a random observation time.

The density is kept in forward coordinate order: coordinate `i` corresponds
to reversed time `ss i.rev`. Its elapsed times are the differences of
`T - ss i.rev`; the finite killed/hitting density therefore retains the final
elapsed time of the source cell formula before taking its limit.

All analytic helpers here are private to that limit. The killed kernel is
jointly continuous at positive elapsed time even on the state boundary: its
Gaussian difference can be written using the positive parts of both states.
Continuity of the complete finite density gives a uniform bound on each
compact observation/lifetime set and a small compact ceiling-offset interval.
Fatou first proves finite mass of the limiting density. Dominated convergence
then identifies every compactly supported nonnegative continuous test.
Regular-measure uniqueness gives the localized pushforward identity, and a
countable exhaustion removes the lifetime gap above the last observation.

The main conclusion is the actual random-lifetime reversed observation
measure, including its lifetime mark. Identifying the conditioned last-exit
measure with the same density and assembling the final stopped-path statement
are separate steps; this module does not assert that statement.
-/

private theorem killed_eq_positiveParts (a : ℝ) (T : ℝ≥0) (x y : ℝ) :
    brownianKilledTransitionPDF a T x y =
      Real.exp (a*(y-x)-a^2*T/2)*
        (gaussianPDFReal 0 T (max y 0-max x 0)-gaussianPDFReal 0 T (max y 0+max x 0)) := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · simp [brownianKilledTransitionPDF,ite_eq_left (show 0 < x ∧ 0 < y from ⟨hx,hy⟩),max_eq_left hx.le,max_eq_left hy.le]
    · simp only [brownianKilledTransitionPDF,ite_eq_right (show ¬ (0 < x ∧ 0 < y) from (hy ·.2)),max_eq_right (not_lt.mp hy),
        zero_sub,zero_add,gaussianPDFReal,sub_zero,neg_sq,sub_self,mul_zero]
  · simp only [brownianKilledTransitionPDF,ite_eq_right (show ¬ (0 < x ∧ 0 < y) from (hx ·.1)),max_eq_right (not_lt.mp hx),
      sub_zero,add_zero,sub_self,mul_zero]

private theorem killed_continuousAt (a : ℝ) (T : ℝ≥0) (x y : ℝ) (hT : T ≠ 0) :
    ContinuousAt (fun z : ℝ≥0 × (ℝ × ℝ) => brownianKilledTransitionPDF a z.1 z.2.1 z.2.2) (T,(x,y)) := by
  simp_rw [killed_eq_positiveParts]
  have h1 : ContinuousAt (fun z =>
      gaussianPDFReal 0 z.1 (max z.2.2 0-max z.2.1 0)) (T,(x,y)) :=
    (continuousAt_brownian_heatPDF T _ hT).comp_of_eq
     
      (continuous_fst.prodMk ((continuous_snd.snd.max continuous_const).sub
        (continuous_snd.fst.max continuous_const))).continuousAt rfl
  have h2 : ContinuousAt (fun z =>
      gaussianPDFReal 0 z.1 (max z.2.2 0+max z.2.1 0)) (T,(x,y)) :=
    (continuousAt_brownian_heatPDF T _ hT).comp_of_eq
     
      (continuous_fst.prodMk ((continuous_snd.snd.max continuous_const).add
        (continuous_snd.fst.max continuous_const))).continuousAt rfl
  have he : Continuous (fun z : ℝ≥0 × (ℝ × ℝ) => Real.exp (a*(z.2.2-z.2.1)-a^2*(z.1 : ℝ)/2)) := by fun_prop
  fun_prop

private theorem finiteDensity_continuousAt (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (c : ℝ) (xs : Fin n → ℝ) (t : ℝ) (hds : ∀ i, 0 < ds i)
    (ht : brownianFirstHitHorizon n ds < t) :
    ContinuousAt (fun z =>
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
    have htaild : Continuous (Fin.tail : (Fin (n+1) → ℝ≥0) → Fin n → ℝ≥0) := by
      apply continuous_pi
      intro i
      exact continuous_apply i.succ
    have htailx : Continuous (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ) := by
      apply continuous_pi
      intro i
      exact continuous_apply i.succ
    have hk := (killed_continuousAt (-a) _ c _ (ne_of_gt (hds 0))).comp_of_eq (x := (ds,(c,(xs,t))))
      (hd.prodMk (continuous_snd.fst.prodMk hx)).continuousAt rfl
    have hr := (ih (Fin.tail ds) (xs 0) (Fin.tail xs) (t-ds 0) (hds ·.succ) (by
      change (ds 0+brownianFirstHitHorizon n (Fin.tail ds) : ℝ≥0) < t at ht
      rw [NNReal.coe_add] at ht
      linarith)).comp_of_eq (x := (ds,(c,(xs,t))))
      ((htaild.comp continuous_fst).prodMk
        (hx.prodMk ((htailx.comp continuous_snd.snd.fst).prodMk
          (continuous_snd.snd.snd.sub (NNReal.continuous_coe.comp hd))))).continuousAt rfl
    simp_rw [brownianFirstHitFinitePDF,ENNReal.toReal_mul,ENNReal.toReal_ofReal']
    fun_prop

/-- Tailing a finite tuple of nonnegative elapsed times is continuous. -/
private theorem continuous_fin_tail_nnreal (n : ℕ) : Continuous (Fin.tail : (Fin (n+1) → ℝ≥0) → Fin n → ℝ≥0) := by
  fun_prop

/-- Tailing a finite tuple of sampled real states is continuous. -/
private theorem continuous_fin_tail_real (n : ℕ) : Continuous (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ) := by
  fun_prop

/-- The complete finite density is jointly measurable in every elapsed time, starting level, state and absolute lifetime. -/
private theorem measurable_brownianFirstHitFinitePDF_all (a : ℝ) (n : ℕ) :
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
      exact ((measurable_brownianKilledTransitionPDF_time (-a)).comp
        (hd.prodMk ((measurable_fst.comp measurable_snd).prodMk hx))).ennreal_ofReal.mul
        (ih.comp (((continuous_fin_tail_nnreal n).measurable.comp measurable_fst).prodMk (hx.prodMk (((continuous_fin_tail_real n).measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub (NNReal.continuous_coe.measurable.comp hd))))))

private theorem elapsed_continuous (n : ℕ) :
    Continuous (brownianFirstHitElapsed n) := by
  cases n with
  | zero =>
    fun_prop
  | succ n =>
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_apply 0
    · exact (continuous_apply j.succ).sub (continuous_apply j.castSucc)

private theorem reversal_times_pos (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (hss : StrictMono ss) (v : ℝ≥0) (hv : ss (Fin.last n) < v) (i : Fin (n+1)) :
    0 < v-ss i.rev :=
  tsub_pos_iff_lt.mpr ((hss.monotone (Fin.le_last i.rev)).trans_lt hv)

private theorem reversal_times_strictMono (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (hss : StrictMono ss) (v : ℝ≥0) (hv : ss (Fin.last n) < v) :
    StrictMono (fun i : Fin (n+1) => v-ss i.rev) := by
  intro i j hij
  exact tsub_lt_tsub_left_of_le ((hss.monotone (Fin.le_last i.rev)).trans hv.le)
    (hss (Fin.rev_lt_rev.mpr hij))

/-- The source reversal density, in forward coordinate order, with its absolute lifetime retained. -/
def brownianFirstHitReversedPDF (a c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (z : (Fin (n+1) → ℝ) × ℝ) : ℝ≥0∞ :=
  brownianFirstHitFinitePDF a (n+1)
    (brownianFirstHitElapsed (n+1) (fun i => Real.toNNReal z.2-ss i.rev)) c z.1 z.2

theorem measurable_brownianFirstHitReversedPDF (a c : ℝ) (n : ℕ) (ss : Fin (n+1) → ℝ≥0) :
    Measurable (brownianFirstHitReversedPDF a c n ss) := by
  exact (measurable_brownianFirstHitFinitePDF_all a (n+1)).comp
    (f := fun z : (Fin (n+1) → ℝ) × ℝ =>
      (brownianFirstHitElapsed _ (Real.toNNReal z.2-ss ·.rev), (c, z)))
    (((elapsed_continuous (n+1)).measurable.comp (by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_real_toNNReal.comp measurable_snd).sub measurable_const)).prodMk (measurable_const.prodMk measurable_id))

private theorem tendsto_gridPDF (a c : ℝ) (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (hss : StrictMono ss) (hs0 : 0 < ss 0) (b : ℝ≥0) (hb : ss (Fin.last n) < b)
    (z : (Fin (n+1) → ℝ) × ℝ) (hz : b < z.2) :
    Tendsto (fun m => brownianFirstHitFinitePDF a (n+1)
      (brownianFirstHitElapsed (n+1)
        (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2)
      atTop (𝓝 (brownianFirstHitReversedPDF a c n ss z)) := by
  let ts : Fin (n+1) → ℝ≥0 := fun i => Real.toNNReal z.2-ss i.rev
  have ht : ss (Fin.last n) < Real.toNNReal z.2 := by
    apply hb.trans
    apply NNReal.coe_lt_coe.mp
    rwa [Real.coe_toNNReal z.2 ((NNReal.coe_nonneg b).trans hz.le)]
  have hts := reversal_times_strictMono n ss hss _ ht
  have hh : brownianFirstHitHorizon _ (brownianFirstHitElapsed _ ts) < z.2 := by
    rw [brownianFirstHitHorizon_elapsed n ts hts.monotone]
    unfold ts
    rw [Fin.rev_last,NNReal.coe_sub ((hss.monotone (Fin.zero_le _)).trans ht.le),
      Real.coe_toNNReal z.2 ((NNReal.coe_nonneg b).trans hz.le)]
    linarith
  have hreal := (finiteDensity_continuousAt a _ _ c z.1 _ (brownianFirstHitElapsed_pos (n+1) ts (reversal_times_pos n ss hss _ ht) hts) hh).tendsto.comp ((((elapsed_continuous (n+1)).tendsto _).comp (tendsto_pi_nhds.mpr (fun i => tendsto_brownianReversalGridTimes_selected n ss b z.2 hz i))).prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def,ENNReal.ofReal_toReal (brownianFirstHitFinitePDF_ne_top a c _ _ _ _),
    brownianFirstHitReversedPDF,ts] using (ENNReal.continuous_ofReal.tendsto _ |>.comp hreal)

private theorem offsetPDF_continuousAt (a c : ℝ) (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (hss : StrictMono ss) (b : ℝ≥0) (hb : ss (Fin.last n) < b)
    (r : ℝ≥0) (hr : r < ss 0) (z : (Fin (n+1) → ℝ) × ℝ) (hz : (b : ℝ) ≤ z.2) :
    ContinuousAt (fun w : ℝ≥0 × ((Fin (n+1) → ℝ) × ℝ) =>
      (brownianFirstHitFinitePDF a (n+1)
        (brownianFirstHitElapsed (n+1) (fun i => (Real.toNNReal w.2.2+w.1)-ss i.rev))
        c w.2.1 w.2.2).toReal) (r,z) := by
  let v := Real.toNNReal z.2+r
  let ts : Fin (n+1) → ℝ≥0 := fun i => v-ss i.rev
  have hz0 := (NNReal.coe_nonneg b).trans hz
  have ht : ss (Fin.last n) < v := by
    apply hb.trans_le
    refine le_trans ?_ (show Real.toNNReal z.2 ≤ Real.toNNReal z.2+r from le_self_add)
    apply NNReal.coe_le_coe.mp
    rwa [Real.coe_toNNReal z.2 hz0]
  have hts := reversal_times_strictMono n ss hss v ht
  have hh : (brownianFirstHitHorizon (n+1) (brownianFirstHitElapsed (n+1) ts) : ℝ) < z.2 := by
    rw [brownianFirstHitHorizon_elapsed n ts hts.monotone]
    simp [ts, Fin.rev_last, NNReal.coe_sub ((hss.monotone (Fin.zero_le _)).trans ht.le)]
    have hv : (v : ℝ) = z.2+(r : ℝ) := by
      simp [v,NNReal.coe_add,Real.coe_toNNReal z.2 hz0]
    linarith
  exact ContinuousAt.comp' (g := fun d =>
      (brownianFirstHitFinitePDF a (n+1) d.1 d.2.1 d.2.2.1 d.2.2.2).toReal) (f := fun w : ℝ≥0 × ((Fin (n+1) → ℝ) × ℝ) =>
      (brownianFirstHitElapsed (n+1) (fun i => (Real.toNNReal w.2.2+w.1)-ss i.rev),
        (c,(w.2.1,w.2.2))))
    (finiteDensity_continuousAt a (n+1) (brownianFirstHitElapsed (n+1) ts) c z.1 z.2 (brownianFirstHitElapsed_pos (n+1) ts (reversal_times_pos n ss hss v ht) hts) hh)
    (((elapsed_continuous (n+1)).comp (by
      apply continuous_pi
      intro i
      fun_prop)).prodMk
      (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))).continuousAt

private theorem reversedPDF_mass_le_one (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0)
    (b : ℝ≥0) (hb : ss (Fin.last n) < b) :
    (∫⁻ z : (Fin (n+1) → ℝ) × ℝ in {z | (b : ℝ) < z.2},
      brownianFirstHitReversedPDF a c n ss z ∂volume.prod volume) ≤ 1 := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let μ : Measure ((Fin (n+1) → ℝ) × ℝ) :=
    (volume.prod volume).restrict {z | (b : ℝ) < z.2}
  let F : ℕ → ((Fin (n+1) → ℝ) × ℝ) → ℝ≥0∞ := fun m z =>
    brownianFirstHitFinitePDF a _
      (brownianFirstHitElapsed (n+1)
        (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2
  have hF (m : ℕ) :=
    measurable_brownianSelectedFirstHitPDF a c (n+1) _
      (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
  have hconv : ∀ᵐ z ∂μ, Tendsto (F · z) atTop (𝓝 (brownianFirstHitReversedPDF a c n ss z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_snd)] with z hz
    exact tendsto_gridPDF a c n ss hss hs0 b hb z hz
  have hmass : Tendsto (fun m => ∫⁻ z, F m z ∂μ) atTop
      (𝓝 (P {p : BrownianPath | b < firstPassageTime (driftedBrownianPath a p) c})) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hs0)] with m hm
    simpa only [mul_one,lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter] using brownianPath_firstHit_reversal_grid_lintegral P hB a c ha hc n ss hss b hb m hm
      (fun _ => 1) measurable_const
  rw [lintegral_congr_ae (hconv.mono (fun _ h => h.liminf_eq.symm))]
  refine le_trans (lintegral_liminf_le hF) ?_
  exact le_of_eq_of_le hmass.liminf_eq prob_le_one

/-- The actual lifetime-indexed observations in the forward coordinate order used by the cell law. -/
def brownianFirstHitReversedObservation (a c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => c-(p (firstPassageTime (driftedBrownianPath a p) c-ss i.rev)+
    a*((firstPassageTime (driftedBrownianPath a p) c-ss i.rev : ℝ≥0) : ℝ))),
    (firstPassageTime (driftedBrownianPath a p) c : ℝ))

private theorem measurable_reversedObservation (a c : ℝ) (n : ℕ) (ss : Fin (n+1) → ℝ≥0) :
    Measurable (brownianFirstHitReversedObservation a c n ss) := by
  have hτ : Measurable (fun p : BrownianPath => firstPassageTime (driftedBrownianPath a p) c) :=
    (measurable_firstPassageTime c).comp (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable
  refine Measurable.prodMk ?_ (NNReal.continuous_coe.measurable.comp hτ)
  apply measurable_pi_iff.mpr
  intro i
  have ht := hτ.sub (measurable_const (a := ss i.rev))
  exact measurable_const.sub (((continuous_eval.measurable).comp (measurable_id.prodMk ht)).add
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp ht)))

private theorem reversed_observation_compactTest (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0)
    (b : ℝ≥0) (hb : ss (Fin.last n) < b) (f : C_c(((Fin (n+1) → ℝ) × ℝ), ℝ≥0)) :
    (∫⁻ p in {p : BrownianPath | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)},
      (f (brownianFirstHitReversedObservation a c n ss p) : ℝ≥0∞) ∂P) =
      ∫⁻ z : (Fin (n+1) → ℝ) × ℝ in {z | (b : ℝ) < z.2},
        brownianFirstHitReversedPDF a c n ss z*(f z : ℝ≥0∞) ∂volume.prod volume := by
  classical
  have gridPDF_compact_bound :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ z ∈ (tsupport f), b < z.2 →
        (brownianFirstHitFinitePDF a (n+1)
          (brownianFirstHitElapsed (n+1)
            (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2).toReal ≤ C := by
    let ε := ss 0/2
    have hε : 0 < ε := by positivity
    let D := Icc 0 ε ×ˢ ((tsupport f) ∩ {z | b ≤ z.2})
    let F : (ℝ≥0 × ((Fin (n+1) → ℝ) × ℝ)) → ℝ := fun w =>
      (brownianFirstHitFinitePDF a _
        (brownianFirstHitElapsed _ ((Real.toNNReal w.2.2+w.1)-ss ·.rev)) c w.2.1 w.2.2).toReal
    have hF : ContinuousOn F D := by
      intro w hw
      exact (offsetPDF_continuousAt a c n ss hss b hb _ (hw.1.2.trans_lt (by
        apply NNReal.coe_lt_coe.mp
        change _/2 < _
        have h := NNReal.coe_pos.mpr hs0
        linarith)) _ hw.2.2).continuousWithinAt
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (f.hasCompactSupport.inter_right (isClosed_le continuous_const continuous_snd))).bddAbove_image hF
    refine ⟨max C 0,le_max_right _ _,?_⟩
    filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hε)] with m hm
    intro z hz hzt
    let r : ℝ≥0 := brownianLifetimeCeiling m z.2-Real.toNNReal z.2
    have hw : (r,z) ∈ D := ⟨⟨zero_le,(by
      apply (tsub_le_iff_right).mpr
      exact (brownianLifetimeCeiling_upper m _).trans (by linarith))⟩,hz,hzt.le⟩
    have hf : F (r,z) = (brownianFirstHitFinitePDF a _
        (brownianFirstHitElapsed _
          (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2).toReal := by
      dsimp [F]
      rw [add_tsub_cancel_of_le (brownianLifetimeCeiling_lower m z.2)]
      congr 3
      funext i
      simp only [brownianReversalGridTimes,brownianLifetimeGridHorizon_selected b m _ hzt]
    exact hf.symm ▸ (hC (mem_image_of_mem F hw)).trans (le_max_left _ _)
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A : Set BrownianPath := {p | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}
  let μ : Measure ((Fin (n+1) → ℝ) × ℝ) :=
    (volume.prod volume).restrict {z | b < z.2}
  let G : ℕ → BrownianPath → (Fin (n+1) → ℝ) × ℝ := fun m =>
    brownianSelectedFirstHitObservation a c _ (brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
  let F : ℕ → ((Fin (n+1) → ℝ) × ℝ) → ℝ≥0∞ := fun m z =>
    brownianFirstHitFinitePDF a _
      (brownianFirstHitElapsed (n+1)
        (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2
  have hG (m : ℕ) := measurable_brownianSelectedFirstHitObservation a c (n+1)
    (brownianLifetimeCellIndex m) (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
  have hF (m : ℕ) := measurable_brownianSelectedFirstHitPDF a c (n+1)
    (brownianLifetimeCellIndex m) (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
  have hH := ENNReal.continuous_coe.comp f.continuous
  obtain ⟨M,hM⟩ := (f.hasCompactSupport.isCompact_range f.continuous).bddAbove
  have hMz (z) := hM (mem_range_self z)
  have hleft : Tendsto (fun m => ∫⁻ p in A, (f (G m p) : ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ p in A, (f (brownianFirstHitReversedObservation a c n ss p) : ℝ≥0∞) ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => (M : ℝ≥0∞))
    · fun_prop
    · intro m
      exact ae_of_all _ (fun p => ENNReal.coe_le_coe.mpr (hMz (G m p)))
    · rw [lintegral_const]
      finiteness
    · filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
      (NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime c).comp
        (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable)))] with p hp
      exact (hH.tendsto _).comp (tendsto_brownianSelectedFirstHitObservation_grid a c n ss b p hp)
  obtain ⟨C,hC,hbound⟩ := gridPDF_compact_bound
  let B :=
    (tsupport f).indicator (fun _ => ENNReal.ofReal C*M)
  have hμA : MeasurableSet {z : (Fin (n+1) → ℝ) × ℝ | b < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hright : Tendsto (fun m => ∫⁻ z, F m z*f z ∂μ) atTop
      (𝓝 (∫⁻ z, brownianFirstHitReversedPDF a c n ss z*f z ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence B
    · exact Eventually.of_forall (fun m => (hF m).mul hH.measurable)
    · filter_upwards [hbound] with m hm
      filter_upwards [ae_restrict_mem hμA] with z hz
      by_cases hk : z ∈ tsupport f
      · rw [show B z = ENNReal.ofReal C*(M : ℝ≥0∞) from Set.indicator_of_mem hk _]
        refine mul_le_mul' ?_ (ENNReal.coe_le_coe.mpr (hMz z))
        have hne : F m z ≠ ∞ := brownianFirstHitFinitePDF_ne_top a c _ _ _ _
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal (hm z hk hz)
      · rw [image_eq_zero_of_notMem_tsupport hk,ENNReal.coe_zero,mul_zero]
        exact zero_le
    · rw [lintegral_indicator f.hasCompactSupport.measurableSet,setLIntegral_const]
      apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
      exact ne_top_of_le_ne_top f.hasCompactSupport.measure_lt_top.ne (Measure.restrict_apply_le _ _)
    · filter_upwards [ae_restrict_mem hμA] with z hz
      exact ENNReal.Tendsto.mul_const (tendsto_gridPDF a c n ss hss hs0 b hb z hz) (Or.inr ENNReal.coe_ne_top)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hs0)] with m hm
  exact (brownianPath_firstHit_reversal_grid_lintegral P hB a c ha hc n ss hss b hb m hm
    _ hH.measurable).symm

/-- Actual random-lifetime reversed samples have the killed/hitting density obtained from the source ceiling-cell calculation. -/
theorem brownianPath_firstHit_reversed_observation_density_map_localized (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0)
    (b : ℝ≥0) (hb : ss (Fin.last n) < b) :
    (P.restrict {p : BrownianPath | b < firstPassageTime (driftedBrownianPath a p) c}).map
      (brownianFirstHitReversedObservation a c n ss) =
      ((volume.prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | (b : ℝ) < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have := isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top
    (reversedPDF_mass_le_one P hB a c ha hc n ss hss hs0 b hb))
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have he := reversed_observation_compactTest P hB a c ha hc n ss hss hs0 b hb f
  have hH : Measurable (fun z => (f z : ℝ≥0∞)) := (ENNReal.continuous_coe.comp f.continuous).measurable
  rw [← lintegral_map hH
      (measurable_reversedObservation a c n ss)] at he
  have hden := lintegral_withDensity_eq_lintegral_mul
    ((volume.prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | (b : ℝ) < z.2})
    (measurable_brownianFirstHitReversedPDF a c n ss) hH
  simp only [Pi.mul_apply] at hden
  rw [← hden] at he
  have hl : Integrable (fun z => (f z : ℝ))
      ((P.restrict {p : BrownianPath | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}).map
        (brownianFirstHitReversedObservation a c n ss)) :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left f.hasCompactSupport (show ((0 : ℝ≥0) : ℝ) = 0 from rfl))
  have hr : Integrable (fun z => (f z : ℝ))
      (((volume.prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | b < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss)) :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left f.hasCompactSupport (show ((0 : ℝ≥0) : ℝ) = 0 from rfl))
  rw [lintegral_coe_eq_integral _ hl,lintegral_coe_eq_integral _ hr] at he
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun z => (f z).coe_nonneg)) (integral_nonneg (fun z => (f z).coe_nonneg))).mp he

/-- Exhausting the lifetime cutoffs gives the exact reversed observation/lifetime density on its full source domain. -/
theorem brownianPath_firstHit_reversed_observation_density_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0) :
    (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath a p) c}).map
      (brownianFirstHitReversedObservation a c n ss) =
      ((volume.prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | ss (Fin.last n) < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss) := by
  let b : ℕ → ℝ≥0 := fun m => ss (Fin.last n)+(brownianDyadicMesh m)⁻¹
  let A : ℝ≥0 → Set ((Fin (n+1) → ℝ) × ℝ) := fun u => {z | u < z.2}
  have hA (u : ℝ≥0) : MeasurableSet (A u) := measurableSet_lt measurable_const measurable_snd
  have hb (m : ℕ) : ss (Fin.last n) < b m := by
    apply lt_add_of_pos_right
    apply inv_pos.mpr
    unfold brownianDyadicMesh
    positivity
  have htend : Tendsto (fun m => (b m : ℝ)) atTop (𝓝 (ss (Fin.last n))) := by
    simpa only [b,Function.comp_def,NNReal.coe_add,NNReal.coe_zero,add_zero,NNReal.coe_inv] using
      (tendsto_const_nhds).add ((NNReal.continuous_coe.tendsto 0).comp tendsto_brownianLifetimeMesh_zero)
  have hobs := measurable_reversedObservation a c n ss
  have he : (P.map (brownianFirstHitReversedObservation a c n ss)).restrict (A (ss (Fin.last n))) =
      ((volume.prod volume).withDensity (brownianFirstHitReversedPDF a c n ss)).restrict (A (ss (Fin.last n))) := by
    rw [← show (⋃ m, A (b m)) = A (ss (Fin.last n)) by
      ext z
      constructor
      · intro hz
        obtain ⟨m,hm⟩ := mem_iUnion.mp hz
        exact (NNReal.coe_lt_coe.mpr (hb m)).trans hm
      · intro hz
        obtain ⟨m,hm⟩ := (htend.eventually (Iio_mem_nhds hz)).exists
        exact mem_iUnion.mpr ⟨m,hm⟩,
      Measure.restrict_iUnion_congr]
    intro m
    rw [Measure.restrict_map hobs (hA _),restrict_withDensity (hA (b m))]
    exact brownianPath_firstHit_reversed_observation_density_map_localized P hB a c ha hc n ss hss hs0 _ (hb m)
  rw [Measure.restrict_map hobs (hA _),restrict_withDensity (hA (ss (Fin.last n)))] at he
  assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-!
# Harmonic cancellation in the first-hit reversal density

Transposing each killed transition and telescoping the Doob harmonic factors gives
exactly the conditioned entrance density with its final last-exit boundary factor.
-/

private theorem harmonic_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- Appending an observation multiplies an entrance FDD by the final transition. -/
theorem conditionedPositiveFDDDensity_ofFn_snoc (ν : ℝ) (n : ℕ)
    (ts xs : Fin (n+1) → ℝ) (t x : ℝ) :
    conditionedPositiveFDDDensity ν (List.ofFn ts ++ [t]) (List.ofFn xs ++ [x]) =
      conditionedPositiveFDDDensity ν (List.ofFn ts) (List.ofFn xs) *
        conditionedPositiveTransitionDensity ν (t-ts (Fin.last n)) (xs (Fin.last n)) x := by
  simp
  rw [conditionedPositiveFDDDensity_append_split ν (ts 0) (xs 0)
    (List.ofFn fun i : Fin n => ts i.succ) (List.ofFn fun i : Fin n => xs i.succ)
    [t] [x] (by simp)]
  simp [conditionedPositiveLastTime_ofFn_tail, conditionedPositiveLastState_ofFn_tail, conditionedPositiveTimeChainDensity, mul_one]

/-- The finite killed/hitting density equals the entrance chain in reversed order, including
the last-exit boundary factor. All observation coordinates are kept. -/
theorem brownianFirstHitFinitePDF_reverse_cancel
    (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c) (n : ℕ)
    (ds : Fin (n+1) → ℝ≥0) (hds : ∀ i, 0 < ds i)
    (xs : Fin (n+1) → ℝ) (hxs : ∀ i, 0 < xs i)
    (t : ℝ) (ht : brownianFirstHitHorizon (n+1) ds < t) :
    brownianFirstHitFinitePDF ν (n+1) ds c xs t =
      ENNReal.ofReal (conditionedPositiveFDDDensity ν
        (List.ofFn fun i => t-brownianFirstHitTimes (n+1) ds i.rev)
        (List.ofFn (xs ·.rev)) *
        conditionedPositiveTransitionDensity ν (ds 0) (xs 0) c * ν / conditionedH ν c) := by
  induction n generalizing c t with
  | zero =>
    have ht' : 0 < t-ds 0 := by
      simpa [brownianFirstHitHorizon, add_zero] using sub_pos.mpr ht
    have hH := (harmonic_pos hν (hxs 0)).ne'
    have hC := (harmonic_pos hν hc).ne'
    simp only [brownianFirstHitFinitePDF, List.ofFn_succ, List.ofFn_zero,
      Fin.rev_zero, Fin.last_zero, brownianFirstHitTimes, Fin.cons_zero,
      conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity, mul_one]
    rw [brownianKilledTransitionPDF_transpose,
      conditionedPositiveTransitionDensity_eq_killed ν hν _ (hds 0) _ c (hxs 0),
      conditionedPositiveEntranceDensity_eq_firstHit ν _ _ hν ht' (hxs 0),
      ← ENNReal.ofReal_mul (brownianKilledTransitionPDF_nonneg ν _ (hds 0).ne' _ _)]
    congr 1
    field_simp
  | succ n ih =>
    have ht' : brownianFirstHitHorizon _ (Fin.tail ds) < t-ds 0 := by
      change ((ds 0 + brownianFirstHitHorizon _ (Fin.tail ds) : ℝ≥0) : ℝ) < t at ht
      rw [NNReal.coe_add] at ht
      linarith
    have ih' := ih (xs 0) (hxs 0) (Fin.tail ds) (hds ·.succ)
      (Fin.tail xs) (hxs ·.succ) (t-ds 0) ht'
    let ts : Fin (n+1) → ℝ := fun i =>
      (t-ds 0)-brownianFirstHitTimes _ (Fin.tail ds) i.rev
    let ys : Fin (n+1) → ℝ := (xs ·.rev.succ)
    have htimes :
        (List.ofFn fun i => t-brownianFirstHitTimes _ ds i.rev) =
          List.ofFn ts ++ [t-(ds 0 : ℝ)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      congr 1
      · congr 1
        funext i
        simp only [Fin.rev_castSucc, brownianFirstHitTimes, Fin.cons_succ, NNReal.coe_add, ts]
        ring
      · simp [Fin.rev_last, brownianFirstHitTimes, Fin.cons_zero]
    have hvalues : List.ofFn (xs ·.rev) =
        List.ofFn ys ++ [xs 0] := by
      simp only [List.ofFn_succ', List.concat_eq_append, Fin.rev_castSucc, Fin.rev_last, ys]
    have hlast : ys (Fin.last n) = xs 1 := by simp [ys]
    rw [brownianFirstHitFinitePDF, ih', brownianKilledTransitionPDF_transpose,
      ← ENNReal.ofReal_mul (brownianKilledTransitionPDF_nonneg ν _ (hds 0).ne' _ _), htimes,
      hvalues, conditionedPositiveFDDDensity_ofFn_snoc, show (t-ds 0)-ts (Fin.last n) = ds 1 by
      simp only [ts, Fin.rev_last, brownianFirstHitTimes, Fin.cons_zero, Fin.tail]
      ring_nf
      rfl,
      hlast]
    change ENNReal.ofReal (_ * (conditionedPositiveFDDDensity ν (List.ofFn ts) (List.ofFn ys) *
      conditionedPositiveTransitionDensity ν (ds 1) (xs 1) (xs 0) * ν / conditionedH ν (xs 0))) = _
    rw [conditionedPositiveTransitionDensity_eq_killed ν hν (ds 0) (hds 0) (xs 0) c (hxs 0)]
    congr 1
    have hH := (harmonic_pos hν (hxs 0)).ne'
    have hC := (harmonic_pos hν hc).ne'
    field_simp

/-- An entrance FDD has no mass density at a nonpositive observation coordinate. -/
theorem conditionedPositiveFDDDensity_ofFn_of_state_le_zero
    (ν : ℝ) (n : ℕ) (ts xs : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : xs i ≤ 0) :
    conditionedPositiveFDDDensity ν (List.ofFn ts) (List.ofFn xs) = 0 := by
  induction n with
  | zero =>
    simp [List.ofFn_succ, conditionedPositiveFDDDensity,
      conditionedPositiveEntranceDensity, not_lt.mpr (by rwa [Fin.eq_zero i] at hi)]
  | succ n ih =>
    rw [List.ofFn_succ', List.ofFn_succ' (f := xs), List.concat_eq_append, List.concat_eq_append,
      conditionedPositiveFDDDensity_ofFn_snoc]
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hlast
      simp only [conditionedPositiveTransitionDensity, not_lt.mpr hlast, and_false,
        ite_false, mul_zero]
    · intro hj
      rw [ih (ts ·.castSucc) (xs ·.castSucc) j hj, zero_mul]

/-- The literal lifetime-indexed reversal PDF is the entrance FDD times the last-exit
boundary density, including the zero density outside the positive orthant. -/
theorem brownianFirstHitReversedPDF_eq_lastExitDensity
    (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0)
    (z : (Fin (n+1) → ℝ) × ℝ) (hz : ss (Fin.last n) < z.2) :
    brownianFirstHitReversedPDF ν c n ss z =
      ENNReal.ofReal (conditionedPositiveFDDDensity ν
        (List.ofFn fun i => ss i) (List.ofFn (z.1 ·.rev)) *
        conditionedPositiveTransitionDensity ν (z.2-ss (Fin.last n))
          (z.1 0) c * ν / conditionedH ν c) := by
  classical
  let ts : Fin (n+1) → ℝ≥0 := (Real.toNNReal z.2-ss ·.rev)
  have hz0 := (NNReal.coe_nonneg _).trans hz.le
  have hv : ss (Fin.last n) < Real.toNNReal z.2 := by
    apply NNReal.coe_lt_coe.mp
    rwa [Real.coe_toNNReal _ hz0]
  have hle (i : Fin (n+1)) :=
    (hss.monotone (Fin.le_last i)).trans hv.le
  have hts : StrictMono ts := by
    intro i j hij
    exact tsub_lt_tsub_left_of_le (hle i.rev) (hss (Fin.rev_lt_rev.mpr hij))
  have hts0 (i : Fin (n+1)) :=
    tsub_pos_iff_lt.mpr ((hss.monotone (Fin.le_last i.rev)).trans_lt hv)
  by_cases hpos : ∀ i, 0 < z.1 i
  · rw [brownianFirstHitReversedPDF,
      brownianFirstHitFinitePDF_reverse_cancel ν c hν hc n _ (brownianFirstHitElapsed_pos _ ts hts0 hts) _ hpos _ (by
        simp only [brownianFirstHitHorizon_elapsed n ts hts.monotone, ts, Fin.rev_last,
          NNReal.coe_sub (hle 0), Real.coe_toNNReal _ hz0]
        have hs := hs0
        linarith),
      brownianFirstHitTimes_elapsed n ts hts.monotone]
    conv_lhs => rhs; lhs; lhs; lhs; arg 2; rhs; ext i; simp only [ts, Fin.rev_rev, NNReal.coe_sub (hle i), Real.coe_toNNReal _ hz0]; ring
    simp only [brownianFirstHitElapsed, Fin.cons_zero, ts, Fin.rev_zero,
      NNReal.coe_sub (hle _), Real.coe_toNNReal _ hz0]
  · obtain ⟨i, hi⟩ := not_forall.mp hpos
    have hi' := not_lt.mp hi
    rw [brownianFirstHitReversedPDF,
      brownianFirstHitFinitePDF_of_state_le_zero ν c _ _ _ _ i hi',
      conditionedPositiveFDDDensity_ofFn_of_state_le_zero ν n _ _ i.rev (by simpa using hi')]
    simp

/-!
# Williams disintegration on bounded continuous finite cylinders

Integrating the exact source thin-band identity over its lower edge gives an
average over a unit interval below the actual maximum. This is the integral
version of the source maximum mesh: on each original path every averaged lower
edge tends to its maximum, its first-hit prefix tends to the pre-maximum
segment, and its full future tends to the post path. The maximum is positive
almost surely, so the lower-edge positivity cutoff eventually disappears. A
common bounded test dominates on the probability product with the unit
interval, making this convergence literal dominated convergence without
additional level-regularity hypotheses.

The exact band formula factors the average into its harmonic band ratio, the
positive-drift first-hit level integral, and the actual conditioned future
test. Their limits are the rate factor 2ν, the same level integral, and the
entrance-cylinder test. The exponential maximum reference law absorbs the rate
factor. This proves the full source factorization on bounded continuous prefix
tests and finite future cylinders.
-/

private theorem affine_lintegral (M ε : ℝ) (hε : 0 < ε) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ m, H m) = ENNReal.ofReal ε*(∫⁻ u, H (M-ε*u)) := by
  have hS : Measurable (fun m => H (M+m)) := hH.comp (measurable_const.add measurable_id)
  refine Eq.trans (lintegral_add_left_eq_self H M).symm ?_
  trans ENNReal.ofReal |(-ε)| *(∫⁻ u, H (M+(-ε)*u))
  · conv_lhs => rw [← Real.smul_map_volume_mul_left (a := -ε) (neg_ne_zero.mpr hε.ne')]
    have hm : Measurable (-ε*·) := measurable_const.mul measurable_id
    rw [lintegral_smul_measure,lintegral_map hS hm]
    rfl
  simp [abs_neg,abs_of_pos hε,neg_mul,← sub_eq_add_neg]

private theorem affine_band_iff (M ε u : ℝ) (hε : 0 < ε) :
    (0 < M-ε*u ∧ M-ε*u ≤ M ∧ M < (M-ε*u)+ε) ↔
      (u ∈ Ico 0 1 ∧ 0 < M-ε*u) := by
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    refine ⟨⟨?_,?_⟩,hp⟩ <;> nlinarith only [hε,hlo,hhi]
  · rintro ⟨⟨hu0,hu1⟩,hp⟩
    refine ⟨hp,?_,?_⟩ <;> nlinarith only [hε,hu0,hu1]

private theorem harmonic_band_ratio_limit (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun ε => conditionedH ν ε/ε) (𝓝[>] 0) (𝓝 (2*ν)) := by
  have hd : HasDerivAt (conditionedH ν) (2*ν) 0 := by
    have harg := ((hasDerivAt_id 0).const_mul (-2*ν)).exp
    simp only [id_eq,mul_zero,Real.exp_zero,mul_one,one_mul] at harg
    convert (hasDerivAt_const 0 1).sub harg using 1
    · funext x
      simp [conditionedH,ite_eq_right hν.ne',Pi.sub_apply]
    · ring
  have hh := hd.tendsto_slope_zero_right
  simp only [zero_add,smul_eq_mul] at hh
  simp only [conditionedH,ite_eq_right hν.ne',mul_zero,Real.exp_zero,sub_self,sub_zero] at hh
  convert hh using 1
  funext t
  simp only [conditionedH,ite_eq_right hν.ne',div_eq_mul_inv]
  ring

def brownianFirstHitFuture (ν m : ℝ) (p : BrownianPath) : BrownianPath :=
  driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p)

def brownianWilliamsLevelTest (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞)
    (z : ℝ × BrownianPath) : ℝ≥0∞ :=
  F (z.1,positiveDriftFirstHitSegment (-ν) z.1 z.2)*G (brownianFirstHitFuture ν z.1 z.2)

private theorem measurable_levelTest (ν : ℝ) (F : ℝ × StoppedBrownianPath → ℝ≥0∞)
    (G : BrownianPath → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G) :
    Measurable (brownianWilliamsLevelTest ν F G) :=
  (hF.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint _))).mul
    (hG.comp (by
        exact continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk
          (continuous_brownianShiftPath.measurable.comp ((measurable_firstPassageTime_joint.comp (measurable_fst.prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_snd)))).prodMk measurable_snd)))))

def brownianWilliamsBandTest (ν ε : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞) :
    ℝ × BrownianPath → ℝ≥0∞ :=
  {z | 0 < z.1 ∧ z.1 ≤ driftedBrownianMaximum ν z.2 ∧
    driftedBrownianMaximum ν z.2 < z.1+ε}.indicator (brownianWilliamsLevelTest ν F G)

/-- The positive lower-edge test averaged immediately below the actual maximum. -/
def brownianWilliamsAverageTest (ν ε : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞) :
    ℝ × BrownianPath → ℝ≥0∞ :=
  {z | 0 < driftedBrownianMaximum ν z.2-ε*z.1}.indicator
    (fun z => brownianWilliamsLevelTest ν F G (driftedBrownianMaximum ν z.2-ε*z.1,z.2))

private theorem aemeasurable_averageTest (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν) (ε : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (μ : Measure ℝ) :
    AEMeasurable (brownianWilliamsAverageTest ν ε F G) (μ.prod P) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm := (aemeasurable_driftedBrownianMaximum P hB ν hν).comp_snd (μ := μ)
  have hl : AEMeasurable (fun z => driftedBrownianMaximum ν z.2-ε*z.1) (μ.prod P) :=
    hm.sub (measurable_const.mul measurable_fst).aemeasurable
  exact ((measurable_levelTest ν F G hF hG).comp_aemeasurable
    (hl.prodMk measurable_snd.aemeasurable)).indicator₀
      (nullMeasurableSet_lt aemeasurable_const hl)

private theorem band_affine_path (ν ε : ℝ) (hε : 0 < ε)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (p : BrownianPath) :
    (∫⁻ m, brownianWilliamsBandTest ν ε F G (m,p)) =
      ENNReal.ofReal ε*(∫⁻ u in Ico 0 1, brownianWilliamsAverageTest ν ε F G (u,p)) := by
  have ht : Measurable (fun m => brownianWilliamsLevelTest ν F G (m,p)) :=
    (measurable_levelTest ν F G hF hG).comp (measurable_id.prodMk measurable_const)
  have hplus : Measurable (·+ε) := measurable_id.add measurable_const
  have hs : MeasurableSet {m : ℝ | 0 < m ∧ m ≤ driftedBrownianMaximum ν p ∧
      driftedBrownianMaximum ν p < m+ε} :=
    (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_lt measurable_const hplus))
  have hh : Measurable (fun m => brownianWilliamsBandTest ν ε F G (m,p)) := ht.indicator hs
  rw [affine_lintegral (driftedBrownianMaximum ν p) ε hε _ hh]
  congr 1
  rw [← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro u
  simp only [brownianWilliamsBandTest,brownianWilliamsAverageTest,Set.indicator_apply,
    Set.mem_ofPred_eq,affine_band_iff _ _ _ hε]
  grind

private theorem average_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν ε : ℝ) (hν : 0 < ν) (hε : 0 < ε)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ u in Ico 0 1, ∫⁻ p, brownianWilliamsAverageTest ν ε F G (u,p) ∂P) =
      (ENNReal.ofReal ε)⁻¹*ENNReal.ofReal (conditionedH ν ε)*
        (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε)*
          (∫⁻ m in Ioi 0, ENNReal.ofReal (Real.exp (-2*ν*m))*
            ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have he : (∫⁻ m, ∫⁻ p, brownianWilliamsBandTest ν ε F G (m,p) ∂P) =
      ENNReal.ofReal ε*(∫⁻ u in Ico 0 1, ∫⁻ p, brownianWilliamsAverageTest ν ε F G (u,p) ∂P) := by
    have aemeasurable_bandTest : AEMeasurable (brownianWilliamsBandTest ν ε F G) (volume.prod P) := by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      have hm := (aemeasurable_driftedBrownianMaximum P hB ν hν).comp_snd (μ := (volume : Measure ℝ))
      exact (measurable_levelTest ν F G hF hG).aemeasurable.indicator₀
        ((nullMeasurableSet_lt aemeasurable_const measurable_fst.aemeasurable).inter
          ((nullMeasurableSet_le measurable_fst.aemeasurable hm).inter
            (nullMeasurableSet_lt hm (measurable_fst.add measurable_const).aemeasurable)))
    rw [lintegral_lintegral_swap (f := fun m p => brownianWilliamsBandTest ν ε F G (m,p)) (aemeasurable_bandTest)]
    simp_rw [band_affine_path ν ε hε F G hF hG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_lintegral_swap (f := fun u p => brownianWilliamsAverageTest ν ε F G (u,p)) (aemeasurable_averageTest P hB ν hν ε F G hF hG (volume.restrict (Ico (0 : ℝ) 1)))]
  conv at he => lhs; equals ENNReal.ofReal (conditionedH ν ε)*(∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε)*
    (∫⁻ m in Ioi 0, ENNReal.ofReal (Real.exp (-2*ν*m))*
      ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P) =>
    classical
    let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
    let K : ℝ → ℝ≥0∞ := fun m => ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P
    have hK : Measurable K :=
      (hF.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right'
    have hExp : Measurable (fun m => ENNReal.ofReal (Real.exp (-2*ν*m))) := by fun_prop
    have hv : Measurable (fun m => ENNReal.ofReal (Real.exp (-2*ν*m))*K m) := hExp.mul hK
    have he (m : ℝ) : (∫⁻ p, brownianWilliamsBandTest ν ε F G (m,p) ∂P) =
        (Ioi 0).indicator (fun m => ENNReal.ofReal (conditionedH ν ε)*
          (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε)*
            (ENNReal.ofReal (Real.exp (-2*ν*m))*K m)) m := by
      by_cases hm : 0 < m
      · have hM := aemeasurable_driftedBrownianMaximum P hB ν hν
        have hs : NullMeasurableSet {p | m ≤ driftedBrownianMaximum ν p ∧
            driftedBrownianMaximum ν p < m+ε} P :=
          (nullMeasurableSet_le aemeasurable_const hM).inter (nullMeasurableSet_lt hM aemeasurable_const)
        have hb : (fun p => brownianWilliamsBandTest ν ε F G (m,p)) =
            {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m+ε}.indicator
              (fun p => F (m,positiveDriftFirstHitSegment (-ν) m p)*G (brownianFirstHitFuture ν m p)) := by
          funext p
          simp only [brownianWilliamsBandTest,brownianWilliamsLevelTest,Set.indicator_apply,
            Set.mem_ofPred_eq,hm,true_and]
        simp only [hb, lintegral_indicator₀ hs, brownianFirstHitFuture]
        rw [brownianPath_williams_thinBand_lintegral P hB ν m ε hν hm hε
          (fun z => F (m,z)) (hF.comp (measurable_const.prodMk measurable_id)) G hG,
            Set.indicator_of_mem (show m ∈ Ioi (0 : ℝ) from hm)]
        ring
      · simp only [brownianWilliamsBandTest,Set.indicator_apply,Set.mem_ofPred_eq,hm,false_and,
          ite_false,lintegral_zero,Set.mem_Ioi]
    simp_rw [he]
    rw [lintegral_indicator measurableSet_Ioi,lintegral_const_mul _ hv]
  trans (ENNReal.ofReal ε)⁻¹*(ENNReal.ofReal ε*
    (∫⁻ u in Ico 0 1, ∫⁻ p, brownianWilliamsAverageTest ν ε F G (u,p) ∂P))
  · rw [← mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top,one_mul]
  rw [← he]; ring

/-- The complete actual thin-band average converges to the maximum split. -/
theorem brownianPath_williams_bandAverage_limit (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν)
    (xs : ℕ → ℝ) (hxs : ∀ k, 0 < xs k) (hxlim : Tendsto xs atTop (𝓝 0))
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Continuous F)
    (G : BrownianPath → ℝ≥0∞) (hG : Continuous G)
    (KF KG : ℝ≥0∞) (hKF : KF ≠ ∞) (hKG : KG ≠ ∞)
    (hFb : ∀ z, F z ≤ KF) (hGb : ∀ q, G q ≤ KG) :
    Tendsto (fun k => ∫⁻ u in Ico 0 1, ∫⁻ p,
      brownianWilliamsAverageTest ν (xs k) F G (u,p) ∂P) atTop
        (𝓝 (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*
          G (brownianPostMaximumPath ν p) ∂P)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let μ : Measure ℝ := volume.restrict (Ico 0 1)
  have hμ : μ univ = 1 := by
    rw [Measure.restrict_apply_univ,Real.volume_Ico]
    norm_num
  let T : BrownianPath → ℝ≥0∞ := fun p =>
    F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*G (brownianPostMaximumPath ν p)
  have hT : AEMeasurable T P :=
    (hF.measurable.comp_aemeasurable ((aemeasurable_driftedBrownianMaximum P hB ν hν).prodMk
      (aemeasurable_brownianPreMaximumSegment P hB ν hν))).mul
        (hG.measurable.comp_aemeasurable (aemeasurable_brownianPostMaximumPath P hB ν hν))
  have hbound (k : ℕ) : ∀ z : ℝ × BrownianPath, brownianWilliamsAverageTest ν (xs k) F G z ≤ KF*KG := by
    intro z
    by_cases hz : 0 < driftedBrownianMaximum ν z.2-xs k*z.1
    · simpa only [brownianWilliamsAverageTest,Set.indicator_apply,Set.mem_ofPred_eq,hz,ite_true,
        brownianWilliamsLevelTest] using mul_le_mul' (hFb _) (hGb _)
    · simp only [brownianWilliamsAverageTest,Set.indicator_apply,Set.mem_ofPred_eq,hz,ite_false]
      exact bot_le
  have hconv : ∀ᵐ z ∂μ.prod P, Tendsto
      (fun k => brownianWilliamsAverageTest ν (xs k) F G z) atTop (𝓝 (T z.2)) := by
    have maximum_positive_ae : ∀ᵐ p ∂P, 0 < driftedBrownianMaximum ν p := by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      have hm := aemeasurable_driftedBrownianMaximum P hB ν hν
      apply (ae_iff_measure_eq (nullMeasurableSet_lt aemeasurable_const hm)).mpr
      rw [measure_univ]
      erw [← Measure.map_apply_of_aemeasurable hm measurableSet_Ioi,
        brownianPath_globalMaximum_Ioi P hB ν 0 hν le_rfl]
      simp
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico),
      Measure.quasiMeasurePreserving_snd.ae (maximum_positive_ae),
      Measure.quasiMeasurePreserving_snd.ae (brownianPath_firstHitSegment_tendsto_preMaximum_ae P hB ν hν),
      Measure.quasiMeasurePreserving_snd.ae (brownianPath_firstHitFuture_tendsto_postMaximum_ae P hB ν hν)]
        with z hu hM hpre hpost
    let cs : ℕ → ℝ := (driftedBrownianMaximum ν z.2-xs ·*z.1)
    have hcs (k : ℕ) : cs k ≤ driftedBrownianMaximum ν z.2 :=
      sub_le_self _ (mul_nonneg (hxs k).le hu.1)
    have hclim : Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν z.2)) := by
      simpa using tendsto_const_nhds.sub (hxlim.mul_const z.1)
    have hA := hF.continuousAt.tendsto.comp (hclim.prodMk_nhds (hpre cs hcs hclim))
    have hB' := hG.continuousAt.tendsto.comp (hpost cs hcs hclim)
    have hh := ENNReal.Tendsto.mul hA (Or.inr (ne_top_of_le_ne_top hKG (hGb _)))
      hB' (Or.inr (ne_top_of_le_ne_top hKF (hFb _)))
    apply hh.congr'
    filter_upwards [hclim.eventually (Ioi_mem_nhds hM)] with k hk
    simp only [brownianWilliamsAverageTest,Set.indicator_apply,Set.mem_ofPred_eq,cs] at hk ⊢
    rw [ite_eq_left hk]
    rfl
  have hd := tendsto_lintegral_of_dominated_convergence' _
    (fun k => aemeasurable_averageTest P hB ν hν _ F G hF.measurable hG.measurable μ)
    (fun k => ae_of_all _ (hbound k)) (by
      rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, hμ, measure_univ, one_mul,
        mul_one]
      exact ENNReal.mul_ne_top hKF hKG) hconv
  have hout (k : ℕ) :=
    lintegral_prod _ (aemeasurable_averageTest P hB ν hν (xs k) F G hF.measurable hG.measurable μ)
  have htout : (∫⁻ z, T z.2 ∂μ.prod P) = ∫⁻ p, T p ∂P := by
    simp [lintegral_prod_symm _ hT.comp_snd, lintegral_const, hμ, mul_one]
  simpa [hout,htout] using hd

/-- The source factorization holds for bounded continuous prefix and finite future tests. -/
theorem brownianPath_williams_continuous_cylinder_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Continuous F)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i)
    (φ : (Fin n → ℝ) → ℝ≥0∞) (hφ : Continuous φ)
    (KF KG : ℝ≥0∞) (hKF : KF ≠ ∞) (hKG : KG ≠ ∞)
    (hFb : ∀ z, F z ≤ KF) (hGb : ∀ ys, φ ys ≤ KG) :
    (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*
        φ (fun i => brownianPostMaximumPath ν p (brownianFirstHitTimes n ds i)) ∂P) =
      (∫⁻ m, ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν)*
        (∫⁻ q, φ (fun i => q (brownianFirstHitTimes n ds i)) ∂Q) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hQ.2.1
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let K : ℝ → ℝ≥0∞ := fun m => ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P
  have hK : Measurable K :=
    (hF.measurable.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right'
  have hKbound (m : ℝ) : K m ≤ KF := by
    refine le_of_le_of_eq (lintegral_mono (fun p => hFb _)) ?_
    simp
  let L : ℝ≥0∞ := ∫⁻ m in Ioi 0, ENNReal.ofReal (Real.exp (-2*ν*m))*K m
  have href : (∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) = ENNReal.ofReal (2*ν)*L :=
    by
    rw [brownianMaximumReferenceLaw,lintegral_withDensity_eq_lintegral_mul _ (by
      have hm : Measurable (fun m => 2*ν*Real.exp (-2*ν*m)) := by fun_prop
      exact (hm.ite (measurableSet_lt measurable_const measurable_id) measurable_const).ennreal_ofReal) hK]
    change (∫⁻ m, ENNReal.ofReal (if 0 < m then 2*ν*Real.exp (-2*ν*m) else 0)*K m) = _
    conv_lhs => arg 2; equals (Ioi 0).indicator (fun m => ENNReal.ofReal (2*ν)*(ENNReal.ofReal (Real.exp (-2*ν*m))*K m)) =>
      funext m
      by_cases hm : 0 < m
      · rw [ite_eq_left hm,ENNReal.ofReal_mul (by positivity),
          Set.indicator_of_mem (show m ∈ Ioi (0 : ℝ) from hm)]
        ring
      · simp only [hm,ite_false,ENNReal.ofReal_zero,zero_mul,
          Set.indicator_of_notMem (show m ∉ Ioi 0 from hm)]
    rw [lintegral_indicator measurableSet_Ioi]
    rw [lintegral_const_mul _ (by fun_prop)]
  have htwo : ENNReal.ofReal (2*ν) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hL : L ≠ ∞ := by
    have hrf : (∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) ≠ ∞ :=
      ne_top_of_le_ne_top hKF ((lintegral_mono hKbound).trans_eq (by simp))
    have he : L = (ENNReal.ofReal (2*ν))⁻¹*(∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) := by
      rw [href,← mul_assoc,ENNReal.inv_mul_cancel htwo ENNReal.ofReal_ne_top,one_mul]
    exact he ▸ ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr htwo) hrf
  let G : BrownianPath → ℝ≥0∞ := fun q => φ (fun i => q (brownianFirstHitTimes n ds i))
  have hG : Continuous G := hφ.comp (continuous_pi (fun i => continuous_eval_const _))
  let xs : ℕ → ℝ := fun k => 1/(k+1)
  have hxs (k : ℕ) : 0 < xs k := one_div_pos.mpr (by positivity)
  have hxlim : Tendsto xs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft := brownianPath_williams_bandAverage_limit P hB ν hν xs hxs hxlim F hF G hG
    KF KG hKF hKG hFb (fun q => hGb _)
  have hJ := brownianBelowConditionedLaw_tendsto_entrance_cylinder P hB ν hν Q hQ xs hxs hxlim
    n ds hds φ hφ KG hKG hGb
  have hJfin : (∫⁻ q, G q ∂Q) ≠ ∞ := ne_top_of_le_ne_top hKG
    ((lintegral_mono (fun q => hGb _)).trans_eq (by simp))
  have hwithin : Tendsto xs atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hxlim,Filter.Eventually.of_forall hxs⟩
  have hr : Tendsto (fun k => (ENNReal.ofReal (xs k))⁻¹*ENNReal.ofReal (conditionedH ν (xs k)))
      atTop (𝓝 (ENNReal.ofReal (2*ν))) := by
    have hh := ENNReal.tendsto_ofReal ((harmonic_band_ratio_limit ν hν).comp hwithin)
    convert hh using 1
    funext k
    dsimp only [Function.comp_def]
    rw [ENNReal.ofReal_div_of_pos (hxs k),div_eq_mul_inv,mul_comm]
  have hright := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul hr (Or.inr hJfin) hJ (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hL)
  have he (k : ℕ) := average_integral P hB ν _ hν (hxs k) F G hF.measurable hG.measurable
  have hh := tendsto_nhds_unique hleft (by simpa only [he] using hright)
  refine Eq.trans hh ?_
  rw [href]; ring

end DOZZ.Proofs
