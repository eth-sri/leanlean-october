/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Barrier.ZeroDrift
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-!
# Measurable lifetime-marked Brownian paths

The first-passage infimum is zero when its hitting set is empty. Its full
measurability therefore differs from the stopping-time property proved for capped
hits. Compact crossing tests give joint measurability in the level and path while
preserving that convention exactly.

Last exits are treated through compact level-distance tests and countable horizon
exhaustion. The conditional supremum also has value zero for an unbounded hit set;
the proof handles this case explicitly and makes no stopping-time claim.

Stopping, reversing, translating and recentering act on the literal path carriers.
Their measurability supplies both reversal measurability conjuncts and the
level-dependent first-hit kernel in Williams' statement. This module does not
assert either path-law identity.
-/

/-- The compact crossing event is jointly measurable in its level and continuous path. -/
theorem measurableSet_brownianPath_joint_crossing (T : ℝ≥0) :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u ≤ T, z.1 ≤ z.2 u} := by
  have he : {z : ℝ × BrownianPath | ∃ u ≤ T, z.1 ≤ z.2 u} =
      {z | z.1 ≤ ⨆ u : Iic T, z.2 u} := by
    ext z
    constructor
    · rintro ⟨u,hu,h⟩
      exact h.trans (le_ciSup (brownianPath_Iic_bddAbove _ T) ⟨u,hu⟩)
    · intro h
      obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained z.2 T
      grind
  exact he ▸ measurableSet_le measurable_fst (((measurable_brownianPath_runningMaximum T).mono
    ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T) le_rfl).comp measurable_snd)

/-- Ever reaching an upper level is a countable union of compact crossing tests. -/
theorem brownianPath_joint_hit_eq_iUnion :
    {z : ℝ × BrownianPath | ∃ u : ℝ≥0, z.1 ≤ z.2 u} =
      ⋃ n : ℕ, {z | ∃ u ≤ (n : ℝ≥0), z.1 ≤ z.2 u} := by
  ext z
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (u : ℝ)
    exact ⟨n,u,by exact_mod_cast hn,hu⟩
  · grind

/-- Ever reaching an upper level is jointly measurable in that level and the entire path. -/
theorem measurableSet_brownianPath_joint_hit :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u : ℝ≥0, z.1 ≤ z.2 u} := by
  exact brownianPath_joint_hit_eq_iUnion ▸ MeasurableSet.iUnion (fun n => measurableSet_brownianPath_joint_crossing n)

/-- A nonempty upper hitting set contains the literal first-passage time. -/
theorem firstPassageTime_mem (p : BrownianPath) (c : ℝ)
    (h : ∃ u : ℝ≥0, c ≤ p u) : c ≤ p (firstPassageTime p c) := by
  exact (isClosed_le continuous_const p.continuous).csInf_mem h (OrderBot.bddBelow _)

/-- The infimum convention adds the no-hit event to every finite sublevel. -/
theorem firstPassageTime_le_iff (p : BrownianPath) (c : ℝ) (s : ℝ≥0) :
    firstPassageTime p c ≤ s ↔ (¬∃ u : ℝ≥0, c ≤ p u) ∨ ∃ u ≤ s, c ≤ p u := by
  by_cases hh : ∃ u : ℝ≥0, c ≤ p u
  · constructor
    · intro hs
      exact Or.inr ⟨_,hs,firstPassageTime_mem p c hh⟩
    · rintro (hn | ⟨u,hu,hcu⟩)
      · exact (hn hh).elim
      · exact (csInf_le (s := {u : ℝ≥0 | c ≤ p u}) (OrderBot.bddBelow _) hcu).trans hu
  · rw [firstPassageTime]
    conv_lhs => lhs; rhs; equals ∅ =>
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hh ⟨u,hu⟩
    rw [NNReal.sInf_empty]
    exact ⟨fun _ => Or.inl hh,fun _ => zero_le⟩

/-- The literal first-passage time is jointly measurable, including its no-hit value zero. -/
theorem measurable_firstPassageTime_joint :
    Measurable (fun z : ℝ × BrownianPath => firstPassageTime z.2 z.1) := by
  apply measurable_of_Iic
  intro s
  have he : (fun z => firstPassageTime z.2 z.1) ⁻¹' Iic s =
      {z : ℝ × BrownianPath | ∃ u : ℝ≥0, z.1 ≤ z.2 u}ᶜ ∪
        {z : ℝ × BrownianPath | ∃ u ≤ s, z.1 ≤ z.2 u} := by
    ext z
    simp only [mem_preimage,mem_Iic,firstPassageTime_le_iff,mem_union,mem_compl_iff,mem_ofPred_eq]
  exact he ▸ measurableSet_brownianPath_joint_hit.compl.union
    (measurableSet_brownianPath_joint_crossing s)

/-- A fixed-level first-passage time is measurable for the full continuous-path sigma algebra. -/
theorem measurable_firstPassageTime (c : ℝ) : Measurable (firstPassageTime · c) :=
  measurable_firstPassageTime_joint.comp (measurable_const.prodMk measurable_id)

/-- Stop and hold is jointly continuous in its lifetime and input continuous path. -/
theorem continuous_stopBrownianPath :
    Continuous (fun z : ℝ≥0 × BrownianPath => stopBrownianPath z.2 z.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ≥0 × BrownianPath) × ℝ≥0 => z.1.2 _)
  fun_prop

/-- The drift definition `DOZZ.driftedBrownianPath` used in the marked paths is the same literal
translation already constructed. -/
theorem driftedBrownianPath_eq (ν : ℝ) (p : BrownianPath) :
    driftedBrownianPath ν p = brownianDriftPath ν p := by
  rfl

/-- The drift map `DOZZ.driftedBrownianPath` is jointly continuous. -/
theorem continuous_driftedBrownianPath :
    Continuous (fun z : ℝ × BrownianPath => driftedBrownianPath z.1 z.2) := continuous_brownianDriftPath

/-- The positive-drift first-hit segment is jointly measurable in its level and actual input path. -/
theorem measurable_positiveDriftFirstHitSegment_joint (ν : ℝ) :
    Measurable (fun z : ℝ × BrownianPath => positiveDriftFirstHitSegment ν z.1 z.2) := by
  let U : ℝ × BrownianPath → BrownianPath := (driftedBrownianPath ν ·.2)
  have hmU : Measurable U := continuous_driftedBrownianPath.measurable.comp
    (measurable_const.prodMk measurable_snd)
  have hmτ := measurable_firstPassageTime_joint.comp (measurable_fst.prodMk hmU)
  exact hmτ.prodMk (continuous_stopBrownianPath.measurable.comp (hmτ.prodMk hmU))

/-- Every positive-drift first-hit segment is measurable without a finiteness premise. -/
theorem measurable_positiveDriftFirstHitSegment (ν c : ℝ) :
    Measurable (positiveDriftFirstHitSegment ν c) :=
  (measurable_positiveDriftFirstHitSegment_joint ν).comp (measurable_const.prodMk measurable_id)

/-- Lifetime reversal and recentering are jointly continuous on the actual path carriers. -/
theorem continuous_brownianPath_reverse_recenter :
    Continuous (fun z : (ℝ≥0 × ℝ) × BrownianPath =>
      (⟨fun t => z.2 (z.1.1-min t z.1.1)-z.1.2,by fun_prop⟩ : BrownianPath)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ((ℝ≥0 × ℝ) × BrownianPath) × ℝ≥0 =>
    z.1.2 (z.1.1.1-min z.2 z.1.1.1)-z.1.1.2)
  fun_prop

/-- The reversed positive first-hit segment has its literal lifetime-marked measurable law. -/
theorem measurable_reversedPositiveFirstHitSegment (ν c : ℝ) :
    Measurable (reversedPositiveFirstHitSegment ν c) := by
  have hmU : Measurable (driftedBrownianPath ν) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  have hmτ := (measurable_firstPassageTime c).comp hmU
  exact hmτ.prodMk (continuous_brownianPath_reverse_recenter.measurable.comp
    ((hmτ.prodMk measurable_const).prodMk hmU))
/-- Translation without recentering is continuous on the whole continuous-path carrier. -/
def brownianTranslatePath (s : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p (s+t),p.continuous.comp (continuous_const.add continuous_id)⟩

/-- Joint continuity of literal future evaluation without recentering. -/
theorem continuous_brownianTranslatePath :
    Continuous (fun z : ℝ≥0 × BrownianPath => brownianTranslatePath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ≥0 × BrownianPath) × ℝ≥0 => z.1.2 _)
  fun_prop

/-- A level-distance test encoded as a literal continuous path. -/
def brownianLevelDistancePath (c : ℝ) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => -|p t+c|,(p.continuous.add continuous_const).abs.neg⟩

/-- Level-distance encoding is jointly continuous in the level and path. -/
theorem continuous_brownianLevelDistancePath :
    Continuous (fun z : ℝ × BrownianPath => brownianLevelDistancePath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × BrownianPath) × ℝ≥0 => -|z.1.2 z.2+z.1.1|)
  fun_prop

/-- A compact level hit is the zero maximum of the negative level-distance test. -/
theorem brownianPath_compact_levelHit_iff (p : BrownianPath) (c : ℝ) (s T : ℝ≥0) :
    (∃ u ∈ Icc s (s+T), p u = -c) ↔
      (⨆ u : Iic T, brownianLevelDistancePath c (brownianTranslatePath s p) u) = 0 := by
  let q := brownianLevelDistancePath c (brownianTranslatePath s p)
  have hnonpos : (⨆ u : Iic T, q u) ≤ 0 := ciSup_le (fun u => neg_nonpos.mpr (abs_nonneg _))
  constructor
  · rintro ⟨u,hu,hpu⟩
    have hut : u-s ≤ T := (tsub_le_iff_right).mpr (by grind)
    have hqu : q (u-s) = 0 := by
      change -|p (s+(u-s))+c| = 0
      rw [add_tsub_cancel_of_le hu.1,hpu,neg_add_cancel,abs_zero,neg_zero]
    apply le_antisymm hnonpos
    exact hqu.symm ▸ le_ciSup (brownianPath_Iic_bddAbove q T) ⟨u-s,hut⟩
  · intro hM
    obtain ⟨u,hu⟩ := brownianPath_runningMaximum_attained q T
    refine ⟨s+u.1,⟨le_add_of_nonneg_right zero_le,add_le_add (show s ≤ s from le_rfl) u.2⟩,?_⟩
    have he := hu.symm.trans hM
    change -|p (s+u.1)+c| = 0 at he
    grind

/-- Existence of a level hit on a fixed compact interval is jointly measurable in the level and path. -/
theorem measurableSet_brownianPath_compact_levelHit (s T : ℝ≥0) :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u ∈ Icc s (s+T), z.2 u = -z.1} := by
  conv => rhs; equals {z | (⨆ u : Iic T, brownianLevelDistancePath z.1 (brownianTranslatePath s z.2) u) = 0} =>
    ext z
    exact brownianPath_compact_levelHit_iff _ _ s T
  exact measurableSet_eq_fun (((measurable_brownianPath_runningMaximum T).mono
    ((brownianRawFiltration _ ContinuousMap.measurable_eval).le T) le_rfl).comp (continuous_brownianLevelDistancePath.measurable.comp (measurable_fst.prodMk (continuous_brownianTranslatePath.measurable.comp (measurable_const.prodMk measurable_snd))))) measurable_const
/-- Visits strictly after a deterministic time are exhausted by countably many compact interval tests. -/
theorem brownianPath_levelHit_after_eq_iUnion (s : ℝ≥0) :
    {z : ℝ × BrownianPath | ∃ u : ℝ≥0, s < u ∧ z.2 u = -z.1} =
      ⋃ j : ℕ, ⋃ n : ℕ, {z | ∃ u ∈ Icc (s+1/(j+1))
        (s+1/(j+1)+n), z.2 u = -z.1} := by
  ext z
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · rintro ⟨u,hu,hp⟩
    have hgap : 0 < (u : ℝ)-s := sub_pos.mpr (by exact_mod_cast hu)
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hgap
    let ε : ℝ≥0 := 1/(j+1)
    have hε := hj
    obtain ⟨n,hn⟩ := exists_nat_ge (u : ℝ)
    have hun : u ≤ n := by exact_mod_cast hn
    refine ⟨j,n,u,⟨?_,hun.trans (le_add_of_nonneg_left zero_le)⟩,hp⟩
    exact_mod_cast by linarith
  · rintro ⟨j,n,u,hu,hp⟩
    have hε : (0 : ℝ≥0) < 1/(j+1) := by positivity
    grind

/-- Future level visits are measurable, without treating a last exit as a stopping time. -/
theorem measurableSet_brownianPath_levelHit_after (s : ℝ≥0) :
    MeasurableSet {z : ℝ × BrownianPath | ∃ u : ℝ≥0, s < u ∧ z.2 u = -z.1} := by
  rw [brownianPath_levelHit_after_eq_iUnion]
  exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun n =>
    measurableSet_brownianPath_compact_levelHit _ n))

/-- Boundedness of the full level-hit set is a countable exhaustion property. -/
theorem brownianPath_levelHits_bddAbove_iff (p : BrownianPath) (c : ℝ) :
    BddAbove {u : ℝ≥0 | p u = -c} ↔
      ∃ n : ℕ, ¬∃ u : ℝ≥0, n < u ∧ p u = -c := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (b : ℝ)
    refine ⟨n,?_⟩
    rintro ⟨u,hu,hpu⟩
    exact ((hb hpu).trans (by exact_mod_cast hn)).not_gt hu
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    intro u hpu
    exact le_of_not_gt (hn ⟨u,·,hpu⟩)

/-- Boundedness of level-hit times is jointly measurable in the level and actual continuous path. -/
theorem measurableSet_brownianPath_levelHits_bddAbove :
    MeasurableSet {z : ℝ × BrownianPath | BddAbove {u : ℝ≥0 | z.2 u = -z.1}} := by
  have he : {z : ℝ × BrownianPath | BddAbove {u : ℝ≥0 | z.2 u = -z.1}} =
      ⋃ n : ℕ, {z : ℝ × BrownianPath | ∃ u : ℝ≥0, n < u ∧ z.2 u = -z.1}ᶜ := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion,mem_compl_iff,brownianPath_levelHits_bddAbove_iff]
  exact he ▸ MeasurableSet.iUnion (fun n => (measurableSet_brownianPath_levelHit_after n).compl)

/-- For a bounded level-hit set the literal last exit is at most `s` exactly when no visit follows `s`. -/
theorem negativeLastExitTime_le_iff_of_bddAbove (p : BrownianPath) (c : ℝ)
    (hb : BddAbove {u : ℝ≥0 | p u = -c}) (s : ℝ≥0) :
    negativeLastExitTime p c ≤ s ↔ ¬∃ u : ℝ≥0, s < u ∧ p u = -c := by
  constructor
  · intro hs
    rintro ⟨u,hu,hpu⟩
    exact ((le_csSup hb hpu).trans hs).not_gt hu
  · intro hn
    by_cases hh : ({u : ℝ≥0 | p u = -c}).Nonempty
    · exact csSup_le hh (fun u hpu => le_of_not_gt (hn ⟨u,·,hpu⟩))
    · rw [negativeLastExitTime,Set.not_nonempty_iff_eq_empty.mp hh,csSup_empty]
      exact zero_le

/-- The full last-exit convention is measurable, including its value for an unbounded hit set. -/
theorem measurable_negativeLastExitTime_joint :
    Measurable (fun z : ℝ × BrownianPath => negativeLastExitTime z.2 z.1) := by
  apply measurable_of_Iic
  intro s
  have he : (fun z => negativeLastExitTime z.2 z.1) ⁻¹' Iic s =
      {z : ℝ × BrownianPath | BddAbove {u : ℝ≥0 | z.2 u = -z.1}}ᶜ ∪
      {z : ℝ × BrownianPath | ∃ u : ℝ≥0, s < u ∧ z.2 u = -z.1}ᶜ := by
    ext z
    simp only [mem_preimage,mem_Iic,mem_union,mem_compl_iff,mem_ofPred_eq]
    by_cases hb : BddAbove {u : ℝ≥0 | z.2 u = -z.1}
    · simp only [hb,not_true_eq_false,false_or]
      exact negativeLastExitTime_le_iff_of_bddAbove _ _ hb s
    · have hzero : negativeLastExitTime z.2 z.1 = 0 := by
        rw [negativeLastExitTime,csSup_of_not_bddAbove hb,csSup_empty]
        rfl
      simp [hzero,zero_le,hb,not_false_eq_true,true_or]
  exact he ▸ measurableSet_brownianPath_levelHits_bddAbove.compl.union
    (measurableSet_brownianPath_levelHit_after s).compl

/-- Every literal conditioned last-exit segment is measurable on the actual path carrier. -/
theorem measurable_negativeConditionedLastExitSegment (c : ℝ) :
    Measurable (negativeConditionedLastExitSegment c) := by
  have hmτ :=
    measurable_negativeLastExitTime_joint.comp ((measurable_const (a := c)).prodMk measurable_id)
  exact hmτ.prodMk (continuous_stopBrownianPath.measurable.comp (hmτ.prodMk measurable_id))
/-- Once a hit occurs before the cap, the capped and uncapped first-passage times are literally
equal. -/
theorem firstPassageTime_eq_capped_of_hit (p : BrownianPath) (c : ℝ) (T : ℝ≥0)
    (h : ∃ u ≤ T, c ≤ p u) : firstPassageTime p c = cappedBrownianFirstPassage c T p := by
  obtain ⟨u,hu,hcu⟩ := h
  have hτT := (csInf_le (s := {u : ℝ≥0 | c ≤ p u}) (OrderBot.bddBelow _) hcu).trans hu
  apply le_antisymm
  · rcases cappedBrownianFirstPassage_mem c T p with hv | he
    · exact csInf_le (OrderBot.bddBelow _) hv.2
    · rw [he]
      exact hτT
  · exact csInf_le
      (OrderBot.bddBelow _) (Or.inl ⟨hτT,firstPassageTime_mem p c ⟨u,hcu⟩⟩)

/-- The literal lifetime-marked first-hit kernel is measurable for every nonnegative measurable test. -/
theorem measurable_positiveFirstHit_kernel (P : Measure BrownianPath) [SFinite P]
    (ν : ℝ) (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun m => ∫⁻ u, F (m,u) ∂P.map (positiveDriftFirstHitSegment ν m)) := by
  convert (hF.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right' (ν := P) using 1
  funext m
  exact lintegral_map (hF.comp (measurable_const.prodMk measurable_id))
    (measurable_positiveDriftFirstHitSegment ν m)

/-- The exact measurability conjunct of Williams' kernel identity follows on the maximum reference
law. -/
theorem aemeasurable_positiveFirstHit_kernel (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F) :
    AEMeasurable (fun m => ∫⁻ u, F (m,u) ∂P.map (positiveDriftFirstHitSegment ν m))
      (brownianMaximumReferenceLaw ν) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (measurable_positiveFirstHit_kernel P ν F hF).aemeasurable

/-!
# Recovering stopped-path cylinders from preterminal marked laws

The lifetime is retained in every finite observation law. Letting a positive observation time
decrease to zero recovers the full lifetime marginal. A finite path cylinder then splits at
its largest observation: before the lifetime it is given by the marked law; at or after the
lifetime its terminal value is fixed, and that observation can be removed.
-/

/-- Positive-coordinate observations of a stopped path, with the real lifetime mark. -/
def stoppedPreterminalObservation (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (z : StoppedBrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => -(z.2 (ss i))), (z.1 : ℝ))

theorem measurable_stoppedPreterminalObservation (n : ℕ) (ss : Fin (n+1) → ℝ≥0) :
    Measurable (stoppedPreterminalObservation n ss) :=
  (measurable_pi_iff.mpr fun _ =>
    ((ContinuousMap.measurable_eval _).comp measurable_snd).neg).prodMk
      (NNReal.continuous_coe.measurable.comp measurable_fst)

/-- Equality of every nonempty positive-time observation law retained before its lifetime. -/
def SameStoppedPreterminalLaws (μ η : Measure StoppedBrownianPath) : Prop :=
  ∀ (n : ℕ) (ss : Fin (n+1) → ℝ≥0), StrictMono ss → 0 < ss 0 →
    (μ.restrict {z | ss (Fin.last n) < z.1}).map (stoppedPreterminalObservation n ss) =
    (η.restrict {z | ss (Fin.last n) < z.1}).map (stoppedPreterminalObservation n ss)

/-- A finite stopped-path cylinder with a lifetime event. -/
def stoppedPathCylinder (U : Set ℝ) (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ) :
    Set StoppedBrownianPath := {z | (z.1 : ℝ) ∈ U ∧ ∀ t ∈ I, -(z.2 t) ∈ S t}

/-- Positive lifetimes and the preterminal marked laws determine the whole lifetime marginal. -/
theorem SameStoppedPreterminalLaws.lifetime_event_eq
    {μ η : Measure StoppedBrownianPath} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (h : SameStoppedPreterminalLaws μ η)
    (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1)
    (U : Set ℝ) (hU : MeasurableSet U) :
    μ {z | (z.1 : ℝ) ∈ U} = η {z | (z.1 : ℝ) ∈ U} := by
  have hcut (s : ℝ≥0) (hs : 0 < s) :
      μ {z | (z.1 : ℝ) ∈ U ∧ s < z.1} = η {z | (z.1 : ℝ) ∈ U ∧ s < z.1} := by
    have he := congrArg (fun M : Measure ((Fin 1 → ℝ) × ℝ) => M (univ ×ˢ U))
      (h 0 (fun _ => s) (by intro i j hij; exfalso; omega) hs)
    rw [Measure.map_apply (measurable_stoppedPreterminalObservation _ _) (MeasurableSet.univ.prod hU),
      Measure.map_apply (measurable_stoppedPreterminalObservation _ _) (MeasurableSet.univ.prod hU),
      Measure.restrict_apply ((MeasurableSet.univ.prod hU).preimage
        (measurable_stoppedPreterminalObservation _ _)),
      Measure.restrict_apply ((MeasurableSet.univ.prod hU).preimage
        (measurable_stoppedPreterminalObservation _ _))] at he
    have hevent : stoppedPreterminalObservation 0 (fun _ => s) ⁻¹' (univ ×ˢ U) ∩
        {z : StoppedBrownianPath | s < z.1} = {z | z.1 ∈ U ∧ s < z.1} := by
      ext z
      simp [stoppedPreterminalObservation]
    simpa only [Fin.last_zero, hevent] using he
  let E : ℕ → Set StoppedBrownianPath := fun n =>
    {z | (z.1 : ℝ) ∈ U ∧ 1/(n+1) < z.1}
  have hmono : Monotone E := by
    intro i j hij z hz
    refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hunion (M : Measure StoppedBrownianPath) (hpos : ∀ᵐ z ∂M, 0 < z.1) :
      (⋃ n, E n) =ᵐ[M] {z | (z.1 : ℝ) ∈ U} := by
    filter_upwards [hpos] with z hz
    apply propext
    constructor
    · intro hmem
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      exact hn.1
    · intro hzU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
      exact mem_iUnion.mpr ⟨n, hzU, hn⟩
  have heq (n : ℕ) : μ (E n) = η (E n) := hcut _ (by positivity)
  have hl := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hr := tendsto_measure_iUnion_atTop (μ := η) hmono
  rw [measure_congr (hunion μ hμpos)] at hl
  rw [measure_congr (hunion η hηpos)] at hr
  apply tendsto_nhds_unique hl
  convert hr using 1
  funext n
  exact heq n

/-- A positive-time cylinder retained before its largest observation is determined by the
corresponding marked observation law. -/
theorem SameStoppedPreterminalLaws.preterminal_cylinder_eq
    {μ η : Measure StoppedBrownianPath} (h : SameStoppedPreterminalLaws μ η)
    (U : Set ℝ) (hU : MeasurableSet U) (I : Finset ℝ≥0) (hI : I.Nonempty)
    (hpos : ∀ t ∈ I, 0 < t) (S : ℝ≥0 → Set ℝ) (hS : ∀ t, MeasurableSet (S t)) :
    μ (stoppedPathCylinder U I S ∩ {z | I.max' hI < z.1}) =
      η (stoppedPathCylinder U I S ∩ {z | I.max' hI < z.1}) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, I.card = n+1 := by
    exact ⟨I.card-1, by have := Finset.card_pos.mpr hI; omega⟩
  let e := I.orderIsoOfFin hn
  let ss : Fin (n+1) → ℝ≥0 := fun i => (e i).val
  let A : Set (Fin (n+1) → ℝ) := {x | ∀ i, x i ∈ S (ss i)}
  have hA : MeasurableSet A := by
    have heq : A = ⋂ i, {x | x i ∈ S (ss i)} := by ext x; simp [A]
    exact heq ▸ MeasurableSet.iInter fun i => (hS (ss i)).preimage (measurable_pi_apply i)
  have he := congrArg (· (A ×ˢ U))
    (h n ss e.strictMono (hpos _ (e 0).property))
  rw [Measure.map_apply (measurable_stoppedPreterminalObservation _ _) (hA.prod hU),
    Measure.map_apply (measurable_stoppedPreterminalObservation _ _) (hA.prod hU),
    Measure.restrict_apply ((hA.prod hU).preimage (measurable_stoppedPreterminalObservation _ _)),
    Measure.restrict_apply ((hA.prod hU).preimage (measurable_stoppedPreterminalObservation _ _)), show ss (Fin.last n) = I.max' hI by
    apply le_antisymm
    · exact Finset.le_max' I _ (e (Fin.last n)).property
    · obtain ⟨i, hi⟩ := e.surjective ⟨I.max' hI, Finset.max'_mem I hI⟩
      have hi' : ss i = I.max' hI := congrArg Subtype.val hi
      exact hi'.symm ▸ e.monotone (Fin.le_last i)] at he
  have hpre : stoppedPreterminalObservation n ss ⁻¹' (A ×ˢ U) = stoppedPathCylinder U I S := by
    ext z
    simp only [mem_preimage, mem_prod, stoppedPreterminalObservation, A,
      stoppedPathCylinder, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hu⟩
      refine ⟨hu, ?_⟩
      intro t ht
      obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
      have hi' : ss i = t := congrArg Subtype.val hi
      simpa [hi'] using hx i
    · grind
  rwa [hpre] at he

/-- The preterminal laws, positive lifetimes, and the fixed terminal value determine all
finite cylinders at positive observation times, including observations after the lifetime. -/
theorem SameStoppedPreterminalLaws.positive_cylinder_eq
    {μ η : Measure StoppedBrownianPath} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (h : SameStoppedPreterminalLaws μ η)
    (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1)
    (c : ℝ) (hμend : ∀ᵐ z ∂μ, ∀ t, z.1 ≤ t → -z.2 t = c)
    (hηend : ∀ᵐ z ∂η, ∀ t, z.1 ≤ t → -z.2 t = c)
    (U : Set ℝ) (hU : MeasurableSet U) (I : Finset ℝ≥0)
    (hpos : ∀ t ∈ I, 0 < t) (S : ℝ≥0 → Set ℝ) (hS : ∀ t, MeasurableSet (S t)) :
    μ (stoppedPathCylinder U I S) = η (stoppedPathCylinder U I S) := by
  classical
  induction I using Finset.strongInductionOn generalizing U with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · let t := I.max' hI
      let J := I.erase t
      have htI := Finset.max'_mem I hI
      let E := stoppedPathCylinder U I S
      let F := {z : StoppedBrownianPath | z.1 ≤ t}
      /- Every finite lifetime-marked path cylinder is measurable. -/
      have hE : MeasurableSet (stoppedPathCylinder U I S) := by
        have heq : stoppedPathCylinder U I S =
            {z : StoppedBrownianPath | (z.1 : ℝ) ∈ U} ∩
              ⋂ t : {t : ℝ≥0 // t ∈ I}, {z : StoppedBrownianPath | -z.2 t.val ∈ S t.val} := by
          ext z
          simp [stoppedPathCylinder]
        exact heq ▸ (hU.preimage (NNReal.continuous_coe.measurable.comp measurable_fst)).inter
          (MeasurableSet.iInter fun t => (hS t.val).preimage
            ((ContinuousMap.measurable_eval t.val).comp measurable_snd).neg)
      have hF : MeasurableSet F := measurableSet_le measurable_fst measurable_const
      have hdisj : Disjoint (E ∩ {z : StoppedBrownianPath | t < z.1}) (E ∩ F) := by
        apply Set.disjoint_left.mpr
        intro z hz hz'
        exact (not_lt_of_ge hz'.2) hz.2
      have hpost : μ (E ∩ F) = η (E ∩ F) := by
        by_cases hc : c ∈ S t
        · have hevent (M : Measure StoppedBrownianPath)
              (hend : ∀ᵐ z ∂M, ∀ r, z.1 ≤ r → -z.2 r = c) :
              (E ∩ F) =ᵐ[M] stoppedPathCylinder (U ∩ Iic t) J S := by
            filter_upwards [hend] with z hz
            apply propext
            simp only [E, F, stoppedPathCylinder, mem_inter_iff, mem_ofPred_eq, mem_Iic,
              NNReal.coe_le_coe]
            constructor
            · grind
            · grind
          rw [measure_congr (hevent μ hμend), measure_congr (hevent η hηend)]
          exact ih J (Finset.erase_ssubset htI) (U ∩ Iic t) (hU.inter measurableSet_Iic) (fun r hr => hpos r (Finset.mem_of_mem_erase hr))
        · have hzero (M : Measure StoppedBrownianPath)
              (hend : ∀ᵐ z ∂M, ∀ r, z.1 ≤ r → -z.2 r = c) : M (E ∩ F) = 0 := by
            apply measure_eq_zero_iff_ae_notMem.mpr
            filter_upwards [hend] with z hz
            intro hzE
            have hx := hzE.1.2 t htI
            rw [hz t hzE.2] at hx
            exact hc hx
          rw [hzero μ hμend, hzero η hηend]
      change μ E = η E
      rw [show E = (E ∩ {z : StoppedBrownianPath | t < z.1}) ∪ (E ∩ F) by
        ext z
        exact ⟨fun hz => (lt_or_ge t _).elim (Or.inl ⟨hz, ·⟩)
          (Or.inr ⟨hz, ·⟩), (·.elim And.left And.left)⟩,
        measure_union hdisj (hE.inter hF), measure_union hdisj (hE.inter hF),
        h.preterminal_cylinder_eq U hU I hI hpos S hS, hpost]
    · have hIempty := Finset.not_nonempty_iff_eq_empty.mp hI
      subst I
      simpa [stoppedPathCylinder] using h.lifetime_event_eq hμpos hηpos U hU

/-!
# Uniqueness of stopped continuous path laws

The finite preterminal marked laws, the initial value, and the terminal value determine the
whole stopped-path measure. Finite evaluation cylinders generate the process sigma algebra,
and the continuous-path measurable structure is the pullback of that process structure.
-/

/-- Adding the almost-sure initial value recovers cylinders at arbitrary nonnegative times. -/
theorem SameStoppedPreterminalLaws.cylinder_eq
    {μ η : Measure StoppedBrownianPath} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (h : SameStoppedPreterminalLaws μ η)
    (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1)
    (hμzero : ∀ᵐ z ∂μ, -z.2 0 = 0) (hηzero : ∀ᵐ z ∂η, -z.2 0 = 0)
    (c : ℝ) (hμend : ∀ᵐ z ∂μ, ∀ t, z.1 ≤ t → -z.2 t = c)
    (hηend : ∀ᵐ z ∂η, ∀ t, z.1 ≤ t → -z.2 t = c)
    (U : Set ℝ) (hU : MeasurableSet U) (I : Finset ℝ≥0)
    (S : ℝ≥0 → Set ℝ) (hS : ∀ t, MeasurableSet (S t)) :
    μ (stoppedPathCylinder U I S) = η (stoppedPathCylinder U I S) := by
  classical
  let J := I.erase 0
  by_cases h0 : 0 ∈ I
  · by_cases hval : 0 ∈ S 0
    · have hevent (M : Measure StoppedBrownianPath) (hz : ∀ᵐ z ∂M, -z.2 0 = 0) :
          stoppedPathCylinder U I S =ᵐ[M] stoppedPathCylinder U J S := by
        filter_upwards [hz] with z hzero
        apply propext
        simp only [stoppedPathCylinder, mem_ofPred_eq]
        constructor
        · grind
        · grind
      rw [measure_congr (hevent μ hμzero), measure_congr (hevent η hηzero)]
      exact h.positive_cylinder_eq hμpos hηpos c hμend hηend U hU J (fun t ht =>
        pos_iff_ne_zero.mpr (Finset.mem_erase.mp ht).1) S hS
    · have hzero (M : Measure StoppedBrownianPath) (hz : ∀ᵐ z ∂M, -z.2 0 = 0) :
          M (stoppedPathCylinder U I S) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hz] with z hz
        intro hmem
        have hv := hmem.2 0 h0
        rw [hz] at hv
        exact hval hv
      rw [hzero μ hμzero, hzero η hηzero]
  · exact h.positive_cylinder_eq hμpos hηpos c hμend hηend U hU I
      (fun t ht => pos_iff_ne_zero.mpr (by grind)) S hS

/-- The complete stopped continuous path measure is determined by the actual preterminal
marked laws, its positive lifetime, its initial value, and its fixed terminal value. -/
theorem SameStoppedPreterminalLaws.measure_eq
    {μ η : Measure StoppedBrownianPath} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (h : SameStoppedPreterminalLaws μ η)
    (hμpos : ∀ᵐ z ∂μ, 0 < z.1) (hηpos : ∀ᵐ z ∂η, 0 < z.1)
    (hμzero : ∀ᵐ z ∂μ, -z.2 0 = 0) (hηzero : ∀ᵐ z ∂η, -z.2 0 = 0)
    (c : ℝ) (hμend : ∀ᵐ z ∂μ, ∀ t, z.1 ≤ t → -z.2 t = c)
    (hηend : ∀ᵐ z ∂η, ∀ t, z.1 ≤ t → -z.2 t = c) : μ = η := by
  classical
  let f : StoppedBrownianPath → ℝ × (ℝ≥0 → ℝ) := fun z =>
    (z.1, fun t => -z.2 t)
  have hf : Measurable f := (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun t => ((ContinuousMap.measurable_eval t).comp measurable_snd).neg)
  have hprocess : μ.map f = η.map f := by
    apply Measure.ext_prod
    intro U V hU hV
    have hslice (M : Measure StoppedBrownianPath) (W : Set (ℝ≥0 → ℝ)) (hW : MeasurableSet W) :
        (((M.map f).restrict (U ×ˢ univ)).map Prod.snd) W =
          M (f ⁻¹' (U ×ˢ W)) := by
      rw [Measure.map_apply measurable_snd hW,
        Measure.restrict_apply (hW.preimage measurable_snd)]
      conv_lhs => arg 2; equals U ×ˢ W =>
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, and_comm]
      rw [Measure.map_apply hf (hU.prod hW)]
    have heq : ((μ.map f).restrict (U ×ˢ univ)).map Prod.snd = ((η.map f).restrict (U ×ˢ univ)).map Prod.snd := by
      apply ext_of_generate_finite
        _
        generateFrom_squareCylinders.symm
        (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
      · rintro W ⟨I, S, hS, rfl⟩
        have hmS : ∀ t, MeasurableSet (S t) := by simpa using hS
        have hmW : MeasurableSet ((I : Set ℝ≥0).pi S) :=
          MeasurableSet.pi (Finset.countable_toSet _) (fun t _ => hmS t)
        rw [hslice _ _ hmW, hslice _ _ hmW]
        have hpre : f ⁻¹' (U ×ˢ (I : Set ℝ≥0).pi S) = stoppedPathCylinder U I S := by
          ext z
          simp [f, stoppedPathCylinder, Set.mem_pi]
        exact h.cylinder_eq hμpos hηpos hμzero hηzero c hμend hηend U hU I S hmS
      · rw [hslice _ univ MeasurableSet.univ, hslice _ univ MeasurableSet.univ]
        have hpre : f ⁻¹' (U ×ˢ univ) = {z : StoppedBrownianPath | (z.1 : ℝ) ∈ U} := by
          ext z
          simp [f]
        exact hpre ▸ h.lifetime_event_eq hμpos hηpos U hU
    have hh := congrArg (· V) heq
    rw [Measure.map_apply hf (hU.prod hV), Measure.map_apply hf (hU.prod hV)]
    rwa [hslice, hslice _ V hV] at hh
  apply Measure.ext_prod
  intro A B hA hB
  let U := Real.toNNReal ⁻¹' A
  have hU := hA.preimage measurable_real_toNNReal
  obtain ⟨W, hW, hBW⟩ := brownianPath_measurableSpace_eq_comap.le B hB
  let V : Set (ℝ≥0 → ℝ) := (fun g t => -g t) ⁻¹' W
  have hV : MeasurableSet V := hW.preimage
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply t).neg)
  have hpre : f ⁻¹' (U ×ˢ V) = A ×ˢ B := by
    rw [← hBW]
    ext z
    simp only [mem_preimage, mem_prod, f, U, V, Real.toNNReal_coe, neg_neg]
  have heq := congrArg (· (U ×ˢ V)) hprocess
  rwa [Measure.map_apply hf (hU.prod hV), Measure.map_apply hf (hU.prod hV), hpre] at heq

/-!
# Uniqueness of lifetime-marked measures above a deterministic cutoff

Open-closed lifetime intervals strictly beyond the final observation determine the measure
on that domain. Pullback to the open interval avoids adding any boundary-atom assumption.
-/

/-- Intervals with both endpoints above a cutoff determine finite measures supported above it. -/
theorem measure_eq_of_Ioc_above (μ η : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (s : ℝ) (hμ : ∀ᵐ t ∂μ, s < t) (hη : ∀ᵐ t ∂η, s < t)
    (h : ∀ a b : ℝ, s < a → a < b → μ (Ioc a b) = η (Ioc a b)) : μ = η := by
  let e : Ioi s → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hsub : μ.comap e = η.comap e := by
    apply Measure.ext_of_Ioc' _ _ (fun _ _ _ => measure_ne_top _ _)
    intro a b hab
    rw [Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ measurableSet_Ioc,
      Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ measurableSet_Ioc]
    have himage : e '' Ioc a b = Ioc (a : ℝ) b := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro ht
        exact ⟨⟨t, a.property.trans ht.1⟩, ht, rfl⟩
    exact himage ▸ h a b a.property hab
  have hrμ : μ.restrict (Ioi s) = μ := Measure.restrict_eq_self_of_ae_mem hμ
  have hrη : η.restrict (Ioi s) = η := Measure.restrict_eq_self_of_ae_mem hη
  ext A hA
  have hpre : MeasurableSet (e ⁻¹' A) := hA.preimage he.measurable
  have heq := congrArg (· (e ⁻¹' A)) hsub
  rw [Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ hpre,
    Measure.comap_apply e he.injective (fun _ => he.measurableSet_image.mpr) _ hpre,
    image_preimage_eq_inter_range] at heq
  have hrange : range e = Ioi s := Subtype.range_coe
  rw [hrange] at heq
  rw [← hrμ, ← hrη, Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact heq

/-- Past rectangles and lifetime intervals above the final observation determine a finite
marked measure supported beyond that observation. -/
theorem measure_eq_of_prod_Ioc_above {α : Type*} [MeasurableSpace α]
    (μ η : Measure (α × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (s : ℝ) (hμ : ∀ᵐ z ∂μ, s < z.2) (hη : ∀ᵐ z ∂η, s < z.2)
    (h : ∀ (A : Set α), MeasurableSet A → ∀ a b : ℝ, s < a → a < b →
      μ (A ×ˢ Ioc a b) = η (A ×ˢ Ioc a b)) : μ = η := by
  apply Measure.ext_prod
  intro A B hA hB
  let μA := (μ.restrict (A ×ˢ univ)).map Prod.snd
  let ηA := (η.restrict (A ×ˢ univ)).map Prod.snd
  have hslice (C : Set ℝ) (hC : MeasurableSet C) (M : Measure (α × ℝ)) :
      ((M.restrict (A ×ˢ univ)).map Prod.snd) C = M (A ×ˢ C) := by
    rw [Measure.map_apply measurable_snd hC,
      Measure.restrict_apply (hC.preimage measurable_snd)]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, and_comm]
  have heq : μA = ηA := by
    apply measure_eq_of_Ioc_above μA ηA s (by
      apply (ae_map_iff measurable_snd.aemeasurable
        (measurableSet_lt measurable_const measurable_id)).mpr
      exact ae_restrict_of_ae hμ) (by
      apply (ae_map_iff measurable_snd.aemeasurable
        (measurableSet_lt measurable_const measurable_id)).mpr
      exact ae_restrict_of_ae hη)
    intro a b ha hab
    rw [hslice _ measurableSet_Ioc, hslice _ measurableSet_Ioc]
    exact h A hA a b ha hab
  have hh := congrArg (· B) heq
  rw [hslice B hB, hslice B hB] at hh
  exact hh

end DOZZ.Proofs
