/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ReflectionLastCutShift
public import DOZZ.Brownian.Williams.BandAverage

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Function MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-!
# Increasing-order marked reversal density

Reindexing the proved first-hit reversal law by the finite coordinate reversal preserves
Lebesgue measure. The resulting density uses the same observation order as the conditioned
last-exit law.
-/

/-- Reversed first-hit observations in increasing reversed-time order, with the lifetime mark. -/
def brownianFirstHitReversedIncreasingObservation (ν c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => c-(p (firstPassageTime (driftedBrownianPath ν p) c-ss i)+
    ν*((firstPassageTime (driftedBrownianPath ν p) c-ss i : ℝ≥0) : ℝ))),
    (firstPassageTime (driftedBrownianPath ν p) c : ℝ))

/-- Joint measurability of the increasing-order observation and its lifetime. -/
theorem measurable_brownianFirstHitReversedIncreasingObservation (ν c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) :
    Measurable (brownianFirstHitReversedIncreasingObservation ν c n ss) := by
  have hτ : Measurable (fun p : BrownianPath => firstPassageTime (driftedBrownianPath ν p) c) :=
    (measurable_firstPassageTime c).comp
      (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable
  apply Measurable.prodMk _ (NNReal.continuous_coe.measurable.comp hτ)
  apply measurable_pi_iff.mpr
  intro i
  have ht := hτ.sub (measurable_const (a := ss i))
  exact measurable_const.sub ((continuous_eval.measurable.comp (measurable_id.prodMk ht)).add
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp ht)))

/-- Joint measurability of a conditioned transition in elapsed time and starting state. -/
theorem measurable_conditionedPositiveTransitionDensity_time_start (ν c : ℝ) :
    Measurable (fun z : ℝ × ℝ => conditionedPositiveTransitionDensity ν z.1 z.2 c) := by
  classical
  have hheat (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
      Measurable (fun z => brownianHeatDensity z.1 (f z)) := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    exact (Real.measurable_exp.comp ((hf.pow_const 2).neg.div
      (measurable_const.mul measurable_fst))).div
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_fst))
  apply Measurable.ite (by
    by_cases hν : 0 ≤ ν
    · by_cases hc : 0 < c
      · simpa only [hν, hc, true_and, and_true, Set.ofPred_and] using
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_const measurable_snd)
      · simp [hc]
    · simp [hν]) _ measurable_const
  exact (((Real.measurable_exp.comp ((measurable_const.mul (measurable_const.sub measurable_snd)).sub
    ((measurable_const.mul measurable_fst).div_const 2))).mul
    ((hheat _ (measurable_const.sub measurable_snd)).sub
      (hheat _ (measurable_const.add measurable_snd)))).mul measurable_const).div ((measurable_conditionedH_ref ν).comp measurable_snd)

/-- Last-exit boundary density for a finite observed past. -/
def brownianReversalBoundaryDensity (ν c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (z : (Fin (n+1) → ℝ) × ℝ) : ℝ :=
  conditionedPositiveTransitionDensity ν (z.2-(ss (Fin.last n) : ℝ))
    (z.1 (Fin.last n)) c * ν / conditionedH ν c

theorem measurable_brownianReversalBoundaryDensity (ν c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) : Measurable (brownianReversalBoundaryDensity ν c n ss) :=
  (((measurable_conditionedPositiveTransitionDensity_time_start ν c).comp
    ((measurable_snd.sub measurable_const).prodMk
      ((measurable_pi_apply _).comp measurable_fst))).mul_const ν).div_const _

/-- The first-hit reversed marked law, in precisely the increasing observation order of the
conditioned last-exit FDD, has the entrance density times its boundary density. -/
theorem brownianPath_firstHit_reversedIncreasing_density_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0) :
    (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath ν p) c}).map
      (brownianFirstHitReversedIncreasingObservation ν c n ss) =
      ((((volume : Measure (Fin (n+1) → ℝ)).withDensity
        (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ)))).prod volume).restrict
        {z : (Fin (n+1) → ℝ) × ℝ | (ss (Fin.last n) : ℝ) < z.2}).withDensity
          (fun z => ENNReal.ofReal (brownianReversalBoundaryDensity ν c n ss z)) := by
  let e :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) (Fin.revPerm)).prodCongr
      (MeasurableEquiv.refl ℝ)
  have he (z : (Fin (n+1) → ℝ) × ℝ) : e z = ((z.1 ·.rev),z.2) := by
    apply Prod.ext
    · funext i
      change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) Fin.revPerm) _ i = _
      simpa only [Fin.revPerm_apply, Fin.rev_rev] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) Fin.revPerm _ i.rev
    · rfl
  have he' (z : (Fin (n+1) → ℝ) × ℝ) : e.symm z = ((z.1 ·.rev),z.2) := by
    apply e.injective
    simp [e.apply_symm_apply, he, Fin.rev_rev]
  have hv : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) Fin.revPerm).prod
      (MeasurePreserving.id volume)
  let D := {z : (Fin (n+1) → ℝ) × ℝ | ss (Fin.last n) < z.2}
  have hD : MeasurableSet D := measurableSet_lt measurable_const measurable_snd
  have hm : Measurable (brownianFirstHitReversedObservation ν c n ss) := by
    have hcomp : brownianFirstHitReversedObservation ν c n ss =
        e ∘ brownianFirstHitReversedIncreasingObservation ν c n ss := by
      funext p
      simp only [comp_apply, he, brownianFirstHitReversedIncreasingObservation,
        brownianFirstHitReversedObservation]
    exact hcomp ▸ e.measurable.comp (measurable_brownianFirstHitReversedIncreasingObservation ν c n ss)
  conv_lhs => lhs; equals e ∘ brownianFirstHitReversedObservation ν c n ss =>
    funext p
    simp only [comp_apply, he, brownianFirstHitReversedIncreasingObservation,
      brownianFirstHitReversedObservation, Fin.rev_rev]
  rw [← Measure.map_map e.measurable hm,
    brownianPath_firstHit_reversed_observation_density_map P hB ν c hν hc n ss hss hs0, map_withDensity_of_measurePreserving_equiv e _ _ (by
    convert hv.restrict_preimage hD using 1
    congr 1) _ (measurable_brownianFirstHitReversedPDF ν c n ss),
    prod_withDensity_left (measurable_conditionedPositiveFDDVectorDensity ν _),
    restrict_withDensity hD, ← withDensity_mul _
    (show Measurable (fun z : (Fin (n+1) → ℝ) × ℝ =>
      conditionedPositiveFDDVectorDensity ν (fun i => ss i) z.1) from
      (measurable_conditionedPositiveFDDVectorDensity ν _).comp measurable_fst)
    (measurable_brownianReversalBoundaryDensity ν c n ss).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hD] with z hz
  rw [comp_apply, brownianFirstHitReversedPDF_eq_lastExitDensity ν c hν hc n ss hss hs0
    (e.symm z) (by assumption)]
  simp only [he', Fin.rev_rev, Fin.rev_zero]
  have hp := conditionedPositiveFDDDensity_nonneg hν.le
    (List.ofFn fun i => (ss i : ℝ)) (List.ofFn z.1) (by simp)
  simp only [conditionedPositiveFDDVectorDensity, max_eq_right hp,
    brownianReversalBoundaryDensity, Pi.mul_apply, ← ENNReal.ofReal_mul hp]
  congr 1
  ring

/-- The boundary density is nonnegative everywhere; invalid elapsed times and states give zero. -/
theorem brownianReversalBoundaryDensity_nonneg (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (z : (Fin (n+1) → ℝ) × ℝ) :
    0 ≤ brownianReversalBoundaryDensity ν c n ss z := by
  have hh : 0 < conditionedH ν c := by
    rw [conditionedH, ite_eq_right hν.ne']
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  by_cases ht : 0 < z.2-ss (Fin.last n)
  · by_cases hx : 0 < z.1 (Fin.last n)
    · exact div_nonneg (mul_nonneg
        (conditionedPositiveTransitionDensity_nonneg hν.le ht hx c) hν.le) hh.le
    · simp [brownianReversalBoundaryDensity, conditionedPositiveTransitionDensity, hx]
  · simp [brownianReversalBoundaryDensity, conditionedPositiveTransitionDensity, ht]

/-- The final boundary factor itself enforces the lifetime cutoff. -/
theorem brownianPath_firstHit_reversedIncreasing_density_map_unrestricted
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0) :
    (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath ν p) c}).map
      (brownianFirstHitReversedIncreasingObservation ν c n ss) =
      ((volume.withDensity
        (conditionedPositiveFDDVectorDensity ν (fun i => ss i))).prod volume).withDensity
          (fun z => ENNReal.ofReal (brownianReversalBoundaryDensity ν c n ss z)) := by
  rw [brownianPath_firstHit_reversedIncreasing_density_map P hB ν c hν hc n ss hss hs0,
    ← restrict_withDensity (measurableSet_lt measurable_const measurable_snd)]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_withDensity_iff
    (measurable_brownianReversalBoundaryDensity ν c n ss).ennreal_ofReal).mpr
  apply ae_of_all
  intro z hz
  by_contra hnot
  have ht : ¬ 0 < z.2-ss (Fin.last n) := by
    simpa using hnot
  apply hz
  simp only [brownianReversalBoundaryDensity, conditionedPositiveTransitionDensity,
    ht, false_and, and_false, ite_false, zero_mul, zero_div, ENNReal.ofReal_zero]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Rectangle integrals for the actual marked first-hit reversal law

Finiteness of the actual pushforward supplies integrability of its nonnegative density.
Fubini then gives the same past-cylinder and lifetime-interval formula as the last-exit law.
-/

/-- A finite nonnegative product density has its iterated real rectangle integral. -/
theorem real_withDensity_prod_rectangle {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (η : Measure β) [SFinite μ] [SFinite η]
    (f : α × β → ℝ) (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    [IsFiniteMeasure ((μ.prod η).withDensity (fun z => ENNReal.ofReal (f z)))]
    (A : Set α) (B : Set β) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((μ.prod η).withDensity (fun z => ENNReal.ofReal (f z))).real (A ×ˢ B) =
      ∫ x in A, ∫ y in B, f (x,y) ∂η ∂μ := by
  let M := (μ.prod η).withDensity (fun z => ENNReal.ofReal (f z))
  trans ∫ z in A ×ˢ B, 1 ∂M
  · simp [integral_const, M]
  trans ∫ z in A ×ˢ B, f z ∂μ.prod η
  · rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      hf.ennreal_ofReal.aemeasurable.restrict
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ (hA.prod hB)]
    simp [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_one]
  rw [← Measure.prod_restrict]
  exact integral_prod _ (by rw [Measure.prod_restrict]; exact ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hn)).mp (by
      have he : M univ = ∫⁻ z, ENNReal.ofReal (f z) ∂μ.prod η := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact he.symm ▸ measure_ne_top _ _)).integrableOn)

/-!
# Equality of the lifetime-marked preterminal observation laws

The deterministic-time avoidance identity identifies the last-exit past density.
The first-hit reversal density has exactly the same factors after harmonic cancellation.
Thus every nonempty finite observation tuple, with its actual lifetime mark and retained
strictly before that lifetime, has the same measure under the two path laws.
-/

/-- Finite positive entrance observations with the actual last-exit lifetime. -/
def conditionedLastExitMarkedObservation (c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => -(p (ss i))), (negativeLastExitTime p c : ℝ))

/-- The complete finite preterminal observation/lifetime laws coincide. -/
theorem brownian_firstHit_reversal_finite_marked_law
    (ν c : ℝ) (hν : 0 < ν) (hc : 0 < c) (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (Q : Measure BrownianPath)
    (hQ : IsNegativeConditionedBrownianLaw ν Q) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (hss : StrictMono ss) (hs0 : 0 < ss 0) :
    (P.restrict {p : BrownianPath | ss (Fin.last n) < firstPassageTime (driftedBrownianPath ν p) c}).map
      (brownianFirstHitReversedIncreasingObservation ν c n ss) =
    (Q.restrict {p : BrownianPath | ss (Fin.last n) < negativeLastExitTime p c}).map
      (conditionedLastExitMarkedObservation c n ss) := by
  let : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let : IsProbabilityMeasure Q := hQ.2.1
  let T : BrownianPath → ℝ≥0 := fun p => firstPassageTime (driftedBrownianPath ν p) c
  let L := (negativeLastExitTime · c)
  let μ := (P.restrict {p | ss (Fin.last n) < T p}).map
    (brownianFirstHitReversedIncreasingObservation ν c n ss)
  let η := (Q.restrict {p | ss (Fin.last n) < L p}).map
    (conditionedLastExitMarkedObservation c n ss)
  have hmη : Measurable (conditionedLastExitMarkedObservation c n ss) := (measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg).prodMk
    (NNReal.continuous_coe.measurable.comp (measurable_negativeLastExitTime_joint.comp
      (measurable_const.prodMk measurable_id)))
  apply measure_eq_of_prod_Ioc_above μ η _ (by
    apply (ae_map_iff (measurable_brownianFirstHitReversedIncreasingObservation ν c n ss).aemeasurable
      (measurableSet_lt measurable_const measurable_snd)).mpr
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const ((measurable_firstPassageTime c).comp
      (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable))] with p hp
    exact NNReal.coe_lt_coe.mpr hp) (by
    apply (ae_map_iff hmη.aemeasurable
      (measurableSet_lt measurable_const measurable_snd)).mpr
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (measurable_negativeLastExitTime_joint.comp
      (measurable_const.prodMk measurable_id)))] with p hp
    exact NNReal.coe_lt_coe.mpr hp)
  intro A hA a b ha hab
  have ha0 := (NNReal.coe_nonneg _).trans ha.le
  have hb0 := ha0.trans hab.le
  let u := Real.toNNReal a
  let v := Real.toNNReal b
  let cN := Real.toNNReal c
  have hu : ss (Fin.last n) < u := by
    apply NNReal.coe_lt_coe.mp
    simpa only [u, Real.coe_toNNReal _ ha0] using ha
  have htimes (i : Fin (n+1)) :=
    NNReal.coe_pos.mpr (hs0.trans_le (hss.monotone (Fin.zero_le i)))
  /- The joint finite-past and last-exit lifetime law on every interval beyond the last observation.
The final factor is the boundary density from Lemma `lem:last-density`. -/
  have hlast :
      Q.real {p : BrownianPath | (fun i => -p (ss i)) ∈ A ∧
        negativeLastExitTime p cN ∈ Ioc u v} =
        ∫ x in A, ∫ t in Ioc (u : ℝ) v,
          conditionedPositiveTransitionDensity ν (t-ss (Fin.last n))
            (x (Fin.last n)) cN * ν / conditionedH ν cN
          ∂volume
          ∂volume.withDensity
            (conditionedPositiveFDDVectorDensity ν (fun i => (ss i : ℝ))) := by
    have hc : 0 < cN := by simpa [cN, Real.coe_toNNReal] using hc
    have huv : u ≤ v := Real.toNNReal_mono hab.le
    let : IsProbabilityMeasure Q := hQ.2.1
    let evalPast : BrownianPath → (Fin (n+1) → ℝ) := fun p i => -p (ss i)
    let μ : Measure (Fin (n+1) → ℝ) := volume.withDensity
      (conditionedPositiveFDDVectorDensity ν (fun i => ss i))
    let E : ℝ≥0 → Set BrownianPath := fun w =>
      {p | evalPast p ∈ A ∧ negativeLastExitTime p cN ≤ w}
    have hmPast : Measurable evalPast :=
      measurable_pi_iff.mpr fun _ => (ContinuousMap.measurable_eval _).neg
    have hmτ : Measurable (fun p : BrownianPath => negativeLastExitTime p (cN : ℝ)) :=
      measurable_negativeLastExitTime_joint.comp (measurable_const.prodMk measurable_id)
    have hE (w : ℝ≥0) :=
      (hA.preimage hmPast).inter ((measurableSet_Iic (a := w)).preimage hmτ)
    have hpastLaw : Q.map evalPast = μ :=
      negativeConditionedLaw_positiveFDD hQ _ (by omega) ss htimes hss
    have : IsProbabilityMeasure μ := by
      exact hpastLaw.symm ▸ (Measure.isProbabilityMeasure_map_iff hmPast.aemeasurable).mpr inferInstance
    have hxpos : ∀ᵐ x ∂μ, 0 < x (Fin.last n) := by
      exact hpastLaw.symm ▸ (ae_map_iff hmPast.aemeasurable
        (measurableSet_lt measurable_const (measurable_pi_apply _))).2
          (conditionedPositiveStateAt_pos_ae hQ _ (htimes _))
    have hi (w : ℝ≥0) (hw : ss (Fin.last n) < w) :
        Integrable (fun x => lastExitGaussianKernelCDF ν cN (x (Fin.last n))
          (w-ss (Fin.last n))) μ := by
      have hm : Measurable (fun x : Fin (n+1) → ℝ => lastExitGaussianKernelCDF ν (cN : ℝ)
          (x (Fin.last n)) (w-ss (Fin.last n))) :=
        (measurable_lastExitGaussianKernelCDF_state ν cN
          _).comp (measurable_pi_apply _)
      apply Integrable.mono' (integrable_const 1) hm.aestronglyMeasurable
      filter_upwards [hxpos] with x hx
      have hb := lastExitGaussianKernelCDF_bounds ν (cN : ℝ) (x (Fin.last n)) _ hν hc hx
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr hw))
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    have hsub : E u ⊆ E v := fun p hp => ⟨hp.1, hp.2.trans huv⟩
    have hv : ss (Fin.last n) < v := hu.trans_le huv
    conv_lhs => rhs; equals E v \ E u =>
      ext p
      simp only [E, mem_ofPred_eq, Set.mem_sdiff, mem_Ioc]
      constructor
      · grind
      · grind
    rw [measureReal_sdiff hsub (hE u) (measure_ne_top _ _),
      negativeConditionedLaw_finitePast_lastExit_CDF hQ hB hν cN hc n ss htimes hss v hv A hA,
      negativeConditionedLaw_finitePast_lastExit_CDF hQ hB hν cN hc n ss htimes hss u hu A hA]
    refine Eq.trans (integral_sub (hi v hv).integrableOn (hi u hu).integrableOn).symm ?_
    apply setIntegral_congr_ae hA
    filter_upwards [hxpos] with x hx _
    exact (integral_lastExit_boundaryDensity_shifted_Ioc ν _ _
      _ _ _ hν hc hx
      (NNReal.coe_lt_coe.mpr hu) (NNReal.coe_le_coe.mpr huv)).symm
  simp only [cN, Real.coe_toNNReal _ hc.le, u, v, Real.coe_toNNReal _ ha0,
    Real.coe_toNNReal _ hb0] at hlast
  have hreal : μ.real (A ×ˢ Ioc a b) = η.real (A ×ˢ Ioc a b) := by
    /- The actual first-hit reversal law on any finite past rectangle and lifetime interval
has the conditioned entrance FDD and the final last-exit boundary factor. -/
    have brownianPath_firstHit_reversedIncreasing_rectangle :
        ((P.restrict {p : BrownianPath | ss (Fin.last n) <
          firstPassageTime (driftedBrownianPath ν p) c}).map
            (brownianFirstHitReversedIncreasingObservation ν c n ss)).real (A ×ˢ Ioc a b) =
          ∫ x in A, ∫ t in Ioc a b,
            conditionedPositiveTransitionDensity ν (t-ss (Fin.last n))
              (x (Fin.last n)) c * ν / conditionedH ν c
            ∂volume
            ∂volume.withDensity
              (conditionedPositiveFDDVectorDensity ν (fun i => ss i)) := by
      let : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
      let μ := volume.withDensity
        (conditionedPositiveFDDVectorDensity ν (fun i => ss i))
      have hlaw := brownianPath_firstHit_reversedIncreasing_density_map_unrestricted
        P hB ν c hν hc n ss hss hs0
      have : IsFiniteMeasure ((μ.prod volume).withDensity
          (fun z => ENNReal.ofReal (brownianReversalBoundaryDensity ν c n ss z))) := by
        rw [← hlaw]
        infer_instance
      exact hlaw ▸ real_withDensity_prod_rectangle μ volume _
        (measurable_brownianReversalBoundaryDensity ν c n ss)
        (brownianReversalBoundaryDensity_nonneg ν c hν hc n ss) A _ hA measurableSet_Ioc
    rw [brownianPath_firstHit_reversedIncreasing_rectangle]
    conv_rhs => equals Q.real {p : BrownianPath | (fun i => -p (ss i)) ∈ A ∧
      negativeLastExitTime p c ∈ Ioc u v} =>
      have he : (conditionedLastExitMarkedObservation c n ss ⁻¹' (A ×ˢ Ioc a b)) ∩
          {p | ss (Fin.last n) < L p} =
          {p : BrownianPath | (fun i => -p (ss i)) ∈ A ∧ negativeLastExitTime p c ∈ Ioc u v} := by
        ext p
        rw [← Real.coe_toNNReal _ ha0, ← Real.coe_toNNReal _ hb0]
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc,
          conditionedLastExitMarkedObservation, mem_ofPred_eq, NNReal.coe_lt_coe,
          NNReal.coe_le_coe, L]
        constructor
        · grind
        · grind
      unfold Measure.real
      rw [Measure.map_apply hmη (hA.prod measurableSet_Ioc), Measure.restrict_apply ((hA.prod measurableSet_Ioc).preimage hmη), he]
    rw [hlast]
  simpa using congrArg ENNReal.ofReal hreal

/-!
# The Williams maximum disintegration

The band average proves factorization for bounded continuous prefix tests and
every ordered positive finite future cylinder. Weighting the original Brownian
law by one such prefix test turns this into equality of finite future
observation measures. Ordered positive observations determine the whole
continuous-path measure: a finite set of times is sorted after removing zero,
reconstructed from its positive ordered coordinates, and completed by the
almost-sure value zero at time zero. The evaluation-generated path sigma
algebra and uniqueness of projective limits then give the full weighted future
law on the continuous-path carrier.

For a measurable future event, this weighted law determines its complete
prefix measure by bounded continuous tests. Equality of rectangle masses
therefore identifies the actual marked maximum split law with the product
of the positive-drift first-hit mixture and the given conditioned law.
The product-law identity gives all nonnegative measurable prefix and future
tests directly, including infinite integrals, without extra integrability
or continuity premises in the final statement.

The final declaration has exactly the signature of
`DOZZ.brownian_williams_maximum_disintegration`. Its AE measurability guards
come from the actual maximum geometry and first-hit measurability proofs. The
first-hit mixture itself is jointly measurable in its level and marked prefix,
so the level-kernel measurability guard is retained for every test in the
statement.

This module uses the finite-density characterization of the given entrance
law. It does not use or assume a conditioned last-exit avoidance identity. The
latter is a separate input for first-hit reversal.
-/

private def williamsMark (ν : ℝ) (p : BrownianPath) : ℝ × StoppedBrownianPath :=
  (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)

private theorem aemeasurable_mark (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν) :
    AEMeasurable (williamsMark ν) P :=
  (aemeasurable_driftedBrownianMaximum P hB ν hν).prodMk
    (aemeasurable_brownianPreMaximumSegment P hB ν hν)

/-- The literal positive-drift first-hit mixture against the maximum reference law
`DOZZ.brownianMaximumReferenceLaw`. -/
def brownianWilliamsPrefixLaw (P : Measure BrownianPath) (ν : ℝ) :
    Measure (ℝ × StoppedBrownianPath) :=
  ((brownianMaximumReferenceLaw ν).prod P).map (fun z =>
    (z.1,positiveDriftFirstHitSegment ν z.1 z.2))

private theorem measurable_prefixMap (ν : ℝ) :
    Measurable (fun z : ℝ × BrownianPath => (z.1,positiveDriftFirstHitSegment ν z.1 z.2)) :=
  measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν)

/-- Nonnegative tests of the full prefix mixture are the exact level-dependent first-hit integrals. -/
theorem lintegral_brownianWilliamsPrefixLaw (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) =
      ∫⁻ m, ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [brownianWilliamsPrefixLaw,lintegral_map hF (measurable_prefixMap ν)]
  exact lintegral_prod _ (hF.comp (measurable_prefixMap ν)).aemeasurable

private theorem prefix_finite (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν) :
    IsFiniteMeasure (brownianWilliamsPrefixLaw P ν) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  unfold brownianWilliamsPrefixLaw
  infer_instance

/-- A bounded continuous nonnegative test has a finite common ENNReal bound. -/
private theorem bcf_bound {E : Type*} [TopologicalSpace E] (f : BoundedContinuousFunction E ℝ≥0) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ x, f x ≤ K := by
  obtain ⟨K,hK⟩ := f.isBounded_range.bddAbove
  exact ⟨K,ENNReal.coe_ne_top,fun x => ENNReal.coe_le_coe.mpr (hK (mem_range_self x))⟩

private def weightedFutureLaw (P : Measure BrownianPath) (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) : Measure BrownianPath :=
  (P.withDensity (fun p => F (williamsMark ν p))).map (brownianPostMaximumPath ν)

private theorem weightedFuture_finite (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (KF : ℝ≥0∞) (hKF : KF ≠ ∞)
    (hFb : ∀ z, F z ≤ KF) : IsFiniteMeasure (weightedFutureLaw P ν F) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh : (∫⁻ p, F (williamsMark ν p) ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top hKF ((lintegral_mono (fun p => hFb _)).trans_eq
      (by simp))
  let _ := isFiniteMeasure_withDensity hh
  unfold weightedFutureLaw
  infer_instance

private theorem weightedFuture_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ q, G q ∂weightedFutureLaw P ν F) =
      ∫⁻ p, F (williamsMark ν p)*G (brownianPostMaximumPath ν p) ∂P := by
  have hW : AEMeasurable (fun p => F (williamsMark ν p)) P :=
    hF.comp_aemeasurable (aemeasurable_mark P hB ν hν)
  have hpost := aemeasurable_brownianPostMaximumPath P hB ν hν
  have hp := hpost.mono_ac (withDensity_absolutelyContinuous P (fun p => F (williamsMark ν p)))
  have hGP : AEMeasurable (fun p => G (brownianPostMaximumPath ν p)) P := hG.comp_aemeasurable hpost
  rw [weightedFutureLaw,lintegral_map' hG.aemeasurable hp,
    lintegral_withDensity_eq_lintegral_mul₀ hW hGP]
  rfl

private theorem weightedFuture_ordered_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞)
    (hF : Continuous F)
    (KF : ℝ≥0∞) (hKF : KF ≠ ∞)
    (hFb : ∀ z, F z ≤ KF)
    (n : ℕ) (ts : Fin (n+1) → ℝ≥0) (ht0 : ∀ i, 0 < ts i) (hts : StrictMono ts) :
    (weightedFutureLaw P ν F).map (fun q i => q (ts i)) =
      (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) • Q.map (fun q i => q (ts i)) := by
  /- Factorization also holds on every strictly ordered positive absolute schedule. -/
  have brownianPath_williams_continuous_ordered_lintegral (φ : (Fin (n+1) → ℝ) → ℝ≥0∞)
      (hφ : Continuous φ) (KF KG : ℝ≥0∞) (hKF : KF ≠ ∞) (hKG : KG ≠ ∞) (hFb : ∀ z, F z ≤ KF)
      (hGb : ∀ ys, φ ys ≤ KG) :
      (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*
          φ (fun i => brownianPostMaximumPath ν p (ts i)) ∂P) =
        (∫⁻ m, ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν)*
          (∫⁻ q, φ (fun i => q (ts i)) ∂Q) := by
    simpa [brownianFirstHitTimes_elapsed n ts hts.monotone] using brownianPath_williams_continuous_cylinder_lintegral P hB ν hν Q hQ F hF
      _ _
      (brownianFirstHitElapsed_pos _ ts ht0 hts) φ hφ KF KG hKF hKG hFb hGb
  let _ := weightedFuture_finite P hB ν F KF hKF hFb
  have hEval : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
    Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨KG,hKG,hGb⟩ := bcf_bound f
  have hφ : Continuous (fun ys => (f ys : ℝ≥0∞)) := ENNReal.continuous_coe.comp f.continuous
  have hG : Measurable (fun q : BrownianPath => (f (fun i => q (ts i)) : ℝ≥0∞)) := hφ.measurable.comp hEval
  rw [lintegral_map hφ.measurable hEval,lintegral_smul_measure,
    lintegral_map hφ.measurable hEval,weightedFuture_lintegral P hB ν hν F hF.measurable _ hG,
    lintegral_brownianWilliamsPrefixLaw P hB ν F hF.measurable]
  exact brownianPath_williams_continuous_ordered_lintegral
    _ hφ KF KG hKF hKG hFb hGb

/-- Sorting finite positive observation sets and restoring the known zero coordinate
identifies the entire path law. The carrier sigma algebra is generated by evaluations. -/
private theorem positive_ordered_path_law_unique (μ η : Measure BrownianPath)
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hμ0 : ∀ᵐ q ∂μ, q 0 = 0) (hη0 : ∀ᵐ q ∂η, q 0 = 0) (hmass : μ univ = η univ)
    (hordered : ∀ (n : ℕ) (ts : Fin (n+1) → ℝ≥0), (∀ i, 0 < ts i) → StrictMono ts →
      μ.map (fun q i => q (ts i)) = η.map (fun q i => q (ts i))) : μ = η := by
  classical
  have heval : Measurable (fun q : BrownianPath => fun t => q t) :=
    Measurable.of_eval ContinuousMap.measurable_eval
  have hfinite (I : Finset ℝ≥0) : μ.map (fun q (i : I) => q i) = η.map (fun q (i : I) => q i) := by
    let J := I.erase 0
    let ts := J.orderEmbOfFin rfl
    have ht0 (i : Fin J.card) : 0 < ts i := by
      have hm := J.orderEmbOfFin_mem rfl i
      exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp hm).1
    let R : (Fin J.card → ℝ) → (I → ℝ) := fun ys i =>
      if hi : 0 < i.1 then ys ((J.orderIsoOfFin rfl).symm ⟨i.1,Finset.mem_erase.mpr ⟨hi.ne',i.2⟩⟩) else 0
    have hR : Measurable R := by
      apply Measurable.of_eval
      intro i
      by_cases hi : 0 < i.1
      · simp only [R,hi,dite_true]
        fun_prop
      · simp only [R,hi,dite_false]
        exact measurable_const
    have hEvalJ : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
      Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
    have hr (q : BrownianPath) (hq : q 0 = 0) :
        (fun i : I => q i) = R (fun i => q (ts i)) := by
      funext i
      by_cases hi : 0 < i.1
      · simp only [R,hi,dite_true]
        apply congrArg q
        exact (congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply
          ⟨i.1,Finset.mem_erase.mpr ⟨hi.ne',i.2⟩⟩)).symm
      · have hz := le_antisymm (le_of_not_gt hi) bot_le
        grind
    trans (μ.map (fun q i => q (ts i))).map R
    · exact Measure.map_map hR hEvalJ ▸ Measure.map_congr (hμ0.mono hr)
    conv_lhs => arg 2; equals η.map (fun q i => q (ts i)) =>
      by_cases hc : J.card = 0
      ·
        have : IsEmpty (Fin J.card) := by rw [hc]; infer_instance
        apply Measure.ext_of_lintegral
        intro f hf
        have he (ys : Fin J.card → ℝ) : ys = (fun i => isEmptyElim i) := Subsingleton.elim _ _
        have hm : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
          Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
        rw [lintegral_map hf hm,lintegral_map hf hm]
        simp [he,lintegral_const,hmass]
      · obtain ⟨n,hc⟩ := Nat.exists_eq_succ_of_ne_zero hc
        have he := hordered n _
          (fun i => ht0 _) ((J.orderEmbOfFin rfl).strictMono.comp (Fin.castOrderIso hc.symm).strictMono)
        have hm : Measurable (fun q : BrownianPath => fun i => q (ts i)) :=
          Measurable.of_eval (fun i => ContinuousMap.measurable_eval _)
        apply (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) (finCongr hc)).map_measurableEquiv_injective
        rw [Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable hm,
          Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable hm]
        exact he
    rw [Measure.map_map hR hEvalJ]
    exact (Measure.map_congr (hη0.mono hr)).symm
  apply brownianPath_measure_eq_of_process_map_eq
  let K (I : Finset ℝ≥0) := η.map (fun q (i : I) => q i)
  have hK (I : Finset ℝ≥0) : IsFiniteMeasure (K I) := by dsimp [K]; infer_instance
  let _ := hK
  apply IsProjectiveLimit.unique (P := K)
  · intro I
    exact Measure.map_map (Finset.measurable_restrict I) heval ▸ hfinite I
  · intro I
    rw [Measure.map_map (Finset.measurable_restrict I) heval]
    rfl

/-- Ordered finite-cylinder factorization identifies the full prefix-weighted future law.
The mass and time-zero boundary are transported from the actual maximum split. -/
private theorem weightedFuture_law (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞)
    (hF : Continuous F)
    (KF : ℝ≥0∞) (hKF : KF ≠ ∞)
    (hFb : ∀ z, F z ≤ KF) :
    weightedFutureLaw P ν F = (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν) • Q := by
  let _ := hQ.2.1
  let _ := prefix_finite P hB ν hν
  let _ := weightedFuture_finite P hB ν F KF hKF hFb
  let c := ∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν
  let _ := Measure.smul_finite Q (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hKF (measure_ne_top (brownianWilliamsPrefixLaw P ν) univ)) ((lintegral_mono hFb).trans_eq (lintegral_const KF)))
  have hpost := aemeasurable_brownianPostMaximumPath P hB ν hν
  have hac := withDensity_absolutelyContinuous P (fun p => F (williamsMark ν p))
  have hqc : c • Q ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk (fun s hs hz => ?_)
    rw [Measure.smul_apply,hz,smul_zero]
  apply positive_ordered_path_law_unique _ _ (by
    have post_start_zero : ∀ᵐ p ∂P, brownianPostMaximumPath ν p 0 = 0 := by
      filter_upwards [brownianPath_globalMaximumTime_attains_ae P hB ν hν] with p hp
      change p (driftedBrownianMaximumTime ν p+0)-ν*(driftedBrownianMaximumTime ν p+0 : ℝ≥0)-
          driftedBrownianMaximum ν p = 0
      rw [add_zero]
      linarith
    apply (ae_map_iff (hpost.mono_ac hac)
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
    exact hac.ae_le (post_start_zero)) (hqc.ae_le hQ.2.2.1) (by
      have he := weightedFuture_ordered_map P hB ν hν Q hQ F hF KF hKF hFb 0
        _ (fun _ => zero_lt_one) (by intro i j hij; omega)
      simpa only [Measure.map_apply (Measurable.of_eval (fun _ => ContinuousMap.measurable_eval _)) MeasurableSet.univ,preimage_univ,Measure.smul_apply] using congrArg (· univ) he)
  intro n ts ht0 hts
  rw [Measure.map_smul _ (Measurable.of_eval (fun i => ContinuousMap.measurable_eval (ts i))).aemeasurable]
  exact weightedFuture_ordered_map P hB ν hν Q hQ F hF KF hKF hFb n ts ht0 hts

/-- The actual maximum split has the complete product law, including its lifetime-marked prefix. -/
theorem brownianPath_williams_joint_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q) :
    P.map (fun p => ((driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p),
      brownianPostMaximumPath ν p)) = (brownianWilliamsPrefixLaw P ν).prod Q := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hQ.2.1
  let _ := prefix_finite P hB ν hν
  have hm := aemeasurable_mark P hB ν hν
  have hp := aemeasurable_brownianPostMaximumPath P hB ν hν
  apply Measure.ext_prod
  intro A B hA hBset
  have hS := hp.nullMeasurableSet_preimage hBset
  have hμB : (P.restrict ((brownianPostMaximumPath ν) ⁻¹' B)).map (williamsMark ν) = (Q B) • brownianWilliamsPrefixLaw P ν := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    obtain ⟨KF,hKF,hFb⟩ := bcf_bound f
    have hf : Continuous (fun z => (f z : ℝ≥0∞)) := ENNReal.continuous_coe.comp f.continuous
    have he := weightedFuture_law P hB ν hν Q hQ _ hf KF hKF hFb
    have hpf := hp.mono_ac (withDensity_absolutelyContinuous P (fun p => (f (williamsMark ν p) : ℝ≥0∞)))
    have heB := congrArg (· B) he
    rw [weightedFutureLaw,Measure.map_apply_of_aemeasurable hpf hBset,
      withDensity_apply₀ _ hS,Measure.smul_apply,smul_eq_mul] at heB
    change _ = _
    rw [lintegral_map' hf.measurable.aemeasurable hm.restrict,lintegral_smul_measure]
    exact heB.trans (mul_comm _ _)
  change (P.map (fun p => (williamsMark ν p,brownianPostMaximumPath ν p))) _ = _
  rw [Measure.map_apply_of_aemeasurable (hm.prodMk hp) (hA.prod hBset),Measure.prod_prod]
  have heA := congrArg (· A) hμB
  rw [Measure.map_apply_of_aemeasurable hm.restrict hA,Measure.restrict_apply₀ (hm.restrict.nullMeasurableSet_preimage hA),
    Measure.smul_apply,smul_eq_mul] at heA
  exact heA.trans (mul_comm _ _)

/-- The full measurable source identity follows from the actual product split law. -/
theorem brownianPath_williams_measurable_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Measurable F)
    (G : BrownianPath → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*
        G (brownianPostMaximumPath ν p) ∂P) =
      ∫⁻ m, (∫⁻ u, F (m,u) ∂P.map (positiveDriftFirstHitSegment ν m)) *
        (∫⁻ q, G q ∂Q) ∂brownianMaximumReferenceLaw ν := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hQ.2.1
  calc
    _ = ∫⁻ z, F z.1*G z.2 ∂P.map (fun p => ((driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p),
        brownianPostMaximumPath ν p)) := (lintegral_map' ((hF.comp measurable_fst).mul (hG.comp measurable_snd)).aemeasurable ((aemeasurable_mark P hB ν hν).prodMk (aemeasurable_brownianPostMaximumPath P hB ν hν))).symm
    _ = ∫⁻ z, F z.1*G z.2 ∂(brownianWilliamsPrefixLaw P ν).prod Q := by
      rw [brownianPath_williams_joint_map P hB ν hν Q hQ]
    _ = (∫⁻ z, F z ∂brownianWilliamsPrefixLaw P ν)*(∫⁻ q, G q ∂Q) :=
      lintegral_prod_mul hF.aemeasurable hG.aemeasurable
    _ = _ := by
      rw [lintegral_brownianWilliamsPrefixLaw P hB ν F hF]
      have hK := measurable_positiveFirstHit_kernel P ν F hF
      have he (m : ℝ) : (∫⁻ u, F (m,u) ∂P.map (positiveDriftFirstHitSegment ν m)) =
          ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P :=
        lintegral_map (hF.comp (measurable_const.prodMk measurable_id))
          (measurable_positiveDriftFirstHitSegment ν m)
      simp_rw [← he]
      rw [lintegral_mul_const _ hK]

/-- The positive-drift first-hit prefix kernel is a probability law on the exact carrier
`ℝ × StoppedBrownianPath`. -/
theorem isProbabilityMeasure_brownianWilliamsPrefixLaw (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν) :
    IsProbabilityMeasure (brownianWilliamsPrefixLaw P ν) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  constructor
  rw [brownianWilliamsPrefixLaw,Measure.map_apply (measurable_prefixMap ν) MeasurableSet.univ,
    preimage_univ,measure_univ]

end DOZZ.Proofs
