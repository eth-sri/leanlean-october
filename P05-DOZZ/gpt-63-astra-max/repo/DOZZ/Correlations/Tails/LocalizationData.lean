/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.BrownianFirstHitReversalLaw
public import DOZZ.Correlations.Residue.ComplementMass
public import DOZZ.Correlations.Tails.CopiedCompactChaosLaw

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! The Williams prefix, reversed at its lifetime, is a last-exit stopped conditioned path.
The level is retained throughout the measure identity. -/

/-- Reverse a stopped prefix and recenter it at its marked maximum. -/
def reverseMarkedSegment (z : ℝ × StoppedBrownianPath) :
    ℝ × StoppedBrownianPath :=
  (z.1, z.2.1, ⟨fun t => z.2.2 (z.2.1 - min t z.2.1) - z.1, by fun_prop⟩)

theorem measurable_reverseMarkedSegment : Measurable reverseMarkedSegment := measurable_fst.prodMk (measurable_snd.fst.prodMk
    (continuous_brownianPath_reverse_recenter.measurable.comp
      ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)))

theorem reverse_firstHitSegment (ν m : ℝ) (p : BrownianPath) :
    reverseMarkedSegment (m, positiveDriftFirstHitSegment ν m p) =
      (m, reversedPositiveFirstHitSegment ν m p) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ContinuousMap.ext
  intro t
  change (driftedBrownianPath ν p)
      (min (firstPassageTime (driftedBrownianPath ν p) m -
        min t (firstPassageTime (driftedBrownianPath ν p) m))
        (firstPassageTime (driftedBrownianPath ν p) m)) - m = _
  rw [min_eq_left (tsub_le_self)]
  rfl

theorem measurable_lastExitSegment_joint :
    Measurable (fun z : ℝ × BrownianPath => negativeConditionedLastExitSegment z.1 z.2) := measurable_negativeLastExitTime_joint.prodMk
    (continuous_stopBrownianPath.measurable.comp
      (measurable_negativeLastExitTime_joint.prodMk measurable_snd))

theorem maximumReference_positive_ae (ν : ℝ) :
    ∀ᵐ m ∂brownianMaximumReferenceLaw ν, 0 < m := by
  unfold brownianMaximumReferenceLaw
  have hd : Measurable (fun m =>
      ENNReal.ofReal (if 0 < m then 2 * ν * Real.exp (-2 * ν * m) else 0)) :=
    Measurable.ennreal_ofReal ((by fun_prop : Measurable
      (fun m => 2 * ν * Real.exp (-2 * ν * m))).ite
        (measurableSet_lt measurable_const measurable_id) measurable_const)
  rw [ae_withDensity_iff hd]
  filter_upwards [] with m hm
  by_contra hn
  exact hm (by rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), ENNReal.ofReal_zero])

/-- The maximum split has an independent conditioned future and a conditioned past cut at
the last exit from the independently sampled maximum level. -/
theorem williams_reversed_joint_law
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν) (Q : Measure BrownianPath)
    (hQ : IsNegativeConditionedBrownianLaw ν Q) :
    P.map (fun p =>
      (reverseMarkedSegment
        (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p),
        brownianPostMaximumPath ν p)) =
      (((brownianMaximumReferenceLaw ν).prod Q).map
        (fun z => (z.1, negativeConditionedLastExitSegment z.1 z.2))).prod Q := by
  /- Integrating the first-hit reversal law `DOZZ.brownian_firstHit_reversal_law` over the
independent exponential maximum identifies the entire marked Williams prefix with a last-exit
stopped conditioned copy. -/
  have reversed_williams_prefix_law :
      (brownianWilliamsPrefixLaw P ν).map reverseMarkedSegment =
        ((brownianMaximumReferenceLaw ν).prod Q).map
          (fun z => (z.1, negativeConditionedLastExitSegment z.1 z.2)) := by
    let : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
    let : IsProbabilityMeasure Q := hQ.2.1
    let : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
      isProbabilityMeasure_brownianMaximumReferenceLaw hν
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF measurable_reverseMarkedSegment]
    have hcomp : Measurable (fun z => F (reverseMarkedSegment z)) :=
      hF.comp measurable_reverseMarkedSegment
    rw [lintegral_brownianWilliamsPrefixLaw P hB ν _ hcomp,
      lintegral_map hF (measurable_fst.prodMk measurable_lastExitSegment_joint)]
    have hlast : Measurable (fun z : ℝ × BrownianPath =>
        F (z.1, negativeConditionedLastExitSegment z.1 z.2)) :=
      hF.comp (measurable_fst.prodMk measurable_lastExitSegment_joint)
    rw [lintegral_prod _ hlast.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [maximumReference_positive_ae ν] with m hm
    simp_rw [reverse_firstHitSegment]
    have hlaw := (brownian_firstHit_reversal_law ν m hν hm P hB Q hQ).2.2
    have ht : Measurable (fun u => F (m,u)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_map ht (measurable_reversedPositiveFirstHitSegment ν m),
      hlaw, lintegral_map ht (measurable_negativeConditionedLastExitSegment m)]
  let : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let : IsProbabilityMeasure Q := hQ.2.1
  let : IsProbabilityMeasure (brownianWilliamsPrefixLaw P ν) :=
    isProbabilityMeasure_brownianWilliamsPrefixLaw P hB ν hν
  refine Eq.trans (AEMeasurable.map_map_of_aemeasurable (measurable_reverseMarkedSegment.prodMap measurable_id).aemeasurable (((aemeasurable_driftedBrownianMaximum P hB ν hν).prodMk
    (aemeasurable_brownianPreMaximumSegment P hB ν hν)).prodMk
      (aemeasurable_brownianPostMaximumPath P hB ν hν))).symm ?_
  rw [brownianPath_williams_joint_map P hB ν hν Q hQ,
    ← Measure.map_prod_map _ _ measurable_reverseMarkedSegment measurable_id, Measure.map_id,
    reversed_williams_prefix_law]

/-! Williams splitting retains the independent auxiliary chaos, including its complete law. -/

/-- The maximum, reversed lifetime-marked prefix and conditioned future of one Brownian path. -/
def williamsReversedMark (ν : ℝ) (p : BrownianPath) :
    (ℝ × StoppedBrownianPath) × BrownianPath :=
  (reverseMarkedSegment
    (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p),
      brownianPostMaximumPath ν p)

theorem williamsReversedMark_aemeasurable
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (ν : ℝ) (hν : 0 < ν) : AEMeasurable (williamsReversedMark ν) P :=
  (measurable_reverseMarkedSegment.comp_aemeasurable
    ((aemeasurable_driftedBrownianMaximum P hB ν hν).prodMk
      (aemeasurable_brownianPreMaximumSegment P hB ν hν))).prodMk
        (aemeasurable_brownianPostMaximumPath P hB ν hν)

/-! The full Williams product law after shifting the lateral chaos to the maximum. -/

/-! Pointwise reconstruction of the drifted Brownian path from its marked maximum split. -/

/-- The forward conditioned candidate and reversed stopped prefix, in the half ordering of
`DOZZ.twoSidedConditionedValue`. -/
def williamsSplitPaths (ν : ℝ) (p : BrownianPath) :
    BrownianPath × BrownianPath :=
  ((williamsReversedMark ν p).2, (williamsReversedMark ν p).1.2.2)

/-- At every original nonnegative time, the maximum-centered two-sided path reconstructs
the original drifted path minus its marked height. This is a deterministic identity. -/
theorem williams_split_value (ν : ℝ) (p : BrownianPath) (t : ℝ≥0) :
    twoSidedConditionedValue (fun _ => williamsSplitPaths ν p) ()
      (t - driftedBrownianMaximumTime ν p) =
        p t - ν * t - driftedBrownianMaximum ν p := by
  let σ := driftedBrownianMaximumTime ν p
  by_cases hst : σ ≤ t
  · have hs : 0 ≤ (t : ℝ) - σ := sub_nonneg.mpr (by exact_mod_cast hst)
    have he : σ + NNReal.mk _ hs = t := by
      apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_mk]
      ring
    rw [twoSidedConditionedValue, dite_eq_left hs]
    change p (σ + (NNReal.mk ((t : ℝ) - (σ : ℝ)) hs)) -
      ν * ((σ + (NNReal.mk ((t : ℝ) - (σ : ℝ)) hs) : ℝ≥0) : ℝ) -
        driftedBrownianMaximum ν p = _
    rw [he]
  · have hts := lt_of_not_ge hst
    have hnn : 0 ≤ -((t : ℝ) - σ) := by
      bound
    have he : NNReal.mk _ hnn = σ - t := by
      apply NNReal.eq
      simp only [NNReal.coe_sub hts.le, NNReal.coe_mk]
      ring
    rw [twoSidedConditionedValue, dite_eq_right (not_le.mpr
      (sub_neg.mpr (by exact_mod_cast hts)))]
    change (stopBrownianPath (⟨fun u => p u - ν * (u : ℝ), by fun_prop⟩ : BrownianPath) σ)
      (σ - min (NNReal.mk (-((t : ℝ) - (σ : ℝ))) hnn) σ) -
        driftedBrownianMaximum ν p = _
    rw [he, min_eq_left tsub_le_self, tsub_tsub_cancel_of_le hts.le]
    change p (min t σ) - ν * min t σ - driftedBrownianMaximum ν p = _
    rw [min_eq_left hts.le]

/-! Exact maximum splitting of the inward Brownian polar exponential integral. -/

/-- Retain a stopped negative half and the complete positive half above the marked lifetime. -/
def stoppedReflectionMass (γ : ℝ) (τ : ℝ≥0)
    (B : BrownianPath × BrownianPath) (Z : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, (if -(τ : ℝ) ≤ s then ENNReal.ofReal
    (Real.exp (γ * twoSidedConditionedValue (fun _ : Unit => B) () s)) else 0) ∂Z

/-- Stopping the negative half at its last exit leaves the retained reflection mass unchanged.
This connects the lifetime-marked Williams law to the literal last-cut mass
`DOZZ.twoSidedReflectionCutMass`. -/
theorem stopped_reflection_mass_lastExit
    (γ c : ℝ) (qplus qminus : BrownianPath) (Z : Measure ℝ) :
    stoppedReflectionMass γ (negativeLastExitTime qminus c)
      (qplus, stopBrownianPath qminus (negativeLastExitTime qminus c)) Z =
        twoSidedReflectionCutMass γ c (fun _ => (qplus,qminus))
          (fun _ => Z) () := by
  apply lintegral_congr
  intro s
  by_cases hcut : -negativeLastExitTime qminus c ≤ s
  · rw [ite_eq_left hcut, ite_eq_left hcut]
    congr 2
    by_cases hs : 0 ≤ s
    · rw [twoSidedConditionedValue, dite_eq_left,
        twoSidedConditionedValue, dite_eq_left hs]
    · have hnn := neg_nonneg.mpr (le_of_not_ge hs)
      rw [twoSidedConditionedValue, dite_eq_right hs,
        twoSidedConditionedValue, dite_eq_right hs]
      change γ * qminus (min (NNReal.mk (-s) hnn) (negativeLastExitTime qminus c)) =
        γ * qminus (NNReal.mk (-s) hnn)
      rw [min_eq_left (by
        linarith only [hcut])]
  · rw [ite_eq_right hcut, ite_eq_right hcut]

/-- The polar integral is the exponential maximum times the mass of the maximum-centered
split, truncated by its actual pre-maximum lifetime. Only the deterministic zero atom of the
lateral measure is removed; there is no stopping or restart at a last exit in this identity. -/
theorem williams_polar_split (γ ν : ℝ) (p : BrownianPath)
    (Z : Measure ℝ) (hZ0 : Z {0} = 0) :
    (∫⁻ t, (if 0 < t then ENNReal.ofReal
      (Real.exp (γ * (p (Real.toNNReal t) - ν * t))) else 0) ∂Z) =
      ENNReal.ofReal (Real.exp (γ * driftedBrownianMaximum ν p)) *
        stoppedReflectionMass γ (driftedBrownianMaximumTime ν p)
          (williamsSplitPaths ν p)
          (Z.map (fun s => s - driftedBrownianMaximumTime ν p)) := by
  let σ := driftedBrownianMaximumTime ν p
  let B := williamsSplitPaths ν p
  let m := driftedBrownianMaximum ν p
  change _ = ENNReal.ofReal (Real.exp (γ * m)) * ∫⁻ s,
    (if -(σ : ℝ) ≤ s then ENNReal.ofReal
      (Real.exp (γ * twoSidedConditionedValue (fun _ : Unit => B) () s)) else 0)
        ∂Z.map (fun s => s - (σ : ℝ))
  rw [lintegral_map (Measurable.ite measurableSet_Ici
    ((measurable_twoSidedConditionedValue _ ()).const_mul γ).exp.ennreal_ofReal
    measurable_const) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  have hne : ∀ᵐ t ∂Z, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using hZ0
  filter_upwards [hne] with t ht0
  by_cases ht : 0 < t
  · have hcut : -σ ≤ t - (σ : ℝ) := by linarith
    simp only [ite_eq_left ht, ite_eq_left hcut]
    have hvalue := williams_split_value ν p (Real.toNNReal t)
    rw [Real.coe_toNNReal t ht.le] at hvalue
    rw [hvalue, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  · have htneg := lt_of_le_of_ne (le_of_not_gt ht) ht0
    have hcut : ¬ -σ ≤ t - σ := by linarith
    grind

/-! Uniform strict moment margins at the exact one-insertion error ceiling. -/

theorem uniform_oneInsertion_cut_moments
    (γ : ℝ) (hγ : 0 < γ) (K : Set ℝ) (hK : IsCompact K) (hn : K.Nonempty)
    (hα : ∀ α ∈ K, γ/2 < α ∧ α < Q γ)
    (η : ℝ) (hη : 0 < η) (hceil : ∀ α ∈ K, η < oneInsertionErrorCeiling γ α) :
    ∃ a : ℝ, ∃ r : ℝ → ℝ, ∃ R g pH qH : ℝ,
      η < a ∧ a < 1 ∧ 0 < R ∧ R < 4/γ^2 ∧ 0 < g ∧ pH.HolderConjugate qH ∧
        ∀ α ∈ K, 0 < r α ∧ r α ≤ R ∧ reflectionExponent γ α+η < (1-a)*r α ∧
          r α*qH+g ≤ oneInsertionMomentCeiling γ α := by
  let p := reflectionExponent γ
  let β := oneInsertionMomentCeiling γ
  have hp (α : ℝ) (hαk : α ∈ K) : 0 < p α :=
    (residue_critical_order_bounds γ α hγ (hα α hαk).1 (hα α hαk).2).1
  have hβ (α : ℝ) (hαk : α ∈ K) : 0 < β α := by
    have hb : p α < β α := lt_min (lt_add_of_pos_right _ (by positivity))
      (residue_critical_order_bounds γ α hγ (hα α hαk).1 (hα α hαk).2).2
    exact (hp α hαk).trans hb
  have hpc : Continuous p := by unfold p reflectionExponent; fun_prop
  have hβc : Continuous β := by unfold β oneInsertionMomentCeiling reflectionExponent; fun_prop
  let t := fun α => (β α-p α-η)/β α
  have htc : ContinuousOn t K :=
    ((hβc.continuousOn.sub hpc.continuousOn).sub continuous_const.continuousOn).div
      hβc.continuousOn (fun α hαk => (hβ α hαk).ne')
  have hηt (α : ℝ) (hαk : α ∈ K) : η < t α := by
    have hc := (lt_div_iff₀ (by linarith only [hβ α hαk])).mp (hceil α hαk)
    apply (lt_div_iff₀ (hβ α hαk)).mpr
    linarith only [hc]
  obtain ⟨α₀,hα₀,hmin⟩ := hK.exists_isMinOn hn htc
  obtain ⟨a,hηa,hat₀⟩ := exists_between (hηt α₀ hα₀)
  have hat (α : ℝ) (hαk : α ∈ K) : a < t α := hat₀.trans_le (hmin hαk)
  have ha1 : a < 1 := by
    have ht1 : t α₀ < 1 := (div_lt_one (hβ α₀ hα₀)).mpr (by grind)
    exact hat₀.trans ht1
  have hden : 0 < 1-a := sub_pos.mpr ha1
  let low := fun α => (p α+η)/(1-a)
  have hlow (α : ℝ) (hαk : α ∈ K) : 0 < low α ∧ low α < β α := by
    refine ⟨div_pos (add_pos (hp α hαk) hη) hden,?_⟩
    have ht := (lt_div_iff₀ (hβ α hαk)).mp (hat α hαk)
    apply (div_lt_iff₀ hden).mpr
    change a*_ < _ at ht
    nlinarith only [ht]
  let r := fun α => (low α+β α)/2
  have hr (α : ℝ) (hαk : α ∈ K) : 0 < r α ∧ r α < β α ∧ p α+η < (1-a)*r α := by
    obtain ⟨hl0,hlβ⟩ := hlow α hαk
    have hrl : low α < r α := by dsimp [r]; linarith only [hlβ]
    refine ⟨hl0.trans hrl,by grind,?_⟩
    simpa only [mul_comm] using (div_lt_iff₀ hden).mp hrl
  have hrc : Continuous r := (hpc.add continuous_const).div_const (1-a) |>.add hβc |>.div_const 2
  obtain ⟨αδ,hαδ,hδmin⟩ := hK.exists_isMinOn hn (hβc.sub hrc).continuousOn
  let δ := β αδ-r αδ
  have hδ : 0 < δ := sub_pos.mpr (hr αδ hαδ).2.1
  have hδle (α : ℝ) (hαk : α ∈ K) : δ ≤ β α-r α := hδmin hαk
  obtain ⟨αM,hαM,hMmax⟩ := hK.exists_isMaxOn hn hrc.continuousOn
  let M := r αM
  have hM : 0 < M := (hr αM hαM).1
  have hrM (α : ℝ) (hαk : α ∈ K) : r α ≤ M := hMmax hαk
  let qH := 1+δ/(4*(M+1))
  have hqH : 1 < qH := lt_add_of_pos_right 1 (div_pos hδ (by positivity))
  let pH := Real.conjExponent qH
  have hpq : pH.HolderConjugate qH := (Real.HolderConjugate.conjExponent hqH).symm
  let g := δ/4
  let R := 4/γ^2-δ/2
  have hrR (α : ℝ) (hαk : α ∈ K) : r α ≤ R := by
    have hβbulk : β α ≤ 4/γ^2 := min_le_right _ _
    have hΔ := hδle α hαk
    dsimp [R]
    linarith only [hβbulk,hΔ,hδ]
  refine ⟨a,r,R,g,pH,qH,hηa,ha1,(hr α₀ hα₀).1.trans_le (hrR α₀ hα₀),
    by grind,by positivity,hpq,?_⟩
  intro α hαk
  refine ⟨(hr α hαk).1,hrR α hαk,(hr α hαk).2.2,?_⟩
  have hsmall : r α*(δ/(4*(M+1))) ≤ δ/4 := by
    have hd : 0 < 4*(M+1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    conv_rhs => equals δ*(M+1) => ring
    have hb := mul_le_mul_of_nonneg_right (hrM α hαk) hδ.le
    nlinarith only [hb,hδ]
  have hΔ := hδle α hαk
  grind

/-! A measurable code for the lifetime-marked reflection integral against locally finite chaos. -/

def stoppedReflectionIntegrand (γ : ℝ)
    (z : (ℝ≥0 × (BrownianPath × BrownianPath)) × ℝ) : ℝ≥0∞ :=
  if -(z.1.1 : ℝ) ≤ z.2 then
    ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1.2 z.2)) else 0

/-- Sum finite restrictions to disjoint shells, so the code is measurable on all input measures. -/
def stoppedReflectionMassCode (γ : ℝ)
    (z : (ℝ≥0 × (BrownianPath × BrownianPath)) × Measure ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ s, stoppedReflectionIntegrand γ (z.1,s)
    ∂(finiteRestrictionOnSet (translationShell n) z.2 : Measure ℝ)

theorem measurable_stoppedReflectionMassCode (γ : ℝ) :
    Measurable (stoppedReflectionMassCode γ) := by
  apply Measurable.tsum
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter
    (by
        exact Measurable.ite (measurableSet_le measurable_fst.fst.coe_nnreal_real.neg measurable_snd)
          ((measurable_uncurry_reflectionPairValue.comp
            (measurable_fst.snd.prodMk measurable_snd)).const_mul γ).exp.ennreal_ofReal measurable_const)).comp (measurable_fst.prodMk
    ((measurable_finiteRestrictionOnSet _ (measurableSet_translationShell n)).comp measurable_snd))

/-- On locally finite measures the measurable code is the literal stopped reflection integral. -/
theorem stoppedReflectionMassCode_eq (γ : ℝ) (τ : ℝ≥0)
    (B : BrownianPath × BrownianPath) (Z : Measure ℝ)
    (hfin : ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    stoppedReflectionMassCode γ ((τ,B),Z) = stoppedReflectionMass γ τ B Z := by
  have hshell (n : ℕ) :=
    lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hfin _ _)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell
    _ Z hshell).symm

/-! The exact exponential-maximum last-cut law for the canonical inward polar mass. -/

/-- The measurable exponential-height times stopped reflection-mass functional. -/
def williamsMassFunctional (γ : ℝ)
    (z : ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * z.1.1.1)) *
    stoppedReflectionMassCode γ ((z.1.1.2.1, (z.1.2,z.1.1.2.2)),z.2)

theorem measurable_williamsMassFunctional (γ : ℝ) :
    Measurable (williamsMassFunctional γ) := by
  apply ((measurable_fst.fst.fst.const_mul γ).exp.ennreal_ofReal).mul
  exact (measurable_stoppedReflectionMassCode γ).comp
    ((measurable_fst.fst.snd.fst.prodMk
      (measurable_fst.snd.prodMk measurable_fst.fst.snd.snd)).prodMk measurable_snd)

/-- On the conditioned-copy model the measurable functional is exactly `exp(γ m) J_m`,
with `J_m` the last-exit truncated reflection mass `DOZZ.twoSidedReflectionCutMass`. -/
theorem williamsMassFunctional_lastExit
    (γ m : ℝ) (qplus qminus : BrownianPath) (Z : Measure ℝ)
    (hfin : ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    williamsMassFunctional γ
      (((m,negativeConditionedLastExitSegment m qminus),qplus),Z) =
        ENNReal.ofReal (Real.exp (γ*m)) * twoSidedReflectionCutMass γ m
          (fun _ => (qplus,qminus)) (fun _ => Z) () := by
  change ENNReal.ofReal (Real.exp (γ*m)) * stoppedReflectionMassCode γ
    ((negativeLastExitTime qminus m,
      (qplus,stopBrownianPath qminus (negativeLastExitTime qminus m))),Z) = _
  rw [stoppedReflectionMassCode_eq γ _ _ _ hfin,
    stopped_reflection_mass_lastExit]

/-- The inward polar mass has the exponential-level Williams law of its last-exit truncated
conditioned reflection mass. All integrals retain their extended-real values. -/
theorem williams_polar_mass_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → BrownianPath)
    (hD : AEMeasurable D P) (hB : IsBrownianReal (fun t p => p t) (P.map D))
    (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun D Z P) (ν : ℝ) (hν : 0 < ν)
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw ν Qν) :
    P.map (fun ω => ∫⁻ t, (if 0 < t then ENNReal.ofReal
      (Real.exp (γ * (D ω (Real.toNNReal t) - ν * t))) else 0) ∂Z ω) =
      (((((brownianMaximumReferenceLaw ν).prod Qν).map
        (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
          (P.map Z)).map (williamsMassFunctional γ) := by
  let Y := fun ω => (Z ω).map
    (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))
  have hpair : AEMeasurable (fun ω => (williamsReversedMark ν (D ω),Y ω)) P :=
    ((williamsReversedMark_aemeasurable (P.map D) hB ν hν).comp_aemeasurable hD).prodMk (maximum_shift_lateral_law P D hD hB γ Z hZ hInd ν hν).1
  have heq : (fun ω => ∫⁻ t, (if 0 < t then ENNReal.ofReal
      (Real.exp (γ * (D ω (Real.toNNReal t) - ν * t))) else 0) ∂Z ω) =ᵐ[P]
      (fun ω => williamsMassFunctional γ (williamsReversedMark ν (D ω),Y ω)) := by
    filter_upwards [hZ.2.2.2.2.1, lateralGMC_singleton_ae P γ Z hZ 0] with ω hfin hzero
    have hYfin (a b : ℝ) : Y ω (Icc a b) < ⊤ := by
      have hm : Measurable (fun s : ℝ => s - (driftedBrownianMaximumTime ν (D ω) : ℝ)) := by fun_prop
      rw [show Y ω = (Z ω).map (· - (driftedBrownianMaximumTime ν (D ω) : ℝ)) from rfl,
        Measure.map_apply hm measurableSet_Icc]
      apply lt_of_le_of_lt (measure_mono ?_) (hfin
        (a + driftedBrownianMaximumTime ν (D ω))
        (b + driftedBrownianMaximumTime ν (D ω)))
      intro s hs
      change a ≤ s - driftedBrownianMaximumTime ν (D ω) ∧
        s - (driftedBrownianMaximumTime ν (D ω) : ℝ) ≤ b at hs
      exact ⟨by linarith, by linarith⟩
    rw [williams_polar_split γ ν (D ω) (Z ω) hzero]
    change _ = ENNReal.ofReal (Real.exp (γ * driftedBrownianMaximum ν (D ω))) *
      stoppedReflectionMassCode γ
        ((driftedBrownianMaximumTime ν (D ω),williamsSplitPaths ν (D ω)),Y ω)
    rw [stoppedReflectionMassCode_eq γ _ _ _ hYfin]
  rw [Measure.map_congr heq]
  change P.map (williamsMassFunctional γ ∘
    (fun ω => (williamsReversedMark ν (D ω),Y ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    (measurable_williamsMassFunctional γ).aemeasurable hpair]
  /- The marked Williams paths and the lateral chaos centered at the actual maximum have
the product law of an exponential level, two independent conditioned copies (the past
truncated at its last exit from that level), and the original lateral law. -/
  have hlaw :
      P.map (fun ω => (williamsReversedMark ν (D ω),
        (Z ω).map (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ)))) =
        ((((brownianMaximumReferenceLaw ν).prod Qν).map
          (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
            (P.map Z) := by
    let : IsProbabilityMeasure P := hZ.2.2.1
    let Y := fun ω => (Z ω).map
      (fun s => s - (driftedBrownianMaximumTime ν (D ω) : ℝ))
    obtain ⟨hY, hYlaw, hDY⟩ := maximum_shift_lateral_law P D hD hB γ Z hZ hInd ν hν
    have hW := williamsReversedMark_aemeasurable (P.map D) hB ν hν
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hW.comp_aemeasurable hD) hY).mp (hDY.comp₀ hD hY hW measurable_id.aemeasurable)
    change P.map (fun ω => (williamsReversedMark ν (D ω), Y ω)) =
      (P.map (williamsReversedMark ν ∘ D)).prod (P.map Y) at hmap
    rw [hmap, hYlaw, ← AEMeasurable.map_map_of_aemeasurable hW hD]
    have hlaw := williams_reversed_joint_law _ hB ν hν Qν hQν
    change (P.map D).map (williamsReversedMark ν) = _ at hlaw
    rw [hlaw]
  rw [hlaw]

/-! Williams' mass as a jointly measurable function of the level and reflection input. -/

def williamsCutMassCode (γ : ℝ)
    (p : ℝ × ((BrownianPath × BrownianPath) × Measure ℝ)) : ℝ≥0∞ :=
  stoppedReflectionMassCode γ
    ((negativeLastExitTime p.2.1.2 p.1,p.2.1),p.2.2)

theorem measurable_williamsCutMassCode (γ : ℝ) :
    Measurable (williamsCutMassCode γ) := (measurable_stoppedReflectionMassCode γ).comp
    (((measurable_negativeLastExitTime_joint.comp
      (measurable_fst.prodMk measurable_snd.fst.snd)).prodMk measurable_snd.fst).prodMk
      measurable_snd.snd)

theorem williamsCutMassCode_eq (γ m : ℝ)
    (B : BrownianPath × BrownianPath) (Z : Measure ℝ)
    (hfin : ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    williamsCutMassCode γ (m,(B,Z)) =
      twoSidedReflectionCutMass γ m (fun _ => B) (fun _ => Z) () := stoppedReflectionMassCode_eq γ _ B Z hfin

def williamsInputMassCode (γ : ℝ)
    (p : ℝ × ((BrownianPath × BrownianPath) × Measure ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ*p.1))*williamsCutMassCode γ p

theorem measurable_williamsInputMassCode (γ : ℝ) :
    Measurable (williamsInputMassCode γ) :=
  ((measurable_fst.const_mul γ).exp.ennreal_ofReal).mul
    (measurable_williamsCutMassCode γ)

/-! Regroup the Williams reference law as level times conditioned-pair/lateral input. -/

theorem williams_reference_input_law
    (γ ν : ℝ) (hν : 0 < ν) (Qν : Measure BrownianPath) [IsProbabilityMeasure Qν]
    (L : Measure (Measure ℝ)) [IsProbabilityMeasure L]
    (hfin : ∀ᵐ Z ∂L, ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    (((((brownianMaximumReferenceLaw ν).prod Qν).map
      (fun v => (v.1,negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod L).map
        (williamsMassFunctional γ) =
    ((brownianMaximumReferenceLaw ν).prod ((Qν.prod Qν).prod L)).map
      (williamsInputMassCode γ) := by
  let μ := brownianMaximumReferenceLaw ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let Raw := ((ℝ × BrownianPath) × BrownianPath) × Measure ℝ
  let R : Measure Raw := ((μ.prod Qν).prod Qν).prod L
  let mark := fun v : ℝ × BrownianPath => (v.1,negativeConditionedLastExitSegment v.1 v.2)
  have hmark : Measurable mark := measurable_fst.prodMk measurable_lastExitSegment_joint
  let H : Raw → ((ℝ × StoppedBrownianPath) × BrownianPath) × Measure ℝ :=
    Prod.map (Prod.map mark id) id
  conv_lhs => rhs; equals R.map H =>
    rw [← Measure.map_id (μ := Qν), Measure.map_prod_map _ _ hmark measurable_id,
      ← Measure.map_id (μ := L), Measure.map_prod_map _ _ (hmark.prodMap measurable_id) measurable_id]
    simp only [Measure.map_id]
    rfl
  rw [Measure.map_map (measurable_williamsMassFunctional γ) ((hmark.prodMap measurable_id).prodMap measurable_id)]
  let T : Raw → ℝ × ((BrownianPath × BrownianPath) × Measure ℝ) :=
    fun w => (w.1.1.1,((w.1.2,w.1.1.2),w.2))
  have hT : MeasurePreserving T R (μ.prod ((Qν.prod Qν).prod L)) := by
    exact ((MeasurePreserving.id μ).prod
      ((Measure.measurePreserving_swap (μ := Qν) (ν := Qν)).prod (MeasurePreserving.id L))).comp ((measurePreserving_prodAssoc μ (Qν.prod Qν) L).comp ((measurePreserving_prodAssoc μ Qν Qν).prod (MeasurePreserving.id L)))
  have he : (williamsMassFunctional γ ∘ H) =ᵐ[R]
      (williamsInputMassCode γ ∘ T) := by
    filter_upwards [((measurePreserving_snd (μ := (μ.prod Qν).prod Qν) (ν := L)).quasiMeasurePreserving.ae hfin)] with w hw
    simpa using williamsMassFunctional_lastExit γ _ _ _ _ hw ▸ congrArg _
      (williamsCutMassCode_eq γ _ _ _ hw).symm
  rw [Measure.map_congr he,← Measure.map_map (measurable_williamsInputMassCode γ)
    hT.measurable,hT.map_eq]

/-! The Williams reference law on the given source reflection witness. -/

theorem conditioned_pair_reference_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → BrownianPath × BrownianPath) (ν : ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν)
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw ν Qν) :
    P.map B = Qν.prod Qν := by
  let : IsProbabilityMeasure P := isProbabilityMeasure_of_twoSidedConditioned hB
  simpa [Prod.eta,isNegativeConditionedBrownianLaw_eq ν hB.1.2 hQν,isNegativeConditionedBrownianLaw_eq ν hB.2.1.2 hQν] using (indepFun_iff_map_prod_eq_prod_map_map hB.1.1 hB.2.1.1).mp hB.2.2

theorem williams_source_input_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ α : ℝ) (hα : α < Q γ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z)
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw (Q γ-α) Qν) :
    (((((brownianMaximumReferenceLaw (Q γ-α)).prod Qν).map
      (fun v => (v.1,negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
        (P.map Z)).map (williamsMassFunctional γ) =
    ((brownianMaximumReferenceLaw (Q γ-α)).prod P).map
      (fun q => ENNReal.ofReal (Real.exp (γ*q.1))*
        twoSidedReflectionCutMass γ q.1 B Z q.2) := by
  have lateral_law_locally_finite : ∀ᵐ μ ∂P.map Z, ∀ a b : ℝ, μ (Icc a b) < ⊤ := by
    have hn (n : ℕ) : ∀ᵐ μ ∂P.map Z, μ (Icc (-(n : ℝ)) n) < ⊤ := by
      apply (ae_map_iff hData.2.1.2.2.2.1 ?_).mpr
      · exact hData.2.1.2.2.2.2.1.mono fun ω hω => hω _ _
      · exact measurableSet_lt (Measure.measurable_coe measurableSet_Icc) measurable_const
    filter_upwards [ae_all_iff.mpr hn] with μ hμ
    intro a b
    obtain ⟨n,hn⟩ := exists_nat_ge (max |a| |b|)
    apply lt_of_le_of_lt (measure_mono ?_) (hμ n)
    grind
  let : IsProbabilityMeasure P := hData.2.1.2.2.1
  let : IsProbabilityMeasure Qν := hQν.2.1
  have hZm := hData.2.1.2.2.2.1
  let : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZm).mpr inferInstance
  let μ := brownianMaximumReferenceLaw (Q γ-α)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα)
  let pair := fun ω => (B ω,Z ω)
  have hp := (aemeasurable_of_twoSidedConditioned hData.1).prodMk hZm
  rw [williams_reference_input_law γ _ (sub_pos.mpr hα) Qν _
    (lateral_law_locally_finite)]
  conv_lhs => rhs; rhs; rw [← conditioned_pair_reference_law P B _ hData.1 Qν hQν, ← (indepFun_iff_map_prod_eq_prod_map_map
        (aemeasurable_of_twoSidedConditioned hData.1) hZm).mp hData.2.2]
  have heq := hp.ae_eq_mk
  have hInput : (μ.prod P).map (fun q : ℝ × Ω => (q.1,pair q.2)) = μ.prod (P.map pair) := by
    have heq' := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae heq
    have hlift : (fun q : ℝ × Ω => (q.1,pair q.2)) =ᵐ[μ.prod P]
        (fun q => (q.1,hp.mk pair q.2)) := heq'.mono fun q hq => Prod.ext rfl hq
    rw [Measure.map_congr hlift,Measure.map_congr heq,
      ← Measure.map_id (μ := μ),Measure.map_prod_map _ _ measurable_id hp.measurable_mk]
    simp only [Measure.map_id]
    rfl
  have hInp : AEMeasurable (fun q : ℝ × Ω => (q.1,pair q.2)) (μ.prod P) :=
    measurable_fst.aemeasurable.prodMk
      (hp.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)
  rw [← hInput,AEMeasurable.map_map_of_aemeasurable
    (measurable_williamsInputMassCode γ).aemeasurable hInp]
  apply Measure.map_congr
  filter_upwards [((measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae
    hData.2.1.2.2.2.2.1)] with q hq
  exact congrArg _
    (williamsCutMassCode_eq γ _ _ _ hq)

/-! Compact copied tests built from the literal locally C1 multiplier family. -/

/-! The localized original insertion law with the literal copied multiplier. -/

theorem localized_copied_singular_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (Family : ℂ → Set (ℂ → ℝ))
    (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound)
    (z : ℂ) (hzk : z ∈ K) (hz : 2 ≤ ‖z‖) (F : ℂ → ℝ) (hF : F ∈ Family z)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (χ : BoundedContinuousFunction ℂ ℝ) (hχc : HasCompactSupport (χ : ℂ → ℝ))
    (hχ0 : ∀ x, 0 ≤ χ x) (hχs : tsupport (χ : ℂ → ℝ) ⊆ Metric.ball 0 (min radius 1))
    (β : ℝ) (hβ : 0 ≤ β) :
    P.map (fun ω => ∫⁻ y, ENNReal.ofReal (χ (y-z)*F y) *
      (ENNReal.ofReal ‖y-z‖)^(-β) ∂M ω) =
    (P.prod P).map (fun q => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
      ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x) *
        (ENNReal.ofReal ‖x‖)^(-β) ∂N q.1) := by
  /- Localizing inside the common C1 neighborhood produces the exact compact test used
in the copied singular law; global continuity of the original multiplier is unnecessary. -/
  have localized_translated_test :
      ∃ g : BoundedContinuousFunction ℂ ℝ, HasCompactSupport g ∧
        (∀ x, g x = χ x * F (z+x) * Real.exp (-(γ^2+4)*Real.log (normPlus (z+x)))) ∧
        (∀ x, 0 ≤ g x) ∧ tsupport g ⊆ Metric.ball 0 1 := by
    let V : ℂ → ℝ := fun x => Real.exp (-(γ^2+4)*Real.log (normPlus (z+x)))
    have hV : Continuous V :=
      (((continuous_const.max (continuous_const.add continuous_id).norm).log
        (fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).const_mul
          (-(γ^2+4))).rexp
    let G : ℂ → ℝ := fun x => χ x * (F (z+x)*V x)
    have hs : tsupport G ⊆ tsupport χ := tsupport_mul_subset_left
    have hsu : tsupport G ⊆ Metric.ball 0 (2*radius) := by
      intro x hx
      have hn : ‖x‖ < min radius 1 := by simpa using hχs (hs hx)
      have hr := hFamily.1
      simpa using hn.trans_le ((min_le_left _ _).trans (by linarith))
    have hGc :=
      (χ.continuous.continuousOn.mul (((hFamily.2.2.2.2 z hzk F hF).2.2.2.1.continuousOn.comp (continuous_const.add continuous_id).continuousOn (by
        intro x hx
        simpa using hx)).mul hV.continuousOn)).continuous_of_tsupport_subset
        Metric.isOpen_ball hsu
    have hGs : HasCompactSupport G := hχc.mul_right
    let hb := hGc.bounded_above_of_compact_support hGs
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup G hGc hb.choose hb.choose_spec, hGs, ?_, ?_, ?_⟩
    · intro x
      change χ x * (F (z+x)*V x) = _
      ring
    · intro x
      exact mul_nonneg (hχ0 x) (mul_nonneg
        ((hFamily.2.2.2.2 z hzk F hF).2.1 (z+x)).1 (Real.exp_nonneg _))
    · exact hs.trans (hχs.trans (Metric.ball_subset_ball (min_le_right _ _)))
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨g,hgc,hgeq,hg0,hgs⟩ := localized_translated_test
  let C := ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let A := fun ω => ∫⁻ y, ENNReal.ofReal (χ (y-z)*F y) *
    ENNReal.ofReal ‖y-z‖^(-β) ∂M ω
  let B := fun q : Ω × Ω => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
    ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x) *
      (ENNReal.ofReal ‖x‖)^(-β) ∂N q.1
  have hFn := (hFamily.2.2.2.2 z hzk F hF).2.1
  have hFm := (hFamily.2.2.2.2 z hzk F hF).1
  have hsrc (y : ℂ) : g (y-z)*Real.exp ((γ^2+4)*Real.log (normPlus y)) = χ (y-z)*F y := by
    simp only [hgeq, add_sub_cancel, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, mul_one]
  have htgt (x : ℂ) (n nb : ℝ) :
      g x*Real.exp (γ*localPinCoefficient z x*(nb-n)) =
      Real.exp (-γ^2*Real.log ‖z‖)*(χ x*copiedMultiplier z γ n nb F x) := by
    by_cases hx : χ x = 0
    · simp [hgeq, hx, zero_mul, mul_zero]
    · have hn : normPlus (z+x) = ‖z+x‖ := by
        have hx' := hχs (subset_tsupport (χ : ℂ → ℝ) (by assumption))
        have hxnorm : ‖x‖ ≤ 1 := (show ‖x‖ < min radius 1 from by
          simpa using hx').le.trans (min_le_right _ _)
        have hh := norm_sub_norm_le z (z+x)
        simp only [sub_add_cancel_left,norm_neg] at hh
        exact max_eq_right (by linarith)
      rw [hgeq, hn]
      unfold copiedMultiplier
      simp only [mul_assoc]
      rw [← Real.exp_add]
      simp only [mul_comm (Real.exp (-γ^2*Real.log ‖z‖)), mul_assoc, ← Real.exp_add]
      congr 2
      ring_nf
  have hAm : AEMeasurable A P := by
    have hk : Measurable (fun y => ENNReal.ofReal (χ (y-z)*F y) *
        ENNReal.ofReal ‖y-z‖^(-β)) := by fun_prop
    exact (Measure.measurable_lintegral hk).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)
  have hpin : Measurable (fun ω => Xc ω z 0) :=
    (hc.1 0).comp (measurable_id.prodMk measurable_const)
  let θ : Ω × Ω → ℝ × ℝ := fun q => (Xc q.1 z 0,Xc q.2 z 0)
  have hθ : Measurable θ := (hpin.comp measurable_fst).prodMk (hpin.comp measurable_snd)
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hY' := isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst _ hY
  have hN' := isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst _ hY γ _ hN
  have hk : Measurable (fun p : (ℝ × ℝ) × ℂ =>
      ENNReal.ofReal (χ p.2*copiedMultiplier z γ p.1.1 p.1.2 F p.2)*
        (ENNReal.ofReal ‖p.2‖)^(-β)) := by
    unfold copiedMultiplier localPinCoefficient
    fun_prop
  have hBm : AEMeasurable B (P.prod P) :=
    ((((hpin.comp measurable_snd).const_mul γ).sub_const _).exp.ennreal_ofReal).aemeasurable.mul
      (gmc_parameter_lintegral_aemeasurable (P.prod P) _ hY' γ hγ hγ2
        (N ∘ Prod.fst) hN' θ hθ.aemeasurable _ hk)
  have hl := copied_compact_singular_law P X Xc hX hc hm z hz γ hγ hγ2
    M hM N hN g hgc hg0 hgs β hβ
  have hleft (ω : Ω) :
      C * (∫⁻ y, ENNReal.ofReal (g (y-z)) * ENNReal.ofReal ‖y-z‖^(-β) *
        ENNReal.ofReal (Real.exp ((γ^2+4)*Real.log (normPlus y))) ∂M ω) = C*A ω := by
    congr 1
    apply lintegral_congr
    intro y
    rw [mul_right_comm, ← ENNReal.ofReal_mul (hg0 _), hsrc]
  have hright (q : Ω × Ω) :
      ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
        (∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal ‖x‖^(-β) * ENNReal.ofReal
          (Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) ∂N q.1) = C*B q := by
    have hi : (∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal ‖x‖^(-β) * ENNReal.ofReal
        (Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) ∂N q.1) =
        C * ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x) *
          ENNReal.ofReal ‖x‖^(-β) ∂N q.1 := by
      rw [← lintegral_const_mul' C _ hCt]
      apply lintegral_congr
      intro x
      rw [mul_right_comm, ← ENNReal.ofReal_mul (hg0 _), htgt,
        ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    exact hi ▸ mul_left_comm _ _ _
  change P.map (fun ω => C * _) = _ at hl
  simp only [hleft,hright] at hl
  have hcancel := congrArg (fun μ : Measure ℝ≥0∞ => μ.map (fun t => C⁻¹*t)) hl
  have hInv : Measurable (C⁻¹*·) := measurable_const.mul measurable_id
  rw [AEMeasurable.map_map_of_aemeasurable hInv.aemeasurable (hAm.const_mul C),
    AEMeasurable.map_map_of_aemeasurable hInv.aemeasurable (hBm.const_mul C)] at hcancel
  change P.map (fun ω => C⁻¹*(C*A ω)) =
    (P.prod P).map (fun q => C⁻¹*(C*B q)) at hcancel
  simpa only [ENNReal.inv_mul_cancel_left hC0 hCt] using hcancel

/-! The five literal masses in the localized one-insertion comparison. -/

def localizedOriginal {Ω : Type*} (M : Ω → Measure ℂ)
    (χ F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (χ (y-z)*F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α) ∂M ω

def localizedCopy {Ω : Type*} (N : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (χ F : ℂ → ℝ) (z : ℂ) (γ α : ℝ) (q : Ω × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
    ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x)*
      (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1

def canonicalLeading {Ω : Type*} (N : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (f : ℝ) (z : ℂ) (γ α : ℝ) (q : Ω × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
    localSingularMass N (fun _ => 1) 0 γ α q.1

def originalAnnular {Ω : Type*} (M : Ω → Measure ℂ)
    (F : ℂ → ℝ) (z : ℂ) (γ α δ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ y in Metric.ball z 1 \ Metric.ball z δ,
    ENNReal.ofReal (F y)*(ENNReal.ofReal ‖y-z‖)^(-γ*α) ∂M ω

def copiedRemainder {Ω : Type*} (N : Ω → Measure ℂ)
    (Xc : Ω → ℂ → ℝ → ℝ) (F : ℂ → ℝ) (z : ℂ) (γ α ρ : ℝ) (q : Ω × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
    (∫⁻ x in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal
      |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x-
        F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)+
  ENNReal.ofReal (F z*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
    (∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (ρ/4),
      (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)

/-! Joint measurability of the actual copied insertion error. -/

theorem copied_error_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (z : ℂ) (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (F : ℂ → ℝ) (hF : Measurable F) (α ρ : ℝ) :
    AEMeasurable (fun q =>
      ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
        ∫⁻ x in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal
          |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x -
            F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)
      (P.prod P) := by
  let : IsProbabilityMeasure P := hX.1
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hpin := (hc.1 0).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω => z)))
  let θ : Ω × Ω → ℝ × ℝ := fun q => (Xc q.1 z 0,Xc q.2 z 0)
  let k := fun p : (ℝ × ℝ) × ℂ => ENNReal.ofReal
    |copiedMultiplier z γ p.1.1 p.1.2 F p.2-F z*Real.exp (-4*Real.log ‖z‖)| *
      (ENNReal.ofReal ‖p.2‖)^(-γ*α)
  have hk : Measurable k := by
    unfold k copiedMultiplier localPinCoefficient
    fun_prop
  have hmass : AEMeasurable (fun q =>
      ∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
        |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x-
          F z*Real.exp (-4*Real.log ‖z‖)| * ENNReal.ofReal ‖x‖^(-γ*α) ∂N q.1) (P.prod P) := by
    convert gmc_parameter_lintegral_aemeasurable _ _ (isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst _ hY) γ hγ hγ2
      _ (isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst _ hY γ _ hN) θ ((hpin.comp measurable_fst).prodMk (hpin.comp measurable_snd)).aemeasurable _ (hk.indicator (measurable_snd Metric.isOpen_ball.measurableSet)) using 1
    funext q
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    rfl
  fun_prop

/-! Measurability of the literal copied localized insertion mass. -/

theorem localized_copied_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (z : ℂ) (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (F χ : ℂ → ℝ) (hF : Measurable F) (hχ : Measurable χ) (α : ℝ) :
    AEMeasurable (fun q : Ω × Ω =>
      ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
        ∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x)*
          (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1) (P.prod P) := by
  let : IsProbabilityMeasure P := hX.1
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hpin := (hc.1 0).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω => z)))
  let k := fun p : (ℝ × ℝ) × ℂ => ENNReal.ofReal
    (χ p.2*copiedMultiplier z γ p.1.1 p.1.2 F p.2)*
      (ENNReal.ofReal ‖p.2‖)^(-γ*α)
  have hm := gmc_parameter_lintegral_aemeasurable (P.prod P) _ (isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst _ hY) γ hγ hγ2
    (N ∘ Prod.fst) (isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst _ hY γ _ hN) (fun q => (Xc q.1 z 0,Xc q.2 z 0)) ((hpin.comp measurable_fst).prodMk (hpin.comp measurable_snd)).aemeasurable k (by
      unfold k copiedMultiplier localPinCoefficient
      fun_prop)
  fun_prop

/-! Actual law, measurability and pointwise comparisons for the one-insertion localization. -/

theorem localized_insertion_comparison_data
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (Family : ℂ → Set (ℂ → ℝ))
    (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound)
    (z : ℂ) (hzk : z ∈ K) (hz : 2 ≤ ‖z‖) (F : ℂ → ℝ) (hF : F ∈ Family z)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (α ρ : ℝ) (hα : 0 ≤ α) (hρ : 0 < ρ) (hρR : ρ ≤ min radius 1)
    (χ : BoundedContinuousFunction ℂ ℝ) (hχc : HasCompactSupport χ)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχs : tsupport χ ⊆ Metric.ball 0 ρ)
    (hχone : ∀ x ∈ Metric.closedBall 0 (ρ/4), χ x = 1) :
    P.map (localizedOriginal M χ F z γ α) =
        (P.prod P).map (localizedCopy N Xc χ F z γ α) ∧
    AEMeasurable (localizedOriginal M χ F z γ α) P ∧
    AEMeasurable (localizedCopy N Xc χ F z γ α) (P.prod P) ∧
    AEMeasurable (originalAnnular M F z γ α (ρ/4)) P ∧
    AEMeasurable (copiedRemainder N Xc F z γ α ρ) (P.prod P) ∧
    (∀ᵐ ω ∂P, localizedOriginal M χ F z γ α ω ≤ localSingularMass M F z γ α ω ∧
      localSingularMass M F z γ α ω ≤ localizedOriginal M χ F z γ α ω+
        originalAnnular M F z γ α (ρ/4) ω) ∧
    (∀ᵐ q ∂P.prod P, localizedCopy N Xc χ F z γ α q ≤
        canonicalLeading N Xc (F z) z γ α q+copiedRemainder N Xc F z γ α ρ q ∧
      canonicalLeading N Xc (F z) z γ α q ≤
        localizedCopy N Xc χ F z γ α q+copiedRemainder N Xc F z γ α ρ q) := by
  let : IsProbabilityMeasure P := hX.1
  have hFm := (hFamily.2.2.2.2 z hzk F hF).1
  have hF0 (x : ℂ) := (hFamily.2.2.2.2 z hzk F hF).2.1 x |>.1
  have hχzero (x : ℂ) (hx : x ∉ Metric.ball 0 ρ) :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχs h))
  have hone (x : ℂ) (hx : x ∈ Metric.ball 0 (ρ/4)) :=
    hχone x (Metric.ball_subset_closedBall hx)
  have hρ1 := hρR.trans (min_le_right _ _)
  have hLm : AEMeasurable (localizedOriginal M χ F z γ α) P := by
    have hk : Measurable (fun y => ENNReal.ofReal (χ (y-z)*F y)*
      ENNReal.ofReal ‖y-z‖^(-γ*α)) := by fun_prop
    have h := (Measure.measurable_lintegral hk).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)
    unfold localizedOriginal
    simpa only [Function.comp_def] using h
  refine ⟨?_,hLm,localized_copied_mass_aemeasurable P X Xc hX hc γ hγ hγ2 z N hN
    F χ hFm χ.continuous.measurable α,(by
      have hk : Measurable (fun y => ENNReal.ofReal (F y)*ENNReal.ofReal ‖y-z‖^(-γ*α)) := by fun_prop
      have hd : MeasurableSet (Metric.ball z 1 \ Metric.ball z (ρ/4)) :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have h := (Measure.measurable_lintegral (hk.indicator hd)).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)
      unfold originalAnnular
      simpa only [lintegral_indicator hd,Function.comp_def] using h),(copied_error_mass_aemeasurable P X Xc hX hc γ hγ hγ2 z N hN F hFm α ρ).add (prefactored_annular_remainder_aemeasurable P X Xc hX hc γ hγ hγ2
    z (F z) α (ρ/4) N hN),ae_of_all P ?_,ae_of_all (P.prod P) ?_⟩
  · unfold localizedCopy localizedOriginal
    simpa only [neg_mul] using localized_copied_singular_law P X Xc hX hc hm γ hγ hγ2 M hM
      K Family radius supBound derivBound lowerBound hFamily z hzk hz F hF N hN
      χ hχc (fun x => (hχ x).1) (hχs.trans (Metric.ball_subset_ball hρR)) _ (mul_nonneg hγ.le hα)
  · intro ω
    exact original_localized_mass_comparison M z γ α _ ρ hρ1 F hFm χ hχ hχzero hone ω
  · intro q
    have hi : localSingularMass N (fun _ => 1) 0 γ α q.1 =
        ∫⁻ x in Metric.ball 0 1, ENNReal.ofReal ‖x‖^(-γ*α) ∂N q.1 := by
      simp only [localSingularMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ENNReal.ofReal_one, one_mul, sub_zero, ENNReal.rpow_eq_pow]
      rfl
    simpa only [localizedCopy,canonicalLeading,copiedRemainder,hi] using prefactored_copied_localization_comparison _ z
      (by linarith) γ α _ _ _ ρ
      (by linarith) hρ1 F hFm hF0 χ hχ hχzero hone

/-! The canonical translated singular mass has the exponential-maximum last-cut law. -/

/-- The genuine translated equator chaos has the exact `exp(γ M) J_M` law. The reference
functional is measurable on all inputs and equals the literal last-cut mass
`DOZZ.twoSidedReflectionCutMass` on locally finite lateral measures. The exponential level,
conditioned copies and lateral law are independent. -/
theorem translated_canonical_williams_mass_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (z : ℂ) (γ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Q γ)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw (Q γ - α) Qν) :
    let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
    let Z := fun ω => lateralProjectedGMC γ (originRadialPath Uc ω) (N ω)
    P.map (localSingularMass N (fun _ => 1) 0 γ α) =
      (((((brownianMaximumReferenceLaw (Q γ - α)).prod Qν).map
        (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
          (P.map Z)).map (williamsMassFunctional γ) := by
  let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
  let A := originRadialPath Uc
  let D := fun ω => radialPositiveHalf (A ω)
  let Z := fun ω => lateralProjectedGMC γ (A ω) (N ω)
  have hU := translated_field_isEquatorGFF P X Xc hX hc z
  have hcU := translated_field_circleAverage P X Xc hX hc z
  have hcontU := translated_circle_continuous P Xc hcont z
  have hA := originRadialPath_aemeasurable P _ Uc hcU hcontU
  have hDB := radialPositiveHalf_map_isBrownian P A hA (originRadialPath_isBrownian P _ Uc hU hcU hcontU).1
  have hAZ := lateralProjectedGMC_indep P _ Uc hU hcU
    (translated_circle_jointMeasurable Xc hm z) hcontU γ hγ hγ2 N hN
  refine Measure.map_congr ?_ ▸ williams_polar_mass_law P D (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) hDB γ Z (translated_lateral_isLateralGMCOf P X Xc hX hc hm hcont z γ hγ hγ2 N hN) (hAZ.comp continuous_radialPositiveHalf.measurable measurable_id) (Q γ - α)
    (sub_pos.mpr hα) Qν hQν
  filter_upwards [translated_canonical_singular_mass_polar P X Xc hX hc
    z γ α hγ hγ2 N hN A] with ω hω
  rw [hω]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, ite_eq_left ht]
    congr 4
    change A ω (Real.toNNReal t : ℝ) = A ω t
    rw [Real.coe_toNNReal t ht.le]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-! The translated canonical mass expressed using the original reflection witness. -/

theorem actual_cut_mass_joint_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Set.Icc a b) < ⊤) :
    AEMeasurable (fun q : ℝ × Ω => twoSidedReflectionCutMass γ q.1 B Z q.2) (μ.prod P) := by
  have hpair := hB.prodMk hZ
  apply ((measurable_williamsCutMassCode γ).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
    (hpair.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))).congr
  filter_upwards [((measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hfin)] with q hq
  exact williamsCutMassCode_eq γ _ _ _ hq

/-! The canonical leading mass has the prefactored Williams law on the source witness. -/

theorem prefactored_source_williams_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Set.Icc a b) < ⊤)
    (S : Ω → ℝ≥0∞) (hS : AEMeasurable S P) :
    AEMeasurable (fun q =>
      (S q.2.2*twoSidedReflectionCutMass γ q.1 B Z q.2.1)*
        ENNReal.ofReal (Real.exp (γ*q.1))) (μ.prod (P.prod P)) := by
  have hProj := (measurePreserving_fst (μ := P) (ν := P)).comp
    (measurePreserving_snd (μ := μ) (ν := P.prod P))
  have hCut : AEMeasurable (fun q : ℝ × (Ω × Ω) =>
      twoSidedReflectionCutMass γ q.1 B Z q.2.1) (μ.prod (P.prod P)) := by
    apply ((measurable_williamsCutMassCode γ).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      ((hB.prodMk hZ).comp_quasiMeasurePreserving hProj.quasiMeasurePreserving))).congr
    filter_upwards [hProj.quasiMeasurePreserving.ae hfin] with q hq
    exact williamsCutMassCode_eq γ _ _ _ hq
  fun_prop

theorem prefactored_canonical_source_williams_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (z : ℂ) (γ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Q γ)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z)
    (S : Ω → ℝ≥0∞) (hS : AEMeasurable S P) :
    (P.prod P).map (fun q => S q.2*localSingularMass N (fun _ => 1) 0 γ α q.1) =
      ((brownianMaximumReferenceLaw (Q γ-α)).prod (P.prod P)).map
        (fun q => (S q.2.2*twoSidedReflectionCutMass γ q.1 B Z q.2.1)*
          ENNReal.ofReal (Real.exp (γ*q.1))) := by
  have translated_canonical_source_williams_law :
      P.map (localSingularMass N (fun _ => 1) 0 γ α) =
        ((brownianMaximumReferenceLaw (Q γ-α)).prod P).map
          (fun q => ENNReal.ofReal (Real.exp (γ*q.1))*
            twoSidedReflectionCutMass γ q.1 B Z q.2) := by
    let Qν := P.map (fun ω => (B ω).1)
    have hQν := hData.1.1.2
    have hl := translated_canonical_williams_mass_law P X Xc hX hc hm hcont
      z γ α hγ hγ2 hα N hN Qν hQν
    dsimp only at hl
    rw [isLateralGMCOf_map_eq P P γ _ Z (translated_lateral_isLateralGMCOf P X Xc hX hc hm hcont
      z γ hγ hγ2 N hN) hData.2.1] at hl
    exact hl.trans (williams_source_input_law P γ α hα B Z hData Qν hQν)
  let : IsProbabilityMeasure P := hX.1
  let μ := brownianMaximumReferenceLaw (Q γ-α)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα)
  let mass := localSingularMass N (fun _ => 1) 0 γ α
  let g := fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*q.1))*
    twoSidedReflectionCutMass γ q.1 B Z q.2
  have hB := aemeasurable_of_twoSidedConditioned hData.1
  have hZ := hData.2.1.2.2.2.1
  have hfin := hData.2.1.2.2.2.2.1
  have hprod := independent_product_law P (μ.prod P) mass g S (localSingularMass_aemeasurable P
    (translatedField X Xc z) (translated_field_isEquatorGFF P X Xc hX hc z)
    γ hγ hγ2 N hN (fun _ => 1) measurable_const 0 α) (((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable.mul
    (actual_cut_mass_joint_aemeasurable P μ γ B Z hB hZ hfin)) hS (translated_canonical_source_williams_law)
  let F := fun q : ℝ × (Ω × Ω) => (S q.2.2*twoSidedReflectionCutMass γ q.1 B Z q.2.1)*
    ENNReal.ofReal (Real.exp (γ*q.1))
  have hProj := (measurePreserving_fst (μ := P) (ν := P)).comp
    (measurePreserving_snd (μ := μ) (ν := P.prod P))
  have hCut : AEMeasurable (fun q : ℝ × (Ω × Ω) =>
      twoSidedReflectionCutMass γ q.1 B Z q.2.1) (μ.prod (P.prod P)) := by
    apply ((measurable_williamsCutMassCode γ).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      ((hB.prodMk hZ).comp_quasiMeasurePreserving hProj.quasiMeasurePreserving))).congr
    filter_upwards [hProj.quasiMeasurePreserving.ae hfin] with q hq
    exact williamsCutMassCode_eq γ _ _ _ hq
  have hT := measurePreserving_prodAssoc μ P P
  rw [← hT.map_eq,AEMeasurable.map_map_of_aemeasurable (hT.map_eq ▸ (((hS.comp_quasiMeasurePreserving
      ((measurePreserving_snd (μ := P) (ν := P)).comp
        (measurePreserving_snd (μ := μ) (ν := P.prod P))).quasiMeasurePreserving).mul hCut).mul ((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable)) hT.aemeasurable]
  convert hprod using 1
  congr 1
  funext q
  ac_rfl

/-! Power decay of the three scalar Williams remainder terms. -/

/-- The strict cut choices make every scalar Williams error decay at the prescribed rate. -/
theorem log_cut_error_powers_le (γ a x p r η D K L : ℝ)
    (hγ : γ ≠ 0) (hx : 1 ≤ x) (hη : 0 < η) (ha : η < a)
    (hr : 0 < r) (hpr : p+η < (1-a)*r)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    x^(-p)*(D*Real.exp (-γ*(a*Real.log x/γ))) + x^(-r)*(K+L) +
      (x*Real.exp (-γ*(a*Real.log x/γ)))^(-r)*L ≤
        (D+K+2*L)*x^(-p-η) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [show Real.exp (-γ*(a*Real.log x/γ)) = x^(-a) by
      rw [Real.rpow_def_of_pos hx0]
      congr 1
      field_simp]
  conv_lhs => lhs; lhs; equals D*x^(-p-a) =>
    simp [mul_left_comm, ← Real.rpow_add hx0, sub_eq_add_neg]
  conv_lhs => rhs; lhs; equals x^(-(1-a)*r) =>
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hp1 : x^(-p-a) ≤ x^(-p-η) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have ha0 : 0 < a := hη.trans ha
  have hp2 : x^(-r) ≤ x^(-p-η) :=
    Real.rpow_le_rpow_of_exponent_le hx (by nlinarith only [hpr,ha0,hr])
  have hp3 : x^(-(1-a)*r) ≤ x^(-p-η) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hp1 hD
  have h2 := mul_le_mul_of_nonneg_right hp2 (add_nonneg hK hL)
  have h3 := mul_le_mul_of_nonneg_right hp3 hL
  linarith

/-! The scalar Williams model tail, with its moment and last-cut inputs explicit. -/

theorem williams_model_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ × Ω → ℝ) (J : Ω → ℝ) (Jc : ℝ → Ω → ℝ)
    (hJ : Measurable J) (hJ0 : ∀ ω, 0 ≤ J ω)
    (ν γ η a r D K : ℝ) (hν : 0 < ν) (hγ : 0 < γ)
    (hη : 0 < η) (ha : η < a) (hr : 0 < r)
    (hpr : 2*ν/γ+η < (1-a)*r) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hJp : Integrable (J ·^(2*ν/γ)) P)
    (hJr : Integrable (J ·^r) P)
    (hJrK : (∫ ω, J ω^r ∂P) ≤ K)
    (hJcm : ∀ c : ℝ, 0 ≤ c → Measurable (Jc c))
    (hJc0 : ∀ c : ℝ, 0 ≤ c → ∀ ω, 0 ≤ Jc c ω)
    (hJcp : ∀ c : ℝ, 0 ≤ c → Integrable (Jc c ·^(2*ν/γ)) P)
    (hJcr : ∀ c : ℝ, 0 ≤ c → Integrable (Jc c ·^r) P)
    (hJcrK : ∀ c : ℝ, 0 ≤ c → (∫ ω, Jc c ω^r ∂P) ≤ K)
    (hupper : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, A q ≤ J q.2)
    (hlower : ∀ c : ℝ, 0 ≤ c →
      ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, c ≤ q.1 → Jc c q.2 ≤ A q)
    (hgap : ∀ c : ℝ, 0 ≤ c → (∫ ω, J ω^(2*ν/γ) ∂P)-
      (∫ ω, Jc c ω^(2*ν/γ) ∂P) ≤ D*Real.exp (-γ*c)) :
    ∀ x : ℝ, 1 ≤ x →
      |(((brownianMaximumReferenceLaw ν).prod P) {q | x < A q*Real.exp (γ*q.1)}).toReal-
        x^(-(2*ν/γ))*(∫ ω, J ω^(2*ν/γ) ∂P)| ≤ (D+3*K)*x^(-(2*ν/γ)-η) := by
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ha0 : 0 < a := hη.trans ha
  let c := a*Real.log x/γ
  have hc := div_nonneg (mul_nonneg ha0.le (Real.log_nonneg hx)) hγ.le
  have hpr' : 2*ν/γ ≤ r := by nlinarith only [hpr,ha0,hr,hη]
  have ht := truncated_williams_tail_error P A J (Jc c) hJ (hJcm c hc)
    hJ0 (hJc0 c hc) ν γ x c r D hν hγ hx0 hD hpr' hJp (hJcp c hc) hJr (hJcr c hc)
    hupper (hlower c hc) (hgap c hc)
  have hrate := log_cut_error_powers_le γ a x _ r η D K K
    hγ.ne' hx hη ha hr hpr hD hK hK
  have hXr : 0 ≤ x^(-r) := Real.rpow_nonneg hx0.le _
  have hXc : 0 ≤ (x*Real.exp (-γ*c))^(-r) := Real.rpow_nonneg (by positivity) _
  have hjc := hJcrK c hc
  have hb : x^(-(2*ν/γ))*(D*Real.exp (-γ*c)) +
      x^(-r)*((∫ ω, J ω^r ∂P)+(∫ ω, Jc c ω^r ∂P)) +
        (x*Real.exp (-γ*c))^(-r)*(∫ ω, Jc c ω^r ∂P) ≤
      x^(-(2*ν/γ))*(D*Real.exp (-γ*c)) + x^(-r)*(K+K) +
        (x*Real.exp (-γ*c))^(-r)*K := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hJrK hjc) hXr
    linarith only [h1,(mul_le_mul_of_nonneg_left hjc hXc)]
  have heq : D+K+2*K = D+3*K := by ring
  linarith

/-! Apply the scalar Williams estimate to actual extended-real chaos masses. -/

theorem williams_ennreal_model_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ × Ω → ℝ≥0∞) (J : Ω → ℝ≥0∞) (Jc : ℝ → Ω → ℝ≥0∞)
    (hJ : AEMeasurable J P) (hJcm : ∀ c, AEMeasurable (Jc c) P)
    (hJcle : ∀ c ω, Jc c ω ≤ J ω)
    (ν γ η a r D K : ℝ) (hν : 0 < ν) (hγ : 0 < γ)
    (hη : 0 < η) (ha : η < a) (hr : 0 < r)
    (hpr : 2*ν/γ+η < (1-a)*r) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hJp : (∫⁻ ω, J ω^(2*ν/γ) ∂P) < ⊤)
    (hJr : (∫⁻ ω, J ω^r ∂P) < ⊤)
    (hJrK : (∫⁻ ω, J ω^r ∂P).toReal ≤ K)
    (hupper : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, A q ≤ J q.2)
    (hlower : ∀ c : ℝ, 0 ≤ c →
      ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, c ≤ q.1 → Jc c q.2 ≤ A q)
    (hgap : ∀ c : ℝ, 0 ≤ c → (∫⁻ ω, J ω^(2*ν/γ) ∂P).toReal-
      (∫⁻ ω, Jc c ω^(2*ν/γ) ∂P).toReal ≤ D*Real.exp (-γ*c)) :
    ∀ x : ℝ, 1 ≤ x →
      |(((brownianMaximumReferenceLaw ν).prod P)
          {q | ENNReal.ofReal x < A q*ENNReal.ofReal (Real.exp (γ*q.1))}).toReal-
        x^(-(2*ν/γ))*(∫⁻ ω, J ω^(2*ν/γ) ∂P).toReal| ≤
          (D+3*K)*x^(-(2*ν/γ)-η) := by
  let μ := brownianMaximumReferenceLaw ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hp : 0 < 2*ν/γ := by positivity
  have hJf : ∀ᵐ ω ∂P, J ω ≠ ⊤ := by
    have hf := ae_lt_top' (hJ.pow_const r) hJr.ne
    filter_upwards [hf] with ω hω
    intro ht
    rw [ht,ENNReal.top_rpow_of_pos hr] at hω
    exact lt_irrefl _ hω
  obtain ⟨f,hfm,hf0,hfe,hfMom⟩ := nonnegative_moment_version P J hJ hJf
  have hJcf (c : ℝ) :=
    hJf.mono fun ω hω => ne_top_of_le_ne_top hω (hJcle c ω)
  choose fc hfcm hfc0 hfce hfcMom using
    fun c : ℝ => nonnegative_moment_version P (Jc c) (hJcm c) (hJcf c)
  have hJcMom (c s : ℝ) (hs : 0 ≤ s) :
      (∫⁻ ω, Jc c ω^s ∂P) ≤ ∫⁻ ω, J ω^s ∂P :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (hJcle c ω) hs
  have hJcp (c : ℝ) :=
    (hJcMom c _ hp.le).trans_lt hJp
  have hJcr (c : ℝ) :=
    (hJcMom c r hr.le).trans_lt hJr
  have hfp := hfMom _ hp.le hJp
  have hfr := hfMom r hr.le hJr
  have hAfinite : ∀ᵐ q ∂μ.prod P, A q ≠ ⊤ := by
    have hj := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hJf
    filter_upwards [hupper,hj] with q hq hjq
    exact ne_top_of_le_ne_top hjq hq
  have hlower' (c : ℝ) (hc : 0 ≤ c) :
      ∀ᵐ q ∂μ.prod P, c ≤ q.1 → fc c q.2 ≤ (A q).toReal := by
    filter_upwards [hlower c hc,hAfinite,((measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae (hfce c))] with q hq hAf heq
    intro hlevel
    exact heq ▸ ENNReal.toReal_mono hAf (hq hlevel)
  have hfgap (c : ℝ) (hc : 0 ≤ c) :
      (∫ ω, f ω^(2*ν/γ) ∂P)-(∫ ω, fc c ω^(2*ν/γ) ∂P) ≤ D*Real.exp (-γ*c) := by
    rw [hfp.2,(hfcMom c _ hp.le (hJcp c)).2]
    exact hgap c hc
  have hmodel := williams_model_tail_bound P (fun q => (A q).toReal) f fc hfm hf0
    ν γ η a r D K hν hγ hη ha hr hpr hD hK hfp.1 hfr.1
    (hfr.2 ▸ hJrK) (fun c _ => hfcm c) (fun c _ => hfc0 c)
    (fun c _ => (hfcMom c _ hp.le (hJcp c)).1)
    (fun c _ => (hfcMom c r hr.le (hJcr c)).1) (fun c _ => (by
      exact (hfcMom c r hr.le (hJcr c)).2 ▸ (ENNReal.toReal_mono hJr.ne (hJcMom c r hr.le)).trans hJrK))
    (by
      filter_upwards [hupper,((measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hJf),((measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hfe)] with q hq hjq heq
      exact heq ▸ ENNReal.toReal_mono hjq hq) hlower' hfgap
  intro x hx
  have hevent : {q : ℝ × Ω | ENNReal.ofReal x < A q*ENNReal.ofReal (Real.exp (γ*q.1))}
      =ᵐ[μ.prod P] {q | x < (A q).toReal*Real.exp (γ*q.1)} := by
    filter_upwards [hAfinite] with q hq
    apply propext
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_lt_top hq.lt_top ENNReal.ofReal_lt_top).ne,
      ENNReal.toReal_ofReal (zero_le_one.trans hx),ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [measure_congr hevent]
  exact hfp.2.symm ▸ hmodel x hx

/-! Uniform improved moments of the actual copied insertion error. -/

/-! The actual copied multiplier and localization remainders have one uniform moment bound. -/

theorem total_copied_remainder_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : IsCompact K) (hz : ∀ z ∈ K, 2 ≤ ‖z‖)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family K Family radius supBound derivBound lowerBound)
    (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ min radius 1)
    (A Amax g R pH qH : ℝ) (hg : 0 < g) (hR : 0 < R)
    (hRbulk : R < 4/γ^2) (hpq : pH.HolderConjugate qH) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ F ∈ Family z,
      ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N →
      ∀ α r : ℝ, 0 ≤ α → α ≤ A → |α-1/γ| ≤ Amax → 0 < r → r ≤ R →
        r*qH+g ≤ 4/γ^2 → r*qH+g ≤ 2/γ*(Q γ-(α-1/γ)) →
      let E := fun q =>
        ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
          (∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
            |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x-
              F z*Real.exp (-4*Real.log ‖z‖)| * ENNReal.ofReal ‖x‖^(-γ*α) ∂N q.1)+
        ENNReal.ofReal (F z*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
          (∫⁻ x in Metric.ball 0 1 \ Metric.ball (0 : ℂ) (ρ/4),
            (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)
      AEMeasurable E (P.prod P) ∧ (∫⁻ q, E q^r ∂P.prod P) ≤ C := by
  have actual_copied_multiplier_error_uniform :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ F ∈ Family z,
        ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N →
        ∀ α r : ℝ, |α-1/γ| ≤ Amax → 0 < r → r*qH+g ≤ 4/γ^2 →
          r*qH+g ≤ 2/γ*(Q γ-(α-1/γ)) → r*pH ≤ (R*pH) →
        (∫⁻ u : Ω × Ω,
          (ENNReal.ofReal (Real.exp (γ*Xc u.2 z 0-γ^2*Real.log ‖z‖)) *
            ∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
              |copiedMultiplier z γ (Xc u.1 z 0) (Xc u.2 z 0) F x -
                F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N u.1)^r
          ∂P.prod P) ≤ C := by
    let : IsProbabilityMeasure P := hX.1
    have hfst := measurePreserving_fst (μ := P) (ν := P)
    have hX' := isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst X hX
    have hM' := isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst X hX γ M hM
    obtain ⟨L,hL,hEnv⟩ := complete_envelope_moment_uniform_compact (P.prod P)
      K hK hz γ derivBound supBound (R*pH) hFamily.2.2.1 hFamily.2.1 (mul_pos hR hpq.pos)
    obtain ⟨D,hD,hMass⟩ := uniform_correlated_improved_charge_moment _
      _ hX' γ hγ hγ2 _ hM' ρ hρ
      (hρR.trans (min_le_right _ _)) Amax g hg pH qH hpq L hL
    refine ⟨D,hD,?_⟩
    intro z hzk F hF N hN α r hα hr hbulk hins hrR
    have hzn := hz z hzk
    let A : Ω × Ω → ℝ := (Xc ·.1 z 0)
    let B : Ω × Ω → ℝ := (Xc ·.2 z 0)
    let C : Ω × Ω → ℝ := fun qH =>
      (derivBound+supBound*(pinCorrectionEnvelope z γ (A qH) (B qH)+4))*
        Real.exp (pinCorrectionEnvelope z γ (A qH) (B qH)+4)
    let S : Ω × Ω → ℝ := fun qH => Real.exp (γ*B qH-γ^2*Real.log ‖z‖)
    let E : Ω × Ω → ℝ≥0∞ := fun qH => ENNReal.ofReal (S qH*C qH)
    have hd := hFamily.2.2.1
    have hpin : Measurable (fun ω => Xc ω z 0) :=
      (hc.1 0).comp (measurable_id.prodMk measurable_const)
    have hA : Measurable A := hpin.comp measurable_fst
    have hB : Measurable B := hpin.comp measurable_snd
    have hD : Measurable (fun qH => pinCorrectionEnvelope z γ (A qH) (B qH)) := by
      exact ((continuous_abs.measurable.comp (hB.sub hA)).const_mul _).add_const _
    have hCm := (((hD.add_const 4).const_mul supBound).const_add derivBound).mul
      (hD.add_const 4).exp
    have hSm : Measurable S := ((hB.const_mul γ).sub_const _).exp
    have hpinL := offCenter_pin_law P X Xc hX hc z hzn
    have hAL := hpinL.comp hfst.hasLaw
    have hBL := hpinL.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
    have hAm : (∫ u, A u ∂P.prod P) = 0 := by
      simpa using hAL.integral_eq
    have hBm : (∫ u, B u ∂P.prod P) = 0 := by
      simpa using hBL.integral_eq
    have hAv : variance A (P.prod P) = 2*Real.log ‖z‖ := by
      simpa only [A, Function.comp_def, variance_id_gaussianReal,
        Real.coe_toNNReal _ (offCenter_pin_variance_pos z hzn).le] using hAL.variance_eq
    have hBv : variance B (P.prod P) = 2*Real.log ‖z‖ := by
      simpa only [B, Function.comp_def, variance_id_gaussianReal,
        Real.coe_toNNReal _ (offCenter_pin_variance_pos z hzn).le] using hBL.variance_eq
    have hY := translated_field_isEquatorGFF P X Xc hX hc z
    have hm := hMass _ (N ∘ Prod.fst) (isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst _ hY) (isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst _ hY γ _ hN) α r hα hr hbulk hins E (hSm.mul hCm).ennreal_ofReal.aemeasurable (hEnv z hzk A B hAL.hasGaussianLaw hBL.hasGaussianLaw hAm hBm hAv hBv
      (r*pH) (mul_pos hr hpq.pos) hrR)
    apply le_trans (lintegral_mono fun u => ?_) hm
    apply ENNReal.rpow_le_rpow _ hr.le
    have he := copied_multiplier_error_mass_le K Family radius supBound derivBound
      lowerBound hFamily z hzk hzn F hF γ α (A u) (B u) ρ hγ.ne' hρR (N u.1)
    simpa only [E, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc, S, C, A, B,
      Function.comp_def] using mul_le_mul' (le_refl _) he
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨D,hD,hError⟩ := actual_copied_multiplier_error_uniform
  have hδ : 0 < ρ/4 := by positivity
  obtain ⟨L,hL,hAnn⟩ := prefactored_annular_remainder_moment_uniform P X Xc hX hc
    γ hγ hγ2 M hM K hK hz _ A supBound R hδ (by grind) hFamily.2.1 hR hRbulk
  have htwo : (2 : ℝ≥0∞)^R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hR.le (by norm_num)
  refine ⟨2^R*(D+L),ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr htwo)
    (ENNReal.add_lt_top.mpr ⟨hD,hL⟩),?_⟩
  intro z hzk F hF N hN α r hα hαA hαmax hr hrR hbulk hins
  dsimp only
  let E₁ := fun q : Ω × Ω =>
    ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
      (∫⁻ x in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal
        |copiedMultiplier z γ (Xc q.1 z 0) (Xc q.2 z 0) F x-
          F z*Real.exp (-4*Real.log ‖z‖)| * (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)
  let E₂ := fun q : Ω × Ω =>
    ENNReal.ofReal (F z*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
      (∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 (ρ/4),
        (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)
  obtain ⟨hFm,hFb,_,_,_⟩ := hFamily.2.2.2.2 z hzk F hF
  have hFz : 0 ≤ F z ∧ F z ≤ supBound := ⟨(hFb z).1,
    (le_abs_self (F z)).trans (hFb z).2⟩
  have hE₁ := copied_error_mass_aemeasurable P X Xc hX hc γ hγ hγ2 z N hN F hFm α ρ
  have hE₂ := prefactored_annular_remainder_aemeasurable P X Xc hX hc
    γ hγ hγ2 z (F z) α (ρ/4) N hN
  change AEMeasurable E₁ _ at hE₁
  change AEMeasurable E₂ _ at hE₂
  refine ⟨hE₁.add hE₂,?_⟩
  refine le_trans (lintegral_mono fun q => ennreal_rpow_add_le_uniform_order_cap _ _ r R hr.le hrR) ?_
  rw [lintegral_const_mul' _ _ htwo,lintegral_add_right' _ (hE₂.pow_const r)]
  exact mul_le_mul' le_rfl (add_le_add (hError z hzk F hF N hN α r hαmax hr hbulk hins
    (mul_le_mul_of_nonneg_right hrR hpq.pos.le)) (hAnn z hzk _ hFz.1 hFz.2 N hN α r hα hαA hr hrR))

end DOZZ.Proofs
