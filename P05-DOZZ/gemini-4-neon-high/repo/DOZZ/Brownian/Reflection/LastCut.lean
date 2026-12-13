/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.Statements.Brownian.TwoSidedReflectionCutMass
public import DOZZ.Brownian.ReflectionMassMeasurability
public import DOZZ.Brownian.MeasureTranslationFinite
public import DOZZ.Brownian.ReflectionLastCutShift
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import DOZZ.Brownian.Williams.StoppedPaths
import Mathlib.Topology.Hom.ContinuousEval

/-! # The last-cut estimate for the two-sided reflection mass -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- The retained cut mass never exceeds the full mass. -/
theorem twoSidedReflectionCutMass_le_mass {Ω : Type*} (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    twoSidedReflectionCutMass γ c B Z ω ≤ twoSidedReflectionMass γ B Z ω :=
  lintegral_mono fun _ => by dsimp only; split_ifs <;> [exact le_rfl; exact zero_le]

/-- The retained cut mass contains the initial positive unit block. -/
theorem initialUnitBlockMass_le_cutMass {Ω : Type*} (γ c : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    initialUnitBlockMass γ (B ω).1 (Z ω) ≤ twoSidedReflectionCutMass γ c B Z ω :=
  lintegral_mono fun t => by
    dsimp only
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · have hcut : -((negativeLastExitTime (B ω).2 c : ℝ)) ≤ t :=
        (neg_nonpos.2 (NNReal.coe_nonneg _)).trans ht.1
      simp only [ht, hcut, and_self, dite_true, ite_true, twoSidedConditionedValue, le_rfl]
    · simp [ht]

/-- The joined value of a pair of entrance paths is jointly measurable in the pair and the signed
time. -/
theorem measurable_uncurry_reflectionPairValue :
    Measurable (Function.uncurry reflectionPairValue) := by
  classical
  have heval : Measurable (fun z : ℝ≥0 × BrownianPath => z.2 z.1) :=
    (continuous_eval.comp continuous_swap).measurable
  have hm : Measurable (fun z : (BrownianPath × BrownianPath) × ℝ =>
      if 0 ≤ z.2 then z.1.1 ⟨max z.2 0, le_max_right _ _⟩
      else z.1.2 ⟨max (-z.2) 0, le_max_right _ _⟩) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (heval.comp (by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
        ((⟨max z.2 0, le_max_right _ _⟩ : ℝ≥0), z.1.1)))
      (heval.comp (by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
        ((⟨max (-z.2) 0, le_max_right _ _⟩ : ℝ≥0), z.1.2)))
  refine hm.congr (funext fun z => ?_)
  change (if 0 ≤ z.2 then z.1.1 ⟨max z.2 0, _⟩ else z.1.2 ⟨max (-z.2) 0, _⟩) =
    if hs : 0 ≤ z.2 then z.1.1 ⟨z.2, hs⟩ else z.1.2 ⟨-z.2, by linarith⟩
  by_cases hs : 0 ≤ z.2 <;> [simp [hs]; simp [hs, max_eq_left (by linarith : 0 ≤ -z.2)]]

/-- Integrating against a measure that is finite on every translation shell is the sum of the
integrals against the finite restrictions to the shells. -/
theorem lintegral_eq_tsum_finiteRestrictionOnSet_translationShell
    (f : ℝ → ℝ≥0∞) (μ : Measure ℝ) (hfin : ∀ n : ℕ, μ (translationShell n) < ⊤) :
    ∫⁻ s, f s ∂μ =
      ∑' n : ℕ, ∫⁻ s, f s ∂(finiteRestrictionOnSet (translationShell n) μ : Measure ℝ) := by
  have hdecomp : Measure.sum (fun n => μ.restrict (translationShell n)) = μ := by
    rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint measurableSet_translationShell,
      translationShell_iUnion, Measure.restrict_univ]
  conv_lhs => rw [← hdecomp]
  rw [lintegral_sum_measure]
  exact tsum_congr fun n => by simp [finiteRestrictionOnSet, hfin n]

/-- The cut mass is almost everywhere measurable for a.e.-measurable inputs whose lateral
measure is almost surely finite on bounded intervals. -/
theorem twoSidedReflectionCutMass_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ c : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    AEMeasurable (fun ω => twoSidedReflectionCutMass γ c B Z ω) P := by
  let f : (BrownianPath × BrownianPath) × ℝ → ℝ≥0∞ := fun z =>
    if -((negativeLastExitTime z.1.2 c : ℝ)) ≤ z.2 then
      ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1 z.2)) else 0
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_le (measurable_negativeLastExitTime_joint.comp
        (measurable_const.prodMk (measurable_snd.comp measurable_fst))).coe_nnreal_real.neg measurable_snd)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul measurable_uncurry_reflectionPairValue)))
      measurable_const
  have hsum : AEMeasurable (fun ω => ∑' n : ℕ,
      ∫⁻ s, f (B ω, s) ∂(finiteRestrictionOnSet (translationShell n) (Z ω) : Measure ℝ)) P :=
    AEMeasurable.tsum fun n =>
      ((measurable_lintegral_finiteMeasure_parameter hfm).comp (measurable_fst.prodMk
        ((measurable_finiteRestrictionOnSet _ (measurableSet_translationShell n)).comp
          measurable_snd))).comp_aemeasurable (hB.prodMk hZ)
  refine hsum.congr (hfin.mono fun ω hω => ?_)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell (fun s => f (B ω, s)) (Z ω)
    fun n => (measure_mono (translationShell_subset_window n)).trans_lt (hω _ _)).symm

/-- A finite negative moment forces almost-sure positivity. -/
theorem ae_pos_of_lintegral_rpow_neg_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {w : ℝ} (hw : 0 < w)
    (h : (∫⁻ ω, X ω ^ (-w) ∂P) < ⊤) : ∀ᵐ ω ∂P, 0 < X ω :=
  (ae_lt_top' (hX.pow_const _) h.ne).mono fun ω hω => by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ X ω) with h0 | hpos
    · rw [← h0, ENNReal.zero_rpow_of_neg (by linarith)] at hω; exact absurd hω (lt_irrefl _)
    · exact hpos

/-- A finite positive moment forces almost-sure finiteness. -/
theorem ae_lt_top_of_lintegral_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {q : ℝ} (hq : 0 < q)
    (h : (∫⁻ ω, X ω ^ q ∂P) < ⊤) : ∀ᵐ ω ∂P, X ω < ⊤ :=
  (ae_lt_top' (hX.pow_const _) h.ne).mono fun ω hω =>
    lt_top_iff_ne_top.2 fun htop => by rw [htop, ENNReal.top_rpow_of_pos hq] at hω; exact lt_irrefl _ hω

/-- The last-cut bound `DOZZ.reflectionMass_lastCut_bound`, from the lateral inverse unit
moments. -/
theorem reflectionMass_lastCut_bound_of_inverse
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (Kν Kp : Set ℝ)
    (hKν : IsCompact Kν) (hKp : IsCompact Kp)
    (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν ∈ Kν,
      0 < ν ∧ IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν ∈ Kν, IndepFun (B ν) Z P)
    (hp : ∀ p ∈ Kp, 0 < p ∧ p < 4 / γ ^ 2)
    (hinv : ∀ v : ℝ, 0 < v → (∫⁻ ω, (Z ω (Icc 0 1)) ^ (-v) ∂P) < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ν ∈ Kν, ∀ p ∈ Kp, ∀ c : ℝ, 0 ≤ c →
        0 ≤
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) p ∂P).toReal -
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionCutMass γ c (B ν) Z ω) p ∂P).toReal ∧
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) p ∂P).toReal -
          (∫⁻ ω, ENNReal.rpow (twoSidedReflectionCutMass γ c (B ν) Z ω) p ∂P).toReal ≤
            C * Real.exp (-γ * c) := by
  rcases Kν.eq_empty_or_nonempty with rfl | hKν0
  · exact ⟨0, le_rfl, fun _ h => h.elim⟩
  rcases Kp.eq_empty_or_nonempty with rfl | hKp0
  · exact ⟨0, le_rfl, fun _ _ _ h => h.elim⟩
  have hP : IsProbabilityMeasure P := hZ.2.2.1
  set ν₁ := sInf Kν; set ν₂ := sSup Kν; set p₁ := sInf Kp; set p₂ := sSup Kp
  have hν₁ : 0 < ν₁ := (hB ν₁ (hKν.sInf_mem hKν0)).1
  have hνb : ∀ ν ∈ Kν, ν₁ ≤ ν ∧ ν ≤ ν₂ := fun _ h => ⟨csInf_le hKν.bddBelow h, le_csSup hKν.bddAbove h⟩
  have hpb : ∀ p ∈ Kp, p₁ ≤ p ∧ p ≤ p₂ := fun _ h => ⟨csInf_le hKp.bddBelow h, le_csSup hKp.bddAbove h⟩
  have hp₁ : 0 < p₁ := (hp p₁ (hKp.sInf_mem hKp0)).1
  set M : ℝ := 4 / γ ^ 2
  have hp₂M : p₂ < M := (hp p₂ (hKp.sSup_mem hKp0)).2
  have hM1 : 1 < M := by
    rw [show M = 4 / γ ^ 2 from rfl, lt_div_iff₀ (by positivity)]
    nlinarith [pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero]
  have hden : 0 < M - p₂ + 1 := by linarith
  have hfrac : M / (M - p₂ + 1) < M := by rw [div_lt_iff₀ hden]; nlinarith
  set r : ℝ := max ((1 + M) / 2) ((M / (M - p₂ + 1) + M) / 2)
  have hr1 : 1 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrM : r < M := max_lt (by linarith) (by linarith)
  have hrfrac : M / (M - p₂ + 1) < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set r' : ℝ := r / (r - 1)
  have hr'0 : 0 < r' := div_pos (by linarith) (by linarith)
  set sTop : ℝ := max p₂ ((p₂ - 1) * r')
  have hsTop : sTop < M := max_lt hp₂M <| by
    rcases le_or_gt p₂ 1 with h | h
    · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hr'0.le]
    · rw [show r' = r / (r - 1) from rfl, mul_div_assoc', div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ hden] at hrfrac; linarith
  have hsTop0 : 0 < sTop := (hp₁.trans_le (hpb p₁ (hKp.sInf_mem hKp0)).2).trans_le (le_max_left _ _)
  set wTop : ℝ := max 1 ((1 - p₁) * r')
  have hwTop0 : 0 < wTop := one_pos.trans_le (le_max_left _ _)
  obtain ⟨CJ, hCJ, hCJb⟩ := twoSidedReflectionMass_rpow_lintegral_le_compact P γ ν₁ ν₂ sTop hγ hν₁ hsTop0 hsTop Z hZ
  have hZfinIoc : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤ :=
    hZ.2.2.2.2.1.mono fun ω hω a b => (measure_mono Ioc_subset_Icc_self).trans_lt (hω a b)
  obtain ⟨CD, hCD, hCDb⟩ := positiveLateralMass_rpow_lintegral_le_compact_drift P γ ν₁ ν₂ r
    hγ hν₁ (by linarith) Z hZ.2.2.2.1 hZfinIoc _
    (lateralGMC_interval_nonnegative_moment_finite P γ Z hZ 0 1 r (by linarith) hrM)
    fun n => by
      have h := lateralGMC_interval_moment_translation_eq P γ Z hZ 0 1 r (n : ℝ)
      simp only [zero_add, add_comm (1 : ℝ)] at h; exact h.le
  obtain ⟨C0, hC0, hC0b⟩ := initialUnitBlockMass_inverse_moment_le P γ ν₂ wTop hγ hwTop0 Z
    hZ.2.2.2.1 hZ.2.2.2.2.1
  set CI : ℝ≥0∞ := 1 + C0 * ∫⁻ ω, (Z ω (Icc 0 1)) ^ (-wTop) ∂P
  have hCI : CI < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hC0 (hinv wTop hwTop0)⟩
  set A : ℝ≥0∞ := ENNReal.ofReal p₂ * (CD ^ (1 / r) * (max CI CJ) ^ (1 / r'))
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCD.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (max_lt hCI hCJ).ne))
  refine ⟨max CJ.toReal A.toReal, le_max_of_le_left ENNReal.toReal_nonneg, fun ν hν p hpK c hc => ?_⟩
  obtain ⟨hν0, hBν⟩ := hB ν hν
  have hνr := hνb ν hν; have hpr := hpb p hpK; have hp0 : 0 < p := (hp p hpK).1
  set J : Ω → ℝ≥0∞ := fun ω => twoSidedReflectionMass γ (B ν) Z ω
  set Jc : Ω → ℝ≥0∞ := fun ω => twoSidedReflectionCutMass γ c (B ν) Z ω
  have hJm : AEMeasurable J P := twoSidedReflectionMass_aemeasurable_of_lateral P γ (B ν) Z
    (aemeasurable_of_twoSidedConditioned hBν) hZ
  have hJcm : AEMeasurable Jc P := twoSidedReflectionCutMass_aemeasurable P γ c (B ν) Z
    (aemeasurable_of_twoSidedConditioned hBν) hZ.2.2.2.1 hZ.2.2.2.2.1
  have hJpCJ : (∫⁻ ω, J ω ^ p ∂P) ≤ CJ :=
    hCJb ν hνr.1 hνr.2 p hp0.le (hpr.2.trans (le_max_left _ _)) (B ν) hBν (hInd ν hν)
  have hJp : (∫⁻ ω, J ω ^ p ∂P) < ⊤ := hJpCJ.trans_lt hCJ
  have hJcle : (∫⁻ ω, Jc ω ^ p ∂P) ≤ ∫⁻ ω, J ω ^ p ∂P :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (twoSidedReflectionCutMass_le_mass γ c (B ν) Z ω) hp0.le
  have hJcp : (∫⁻ ω, Jc ω ^ p ∂P) < ⊤ := hJcle.trans_lt hJp
  refine ⟨sub_nonneg.2 (ENNReal.toReal_mono hJp.ne hJcle), ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [mul_zero, Real.exp_zero, mul_one]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans ((ENNReal.toReal_mono hCJ.ne hJpCJ).trans (le_max_left _ _))
  · set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-γ * c))
    set D : Ω → ℝ≥0∞ := fun ω => positiveLateralMass γ (negativeConditionedPostLastExitPath c (B ν ω).2)
      (lastExitReflectedMeasure c (B ν) Z ω)
    have hIndDZ : IndepFun (fun ω => (B ν ω).2) Z P := (hInd ν hν).comp measurable_snd measurable_id
    have hpost : AEMeasurable (fun ω => negativeConditionedPostLastExitPath c (B ν ω).2) P :=
      (measurable_negativeConditionedPostLastExitPath c).comp_aemeasurable hBν.2.1.1
    have hrefl := (lastExitReflectedMeasure_law_independent P γ c (B ν) Z hBν.2.1.1 hZ hIndDZ).1
    have hDm : AEMeasurable D P := positiveLateralMass_aemeasurable_of_finite P γ _ _ hpost hrefl <|
      hZ.2.2.2.2.1.mono fun ω hω a b => by
        unfold lastExitReflectedMeasure
        rw [Measure.map_apply (by fun_prop) measurableSet_Ioc]
        refine (measure_mono fun s hs => ?_).trans_lt
          (hω (-b - (negativeLastExitTime (B ν ω).2 c : ℝ)) (-a - (negativeLastExitTime (B ν ω).2 c : ℝ)))
        simp only [mem_preimage, mem_Ioc] at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hDr : (∫⁻ ω, D ω ^ r ∂P) ≤ CD := by
      have hlaw := postLastExit_reflectedJointLaw_eq P ν γ c (B ν) Z hBν.2.1 hν0 hcpos hZ (hInd ν hν)
      let pair₁ : Ω → BrownianPath × Measure ℝ := fun ω =>
        (negativeConditionedPostLastExitPath c (B ν ω).2, lastExitReflectedMeasure c (B ν) Z ω)
      let pair₂ : Ω → BrownianPath × Measure ℝ := fun ω => ((B ν ω).2, Z ω)
      let F : BrownianPath × Measure ℝ → ℝ≥0∞ := fun z => (positiveLateralMass γ z.1 z.2) ^ r
      have hpair₂ : AEMeasurable pair₂ P := hBν.2.1.1.prodMk hZ.2.2.2.1
      have hloc : ∀ᵐ z ∂(P.map pair₂), LocallyFiniteOnTranslationWindows z.2 :=
        (ae_map_iff hpair₂ (measurableSet_locallyFiniteOnTranslationWindows.preimage measurable_snd)).2
          (hZ.2.2.2.2.1.mono fun ω hω n => hω _ _)
      have hF : AEMeasurable F (P.map pair₂) :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          (positiveLateralMass_aemeasurable_of_finite (P.map pair₂) γ Prod.fst Prod.snd
            measurable_fst.aemeasurable measurable_snd.aemeasurable <|
            hloc.mono fun z hz a b => by
              obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
              exact (measure_mono fun x hx =>
                ⟨by linarith [hx.1, neg_abs_le a, (le_max_left |a| |b|).trans hn],
                 by linarith [hx.2, le_abs_self b, (le_max_right |a| |b|).trans hn]⟩).trans_lt (hz n))
      have hF' : AEMeasurable F (P.map pair₁) := by
        change AEMeasurable F (P.map (fun ω => _)); rw [hlaw]; exact hF
      have heq : (∫⁻ ω, D ω ^ r ∂P) = ∫⁻ ω, (positiveLateralMass γ (B ν ω).2 (Z ω)) ^ r ∂P := by
        calc (∫⁻ ω, F (pair₁ ω) ∂P) = ∫⁻ z, F z ∂P.map pair₁ := (lintegral_map' hF' (hpost.prodMk hrefl)).symm
          _ = ∫⁻ z, F z ∂P.map pair₂ := by change (∫⁻ z, F z ∂P.map (fun ω => _)) = _; rw [hlaw]
          _ = ∫⁻ ω, F (pair₂ ω) ∂P := lintegral_map' hF hpair₂
      rw [heq]; exact hCDb ν hνr.1 hνr.2 _ hBν.2.1 hIndDZ
    have hblock := hC0b ν hνr.2 (fun ω => (B ν ω).1) hBν.1 ((hInd ν hν).comp measurable_fst measurable_id)
    have hblockm : AEMeasurable (fun ω => initialUnitBlockMass γ (B ν ω).1 (Z ω)) P :=
      initialUnitBlockMass_aemeasurable P γ _ Z hBν.1.1 hZ.2.2.2.1 hZ.2.2.2.2.1
    have hJcpos : ∀ᵐ ω ∂P, 0 < Jc ω :=
      (ae_pos_of_lintegral_rpow_neg_lt_top hblockm hwTop0
        (hblock.trans_lt (ENNReal.mul_lt_top hC0 (hinv wTop hwTop0)))).mono fun ω hω =>
        hω.trans_le (initialUnitBlockMass_le_cutMass γ c (B ν) Z ω)
    have hsplit : ∀ ω, J ω = Jc ω + k * D ω := fun ω => by
      rw [twoSidedReflectionMass_eq_cut_add_tail γ c (B ν) Z ω,
        twoSidedReflectionTailMass_eq_postLastExit_entranceMass γ c (B ν) Z ω]; rfl
    set G : Ω → ℝ≥0∞ := fun ω => if p ≤ 1 then Jc ω else J ω
    have hGm : AEMeasurable G P := by by_cases hp1 : p ≤ 1 <;> simpa [G, hp1]
    have hpoint : ∀ᵐ ω ∂P, J ω ^ p ≤ Jc ω ^ p + ENNReal.ofReal p * k * (D ω * G ω ^ (p - 1)) := by
      filter_upwards [hJcpos, ae_lt_top_of_lintegral_rpow_lt_top hJm hp0 hJp,
        ae_lt_top_of_lintegral_rpow_lt_top hDm (by linarith) (hDr.trans_lt hCD)] with ω hpos hfin hdfin
      have hJcfin : Jc ω < ⊤ := (by rw [hsplit ω]; exact le_self_add : Jc ω ≤ J ω).trans_lt hfin
      have hkd : k * D ω < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdfin
      set a := (Jc ω).toReal; set e := (k * D ω).toReal
      have ha : 0 < a := ENNReal.toReal_pos hpos.ne' hJcfin.ne
      have he : 0 ≤ e := ENNReal.toReal_nonneg
      have hJeq : J ω = ENNReal.ofReal (a + e) := by
        rw [hsplit ω, ← ENNReal.ofReal_toReal hJcfin.ne, ← ENNReal.ofReal_toReal hkd.ne,
          ENNReal.ofReal_add ha.le he]
      rw [hJeq, ENNReal.ofReal_rpow_of_pos (by linarith)]
      by_cases hp1 : p ≤ 1
      · have hR : Jc ω ^ p + ENNReal.ofReal p * k * (D ω * G ω ^ (p - 1)) =
            ENNReal.ofReal (a ^ p + p * e * a ^ (p - 1)) := by
          simp only [G, hp1, ite_true]
          rw [show ENNReal.ofReal p * k * (D ω * Jc ω ^ (p - 1)) =
              ENNReal.ofReal p * (k * D ω) * Jc ω ^ (p - 1) by ring,
            ← ENNReal.ofReal_toReal hJcfin.ne, ← ENNReal.ofReal_toReal hkd.ne,
            ENNReal.ofReal_add (Real.rpow_nonneg ha.le _) (mul_nonneg (mul_nonneg hp0.le he) (Real.rpow_nonneg ha.le _)),
            ENNReal.ofReal_mul (mul_nonneg hp0.le he), ENNReal.ofReal_mul hp0.le,
            ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos ha]
        rw [hR]; exact ENNReal.ofReal_le_ofReal (by linarith [real_rpow_add_increment_le_subunit a e p ha he hp0 hp1])
      · have hp1' : 1 ≤ p := (not_le.1 hp1).le
        have hR : Jc ω ^ p + ENNReal.ofReal p * k * (D ω * G ω ^ (p - 1)) =
            ENNReal.ofReal (a ^ p + p * e * (a + e) ^ (p - 1)) := by
          simp only [G, hp1, ite_false]
          rw [show ENNReal.ofReal p * k * (D ω * J ω ^ (p - 1)) =
              ENNReal.ofReal p * (k * D ω) * J ω ^ (p - 1) by ring, hJeq,
            ← ENNReal.ofReal_toReal hJcfin.ne, ← ENNReal.ofReal_toReal hkd.ne,
            ENNReal.ofReal_add (Real.rpow_nonneg ha.le _) (mul_nonneg (mul_nonneg hp0.le he) (Real.rpow_nonneg (by linarith) _)),
            ENNReal.ofReal_mul (mul_nonneg hp0.le he), ENNReal.ofReal_mul hp0.le,
            ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos (by linarith)]
        rw [hR]; exact ENNReal.ofReal_le_ofReal (by linarith [real_rpow_add_increment_le_superunit a e p ha he hp1'])
    have hG : (∫⁻ ω, G ω ^ ((p - 1) * r') ∂P) ≤ max CI CJ := by
      by_cases hp1 : p ≤ 1
      · simp only [G, hp1, ite_true, show (p - 1) * r' = -((1 - p) * r') by ring]
        refine le_trans ?_ (le_max_left _ _)
        calc (∫⁻ ω, Jc ω ^ (-((1 - p) * r')) ∂P)
            ≤ ∫⁻ ω, (initialUnitBlockMass γ (B ν ω).1 (Z ω)) ^ (-((1 - p) * r')) ∂P :=
              lintegral_mono fun ω => ennreal_rpow_antitone_nonpos _ _ _
                (initialUnitBlockMass_le_cutMass γ c (B ν) Z ω) (neg_nonpos.2 (mul_nonneg (by linarith) hr'0.le))
          _ ≤ ∫⁻ ω, 1 + (initialUnitBlockMass γ (B ν ω).1 (Z ω)) ^ (-wTop) ∂P :=
              lintegral_mono fun ω => by
                rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow]
                exact ennreal_rpow_le_one_add_rpow _ (mul_nonneg (by linarith) hr'0.le)
                  ((mul_le_mul_of_nonneg_right (by linarith [hpr.1]) hr'0.le).trans (le_max_right _ _))
          _ = 1 + ∫⁻ ω, (initialUnitBlockMass γ (B ν ω).1 (Z ω)) ^ (-wTop) ∂P := by
              rw [lintegral_add_left measurable_const]; simp
          _ ≤ CI := add_le_add le_rfl hblock
      · simp only [G, hp1, ite_false]
        exact (hCJb ν hνr.1 hνr.2 _ (mul_nonneg (by linarith [not_le.1 hp1]) hr'0.le)
          ((mul_le_mul_of_nonneg_right (by linarith [hpr.2]) hr'0.le).trans (le_max_right _ _))
          (B ν) hBν (hInd ν hν)).trans (le_max_right _ _)
    have hfinal : (∫⁻ ω, J ω ^ p ∂P) ≤ (∫⁻ ω, Jc ω ^ p ∂P) + k * A := by
      have hhold : (∫⁻ ω, D ω * G ω ^ (p - 1) ∂P) ≤
          (∫⁻ ω, D ω ^ r ∂P) ^ (1 / r) * (∫⁻ ω, G ω ^ ((p - 1) * r') ∂P) ^ (1 / r') := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P ((Real.holderConjugate_iff_eq_conjExponent hr1).2 rfl)
          hDm (hGm.pow_const (p - 1))
        simpa only [Pi.mul_apply, ← ENNReal.rpow_mul] using h
      calc (∫⁻ ω, J ω ^ p ∂P)
          ≤ ∫⁻ ω, Jc ω ^ p + ENNReal.ofReal p * k * (D ω * G ω ^ (p - 1)) ∂P := lintegral_mono_ae hpoint
        _ = (∫⁻ ω, Jc ω ^ p ∂P) + ENNReal.ofReal p * k * ∫⁻ ω, D ω * G ω ^ (p - 1) ∂P := by
            rw [lintegral_add_left' (hJcm.pow_const p), lintegral_const_mul'' _ (hDm.mul (hGm.pow_const _))]
        _ ≤ (∫⁻ ω, Jc ω ^ p ∂P) + k * A := by
            refine add_le_add le_rfl ?_
            rw [show A = ENNReal.ofReal p₂ * (CD ^ (1 / r) * (max CI CJ) ^ (1 / r')) from rfl,
              mul_comm (ENNReal.ofReal p) k, mul_assoc]
            exact mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hpr.2) (hhold.trans <|
              mul_le_mul' (ENNReal.rpow_le_rpow hDr (by positivity)) (ENNReal.rpow_le_rpow hG (by positivity)))) k
    have hkA : k * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
    have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hJcp, hkA⟩).ne hfinal
    rw [ENNReal.toReal_add hJcp.ne hkA.ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hmul := mul_le_mul_of_nonneg_right (le_max_right CJ.toReal A.toReal) (Real.exp_pos (-γ * c)).le
    linarith

end DOZZ.Proofs
