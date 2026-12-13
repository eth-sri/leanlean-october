/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Charge
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Probability.Moments.ComplexMGF

/-! # Two-tail meromorphic continuation and residues -/

@[expose] public section

open MeasureTheory Filter Topology Set Complex Asymptotics ProbabilityTheory
open scoped Real

namespace DOZZ.Proofs

private lemma mellin_of_bound_zero_rpow {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖g t‖ ≤ C) {s : ℂ} {a b : ℝ}
    (htop : g =O[atTop] (fun t : ℝ => t ^ (-a))) (ha : s.re < a)
    (hbot : g =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b))) (hbot_lt : b < s.re) :
    MellinConvergent g s ∧ DifferentiableAt ℂ (mellin g) s :=
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    (locallyIntegrableOn_const (c := C) (s := Ioi 0)).mono hg
      (Eventually.of_forall fun t => (hb t).trans_eq (Real.norm_of_nonneg hC).symm)
  ⟨mellinConvergent_of_isBigO_rpow hloc htop ha hbot hbot_lt,
    mellin_differentiableAt_of_isBigO_rpow hloc htop ha hbot hbot_lt⟩

/-- Proof of `DOZZ.complexMoment_two_tail_residues_of_inverse_moments`: the lower-tail extension,
with every inverse moment kept as a separate input. -/
theorem complexMoment_two_tail_residues_of_inverse_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hinv : ∀ q : ℝ, 0 < q → Integrable (fun ω => Y ω ^ (-q)) P)
    (c₁ c₂ c₃ β₁ β₂ β₃ : ℝ)
    (_hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂₃ : β₂ < β₃)
    (htail : ∀ t : ℝ, 1 ≤ t →
      |realUpperTail P Y hY t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂)| ≤ c₃ * t ^ (-β₃)) :
    (∀ s : ℂ, s.re < β₁ → Integrable (fun ω => (Y ω : ℂ) ^ s) P) ∧
    DifferentiableOn ℂ (fun s : ℂ => ∫ ω, (Y ω : ℂ) ^ s ∂P)
      {s : ℂ | s.re < β₁} ∧
    ∃ r : ℂ → ℂ, DifferentiableOn ℂ r {s | s.re < β₃} ∧
      MeromorphicOn (fun s => twoTailRational c₁ c₂ β₁ β₂ s + r s) {s | s.re < β₃} ∧
      (∀ s : ℂ, s.re < β₁ →
        (∫ ω, (Y ω : ℂ) ^ s ∂P) = twoTailRational c₁ c₂ β₁ β₂ s + r s) ∧
      r 0 = 1 ∧
      Tendsto (fun s => (s - (β₁ : ℂ)) *
        (twoTailRational c₁ c₂ β₁ β₂ s + r s)) (𝓝[≠] (β₁ : ℂ)) (𝓝 (-(β₁ * c₁ : ℝ) : ℂ)) ∧
      Tendsto (fun s => (s - (β₂ : ℂ)) *
        (twoTailRational c₁ c₂ β₁ β₂ s + r s)) (𝓝[≠] (β₂ : ℂ)) (𝓝 (-(β₂ * c₂ : ℝ) : ℂ)) := by
  let T := realUpperTail P Y hY
  have hT := measurable_realUpperTail P Y hY
  have hb := realUpperTail_bounds P Y hY
  have hβ₃ : 0 < β₃ := hβ₁.trans (hβ₁₂.trans hβ₂₃)
  have htop : ∀ t, 1 ≤ t → T t ≤ (c₁ + c₂ + c₃) * t ^ (-β₁) := fun t ht => by
    have h := (le_abs_self (T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂))).trans (htail t ht)
    have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hβ₁₂.le)) hc₂.le
    have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (hβ₁₂.trans hβ₂₃).le)) hc₃.le
    nlinarith
  have hmfull : ∀ p : ℝ, 0 < p → p < β₁ → MellinConvergent (fun t => (T t : ℂ)) (p : ℂ) := fun p hp hpβ =>
    (mellin_of_bound_zero_rpow (g := fun t => (T t : ℂ)) (a := β₁) (b := 0)
      (Complex.continuous_ofReal.measurable.comp hT).aestronglyMeasurable zero_le_one
      (fun t => by rw [norm_real, Real.norm_of_nonneg (hb t).1]; exact (hb t).2)
      (IsBigO.of_bound (c₁ + c₂ + c₃) <| by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [norm_real, Real.norm_of_nonneg (hb t).1, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact htop t ht)
      (by simpa using hpβ)
      (IsBigO.of_bound 1 <| Eventually.of_forall fun t => by
        rw [norm_real, Real.norm_of_nonneg (hb t).1, neg_zero, Real.rpow_zero, norm_one, mul_one]; exact (hb t).2)
      (by simpa using hp)).1
  have hmom_real : ∀ p : ℝ, 0 < p → p < β₁ →
      Integrable (fun ω => Y ω ^ p) P ∧ (∫ ω, (Y ω : ℂ) ^ (p : ℂ) ∂P) = (p : ℂ) * mellin (fun t => (T t : ℂ)) (p : ℂ) :=
    fun p hp hpβ => by
      have hrt : IntegrableOn (fun t => T t * t ^ (p - 1)) (Ioi 0) :=
        ((mellin_convergent_iff_norm (T := Ioi 0) Subset.rfl measurableSet_Ioi
          (Complex.continuous_ofReal.measurable.comp hT).aestronglyMeasurable.restrict).1 (hmfull p hp hpβ)).congr <|
          Eventually.of_forall fun t => by change t ^ (p - 1) * ‖(T t : ℂ)‖ = _; rw [norm_real, Real.norm_of_nonneg (hb t).1, mul_comm]
      have hreal := integral_rpow_eq_tail_of_integrable P Y hY (hpos.mono fun _ h => h.le) p hp hrt
      refine ⟨hreal.1, ?_⟩
      have hcpow : (fun ω => (Y ω : ℂ) ^ (p : ℂ)) =ᵐ[P] (fun ω => ((Y ω ^ p : ℝ) : ℂ)) :=
        hpos.mono fun ω hω => (ofReal_cpow hω.le p).symm
      rw [integral_congr_ae hcpow, integral_complex_ofReal, hreal.2, ofReal_mul]; congr 1
      rw [mellin, ← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        change ((T t * t ^ (p - 1) : ℝ) : ℂ) = (t : ℂ) ^ ((p : ℂ) - 1) * (T t : ℂ)
        rw [ofReal_mul, ofReal_cpow ht.le, ofReal_sub, ofReal_one, mul_comm]
  have hsub_mgf : Iio β₁ ⊆ interior (integrableExpSet (fun ω => Real.log (Y ω)) P) :=
    isOpen_Iio.subset_interior_iff.2 fun p hp => by
      have hint : Integrable (fun ω => Y ω ^ p) P := by
        by_cases h0 : p < 0
        · simpa only [neg_neg] using hinv (-p) (neg_pos.2 h0)
        · by_cases hz : p = 0
          · simp [hz]
          · exact (hmom_real p (lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm hz)) hp).1
      exact hint.congr (hpos.mono fun ω hω => by dsimp only; rw [Real.rpow_def_of_pos hω, mul_comm])
  have hord_int : ∀ s : ℂ, s.re < β₁ → Integrable (fun ω => (Y ω : ℂ) ^ s) P := fun s hs =>
    (integrable_cexp_mul_of_re_mem_integrableExpSet hY.log (interior_subset (hsub_mgf hs))).congr <|
      hpos.mono fun ω hω => by dsimp only; rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hω.ne'), ← ofReal_log hω.le, mul_comm]
  have hord_diff : DifferentiableOn ℂ (fun s : ℂ => ∫ ω, (Y ω : ℂ) ^ s ∂P) {s : ℂ | s.re < β₁} :=
    (differentiableOn_complexMGF.mono fun _ hs => hsub_mgf hs).congr fun s _ =>
      integral_congr_ae (hpos.mono fun ω hω => by dsimp only; rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hω.ne'), ← ofReal_log hω.le, mul_comm])
  let lowK (f : ℝ → ℝ) : ℝ → ℂ := (Ioc 0 1).indicator fun t => (f t : ℂ)
  let errK : ℝ → ℂ := (Ioi 1).indicator fun t => ((T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂) : ℝ) : ℂ)
  let powK (c β : ℝ) : ℝ → ℂ := (Ioi 1).indicator fun t => ((c * t ^ (-β) : ℝ) : ℂ)
  have hlow_zero : ∀ f : ℝ → ℝ, ∀ a : ℝ, lowK f =O[atTop] (fun t : ℝ => t ^ (-a)) := fun f a =>
    IsBigO.of_bound 0 <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      dsimp only [lowK]
      rw [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 => (not_le.2 ht) h.2), norm_zero, zero_mul]
  have hlow_mellin : ∀ f : ℝ → ℝ, Measurable f → (∀ t, 0 ≤ f t ∧ f t ≤ 1) → ∀ s : ℂ, 0 < s.re →
      MellinConvergent (lowK f) s := fun f hf hfb s hs =>
    (mellin_of_bound_zero_rpow (g := lowK f) (a := s.re + 1) (b := 0)
      ((Complex.continuous_ofReal.measurable.comp hf).indicator measurableSet_Ioc).aestronglyMeasurable
      zero_le_one (fun t => by
        dsimp only [lowK]; by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem ht, norm_real, Real.norm_of_nonneg (hfb t).1]; exact (hfb t).2
        · rw [indicator_of_notMem ht, norm_zero]; exact zero_le_one)
      (hlow_zero f (s.re + 1)) (by linarith)
      (IsBigO.of_bound 1 <| Eventually.of_forall fun t => by
        dsimp only [lowK]; by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · simpa [indicator_of_mem ht, norm_real, Real.norm_of_nonneg (hfb t).1] using (hfb t).2
        · simp [indicator_of_notMem ht])
      hs).1
  have hlow_comp_diff : Differentiable ℂ (mellin (lowK fun t => 1 - T t)) := fun s => by
    set q := max 1 (1 - s.re)
    have hq : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hC0 : 0 ≤ ∫ ω, Y ω ^ (-q) ∂P := integral_nonneg_of_ae (hpos.mono fun ω hω => (Real.rpow_pos_of_pos hω _).le)
    refine (mellin_of_bound_zero_rpow (g := lowK fun t => 1 - T t) (a := s.re + 1) (b := -q)
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.sub hT)).indicator measurableSet_Ioc).aestronglyMeasurable
      zero_le_one (fun t => by
        dsimp only [lowK]; by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem ht, norm_real, Real.norm_of_nonneg (by linarith [(hb t).2])]; linarith [(hb t).1]
        · rw [indicator_of_notMem ht, norm_zero]; exact zero_le_one)
      (hlow_zero _ (s.re + 1)) (by linarith)
      (IsBigO.of_bound (∫ ω, Y ω ^ (-q) ∂P) <| by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [neg_neg, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht q).le]
        dsimp only [lowK]; by_cases h1 : t ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem h1, norm_real, Real.norm_of_nonneg (by linarith [(hb t).2])]
          have hl : NullMeasurableSet {ω | Y ω ≤ t} P := hY.nullMeasurableSet_preimage measurableSet_Iic
          have hu : NullMeasurableSet {ω | t < Y ω} P := hY.nullMeasurableSet_preimage measurableSet_Ioi
          have h1T : 1 - T t = ∫ ω, {ω | Y ω ≤ t}.indicator (fun _ => (1 : ℝ)) ω ∂P := by
            rw [integral_indicator₀ hl, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
              show {ω | Y ω ≤ t} = {ω | t < Y ω}ᶜ by ext ω; simp [not_lt]]
            exact (probReal_compl_eq_one_sub₀ hu).symm
          rw [h1T, mul_comm, ← integral_const_mul]
          refine integral_mono_ae ((integrable_const 1).indicator₀ hl) ((hinv q hq).const_mul _) ?_
          filter_upwards [hpos] with ω hω
          by_cases hle : Y ω ≤ t
          · rw [indicator_of_mem (show ω ∈ {ω | Y ω ≤ t} from hle)]
            have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hω hle (neg_nonpos.2 hq.le)) (Real.rpow_pos_of_pos ht q).le
            rwa [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero] at hp
          · rw [indicator_of_notMem (show ω ∉ {ω | Y ω ≤ t} from hle)]
            exact mul_nonneg (Real.rpow_pos_of_pos ht q).le (Real.rpow_pos_of_pos hω _).le
        · rw [indicator_of_notMem h1, norm_zero]; exact mul_nonneg hC0 (Real.rpow_pos_of_pos ht q).le)
      (by have := le_max_right (1 : ℝ) (1 - s.re); dsimp [q]; linarith)).2
  have herr_mel : ∀ s : ℂ, s.re < β₃ → MellinConvergent errK s ∧ DifferentiableAt ℂ (mellin errK) s := fun s hs =>
    mellin_of_bound_zero_rpow (g := errK) (a := β₃) (b := s.re - 1)
      ((Complex.continuous_ofReal.measurable.comp ((hT.sub ((measurable_id.pow_const (-β₁)).const_mul c₁)).sub
        ((measurable_id.pow_const (-β₂)).const_mul c₂))).indicator measurableSet_Ioi).aestronglyMeasurable
      hc₃.le (fun t => by
        dsimp only [errK]; by_cases ht : 1 < t
        · rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), norm_real, Real.norm_eq_abs]
          exact (htail t ht.le).trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos ht.le (neg_nonpos.2 hβ₃.le)) hc₃.le).trans_eq (mul_one _))
        · rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht), norm_zero]; exact hc₃.le)
      (IsBigO.of_bound c₃ <| by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        dsimp only [errK]; by_cases h1 : t ∈ Ioi (1 : ℝ)
        · rw [indicator_of_mem h1, norm_real, Real.norm_eq_abs]; exact htail t ht
        · rw [indicator_of_notMem h1, norm_zero]; exact mul_nonneg hc₃.le (Real.rpow_nonneg (by linarith) _))
      hs
      (IsBigO.of_bound 0 <| by
        filter_upwards [(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht
        dsimp only [errK]; rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.2 ht.le), norm_zero, zero_mul])
      (by linarith)
  let r : ℂ → ℂ := fun s => 1 - s * mellin (lowK fun t => 1 - T t) s + s * mellin errK s
  have hr : DifferentiableOn ℂ r {s : ℂ | s.re < β₃} :=
    ((differentiableOn_const 1).sub (differentiableOn_id.mul hlow_comp_diff.differentiableOn)).add
      (differentiableOn_id.mul fun s hs => (herr_mel s hs).2.differentiableWithinAt)
  have hopen : ∀ β : ℝ, IsOpen {s : ℂ | s.re < β} := fun _ => isOpen_lt Complex.continuous_re continuous_const
  have hpowM : ∀ c β (s : ℂ), s.re < β → HasMellin (powK c β) s ((c : ℂ) / ((β : ℂ) - s)) := fun c β s hs => by
    let a : ℂ := s - 1 - (β : ℂ)
    have ha : a.re < -1 := by dsimp [a]; linarith
    have heq : (fun t : ℝ => (t : ℂ) ^ (s - 1) • powK c β t) = (Ioi (1 : ℝ)).indicator fun t => (c : ℂ) * (t : ℂ) ^ a := by
      funext t; dsimp only [powK]; by_cases ht : t ∈ Ioi (1 : ℝ)
      · have ht0 : 0 < t := zero_lt_one.trans ht
        rw [indicator_of_mem ht, indicator_of_mem ht, ofReal_mul, ofReal_cpow ht0.le, ofReal_neg, smul_eq_mul,
          mul_left_comm, ← cpow_add _ _ (ofReal_ne_zero.2 ht0.ne')]; rfl
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
    have hint : IntegrableOn (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ a) (Ioi 1) := (integrableOn_Ioi_cpow_of_lt ha zero_lt_one).const_mul _
    refine ⟨by rw [MellinConvergent, heq]; exact (hint.integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
    rw [mellin, heq, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one),
      integral_const_mul, integral_Ioi_cpow_of_lt ha zero_lt_one, ofReal_one, one_cpow,
      show a + 1 = -((β : ℂ) - s) by dsimp [a]; ring, div_neg, neg_div, neg_neg]; ring
  have hrat_diff : DifferentiableOn ℂ (twoTailRational c₁ c₂ β₁ β₂) {s : ℂ | s.re < β₁} := fun s hs => by
    have hne₁ : (β₁ : ℂ) - s ≠ 0 := fun h => by have := congrArg Complex.re (sub_eq_zero.1 h); simp at this; linarith [show s.re < β₁ from hs]
    have hne₂ : (β₂ : ℂ) - s ≠ 0 := fun h => by have := congrArg Complex.re (sub_eq_zero.1 h); simp at this; linarith [show s.re < β₁ from hs]
    unfold twoTailRational; fun_prop (disch := assumption)
  have hformula : EqOn (fun s : ℂ => ∫ ω, (Y ω : ℂ) ^ s ∂P) (fun s => twoTailRational c₁ c₂ β₁ β₂ s + r s) {s : ℂ | s.re < β₁} := by
    have hconv : Convex ℝ {s : ℂ | s.re < β₁} := (convex_Iio β₁).linear_preimage Complex.reLm
    refine (hord_diff.analyticOnNhd (hopen β₁)).eqOn_of_preconnected_of_frequently_eq
      ((hrat_diff.add (hr.mono fun _ hs => hs.trans (hβ₁₂.trans hβ₂₃))).analyticOnNhd (hopen β₁))
      hconv.isPreconnected (half_lt_self hβ₁)
      (frequently_eq_of_real_interval (β₁ / 2) (β₁ / 2) (half_pos hβ₁) _ _ fun p hp => ?_)
    have hp0 : 0 < p := by linarith [(abs_lt.1 hp).1]
    have hpβ : p < β₁ := by linarith [(abs_lt.1 hp).2]
    have hcomp : (p : ℂ) * (mellin (lowK T) p + mellin (lowK fun t => 1 - T t) p) = 1 := by
      have hsum := hasMellin_add (hlow_mellin T hT hb p (by simpa using hp0))
        (hlow_mellin (fun t => 1 - T t) (measurable_const.sub hT) (fun t => ⟨by linarith [(hb t).2], by linarith [(hb t).1]⟩) p (by simpa using hp0))
      rw [show (fun t => lowK T t + lowK (fun x => 1 - T x) t) = (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) by
        funext t; by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [lowK, ht]] at hsum
      rw [hsum.2.symm.trans (hasMellin_one_Ioc (by simpa using hp0)).2, mul_one_div_cancel (ofReal_ne_zero.2 hp0.ne')]
    have hp1 := hpowM c₁ β₁ p (by simpa using hpβ)
    have hp2 := hpowM c₂ β₂ p (by simpa using hpβ.trans hβ₁₂)
    have hr1 := hasMellin_add (hlow_mellin T hT hb p (by simpa using hp0)) (herr_mel p (by simpa using hpβ.trans (hβ₁₂.trans hβ₂₃))).1
    have hall := hasMellin_add hr1.1 (hasMellin_add hp1.1 hp2.1).1
    have hdec : mellin (fun t => (T t : ℂ)) p = mellin (fun t => lowK T t + errK t + (powK c₁ β₁ t + powK c₂ β₂ t)) p :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg ((t : ℂ) ^ ((p : ℂ) - 1) • ·) <| by
        by_cases h1 : t ≤ 1
        · simp [lowK, errK, powK, show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h1⟩, show t ∉ Ioi (1 : ℝ) from not_lt.2 h1]
        · have h1' : 1 < t := lt_of_not_ge h1
          simp only [lowK, errK, powK, indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => (not_le.2 h1') h.2),
            indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h1')]; push_cast; ring
    rw [(hmom_real p hp0 hpβ).2, hdec, hall.2, hr1.2, (hasMellin_add hp1.1 hp2.1).2, hp1.2, hp2.2]
    dsimp only [twoTailRational, r]; linear_combination hcomp
  refine ⟨hord_int, hord_diff, r, hr,
    MeromorphicOn.add (fun s _ => meromorphic_twoTailRational c₁ c₂ β₁ β₂ s) (hr.analyticOnNhd (hopen β₃)).meromorphicOn,
    fun s hs => hformula hs, by simp [r],
    tendsto_twoTailRational_first c₁ c₂ β₁ β₂ hβ₁₂.ne r (hr.continuousOn.continuousAt ((hopen β₃).mem_nhds (hβ₁₂.trans hβ₂₃))),
    tendsto_twoTailRational_second c₁ c₂ β₁ β₂ hβ₁₂.ne r (hr.continuousOn.continuousAt ((hopen β₃).mem_nhds hβ₂₃))⟩

end DOZZ.Proofs
