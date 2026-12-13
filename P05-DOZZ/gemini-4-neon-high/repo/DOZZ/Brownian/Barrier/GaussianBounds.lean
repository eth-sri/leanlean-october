/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Barrier.ZeroDrift
public import DOZZ.Statements.Brownian.BrownianPiecewiseDrift

/-! # Gaussian endpoint estimates and drifted maximum upper bounds -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

private theorem brownian_exp_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable (fun ω => Real.exp (X ω)) P)
    (A : Set Ω) (c : ℝ) (hA : ∀ ω ∈ A, c ≤ X ω) :
    P A ≤ ENNReal.ofReal (Real.exp (-c) * (∫ ω, Real.exp (X ω) ∂P)) := by
  have htail := measure_ge_le_exp_mul_mgf (μ := P) (X := X) (t := 1) c (by norm_num)
    (by simpa only [one_mul] using hX)
  calc P A ≤ P {ω | c ≤ X ω} := measure_mono hA
    _ = ENNReal.ofReal (P.real {ω | c ≤ X ω}) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by simpa only [mgf, one_mul, neg_mul] using htail)

/-- An endpoint alone gives the constant-drift Gaussian Chernoff estimate. -/
theorem brownian_terminal_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (r : ℝ≥0) (a c : ℝ) (A : Set Ω) (hA : ∀ ω ∈ A, a * B r ω ≤ c) :
    P A ≤ ENNReal.ofReal (Real.exp (c + a ^ 2 * (r : ℝ) / 2)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hlaw := gaussianReal_const_mul (hB.hasLaw_eval r) (-a)
  simp only [mul_zero] at hlaw
  have hint : Integrable (fun ω => Real.exp ((-a) * B r ω)) P := by
    simpa only [one_mul, Function.comp_def] using
      hlaw.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := ⟨(-a) ^ 2, sq_nonneg _⟩ * r) 1)
  have hmgf : (∫ ω, Real.exp ((-a) * B r ω) ∂P) = Real.exp (a ^ 2 * (r : ℝ) / 2) := by
    have h := mgf_gaussianReal hlaw 1
    simpa only [mgf, one_mul, one_pow, mul_one, zero_mul, zero_add, NNReal.coe_mul, NNReal.coe_mk, neg_sq] using h
  have he := brownian_exp_event_bound hint A (-c) fun ω hω => by linarith [hA ω hω]
  rwa [hmgf, ← Real.exp_add, neg_neg] at he

/-- Add a deterministic linear drift to a literal continuous Brownian path. -/
noncomputable def brownianDriftPath (δ : ℝ) (p : BrownianPath) : BrownianPath :=
  ⟨fun t => p t + δ * (t : ℝ), p.continuous.add (continuous_const.mul NNReal.continuous_coe)⟩

/-- Drift translation is jointly continuous in the path and in its scalar drift. -/
theorem continuous_brownianDriftPath :
    Continuous (fun z : ℝ × BrownianPath => brownianDriftPath z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)).add
    (continuous_fst.fst.mul (NNReal.continuous_coe.comp continuous_snd))

/-- Infinite-horizon drift crossing events are measurable on the continuous-path carrier. -/
theorem measurableSet_brownianPath_drift_crossing (δ x : ℝ) :
    MeasurableSet {p : BrownianPath | ∃ t : ℝ≥0, x < p t + δ * (t : ℝ)} := by
  have heq : {p : BrownianPath | ∃ t : ℝ≥0, x < p t + δ * (t : ℝ)} =
      ⋃ n : ℕ, {p | ∃ t ≤ (n : ℝ≥0), x < p t + δ * (t : ℝ)} := by
    ext p; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨t, ht⟩ => let ⟨n, hn⟩ := exists_nat_ge (t : ℝ); ⟨n, t, by exact_mod_cast hn, ht⟩,
      fun ⟨_, t, _, ht⟩ => ⟨t, ht⟩⟩
  rw [heq]
  have hm : Measurable (brownianDriftPath δ) :=
    continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_id)
  exact MeasurableSet.iUnion fun n =>
    ((brownianRawFiltration _ (fun t => ContinuousMap.measurable_eval t)).le n _
      (measurableSet_brownianPath_strict_crossing n x)).preimage hm

/-- The all-time maximum of a negative-drift continuous Brownian path satisfies the sharp exponential upper bound. -/
theorem brownianPath_negativeDrift_maximum_le (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν x : ℝ) (hx : 0 < x) :
    P {p | ∃ t : ℝ≥0, x < p t - ν * (t : ℝ)} ≤ ENNReal.ofReal (Real.exp (-2 * ν * x)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hset : {p : BrownianPath | ∃ t : ℝ≥0, x < p t - ν * (t : ℝ)} =
      ⋃ n : ℕ, {p | ∃ t ≤ (n : ℝ≥0), x < p t - ν * (t : ℝ)} := by
    ext p; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨t, ht⟩ => let ⟨n, hn⟩ := exists_nat_ge (t : ℝ); ⟨n, t, by exact_mod_cast hn, ht⟩,
      fun ⟨_, t, _, ht⟩ => ⟨t, ht⟩⟩
  have hmono : Monotone (fun n : ℕ => {p : BrownianPath | ∃ t ≤ (n : ℝ≥0), x < p t - ν * (t : ℝ)}) :=
    fun _ _ hnm _ ⟨t, ht, hxt⟩ => ⟨t, ht.trans (Nat.cast_le.mpr hnm), hxt⟩
  rw [hset, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  let T : ℝ≥0 := n
  let τ : BrownianPath → ℝ≥0 := fun p => cappedBrownianFirstPassage x T (brownianDriftPath (-ν) p)
  have hτ : IsStoppingTime (brownianRawFiltration (fun t (p : BrownianPath) => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p : WithTop ℝ≥0)) := fun s =>
    (cappedBrownianFirstPassage_isStoppingTime x T s).preimage <| by
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap (brownianDriftPath (-ν))
        (⨆ t : ℝ≥0, ⨆ (_ : t ≤ s), MeasurableSpace.comap (fun p : BrownianPath => p t) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]; refine iSup_le fun t => ?_
      rw [MeasurableSpace.comap_iSup]; refine iSup_le fun ht => ?_
      rw [MeasurableSpace.comap_comp]
      have hm : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
          (fun t => ContinuousMap.measurable_eval t) s] (fun p : BrownianPath => p t) :=
        Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
      exact (hm.add_const ((-ν) * (t : ℝ))).comap_le
  have hcap : P {p | τ p < T} ≤ ENNReal.ofReal (Real.exp (-2 * ν * x)) := by
    have he := brownian_exponential_bounded_optional_stopping hB
      (fun t => ContinuousMap.measurable_eval t) (2 * ν) T τ hτ (fun p => cappedBrownianFirstPassage_le x T _)
    let A : Set BrownianPath := {p | τ p < T ∧ p 0 = 0}
    have hb := brownian_exp_event_bound (integrable_of_integral_eq_one he) A (2 * ν * x) fun p hp => by
      have h0 : brownianDriftPath (-ν) p 0 < x := by
        change p 0 + (-ν) * (0 : ℝ) < x; simpa only [mul_zero, add_zero, hp.2] using hx
      have hv := cappedBrownianFirstPassage_value x T (brownianDriftPath (-ν) p) h0 hp.1
      change p (τ p) + (-ν) * (τ p : ℝ) = x at hv
      exact (show (2 * ν) * p (τ p) - (2 * ν) ^ 2 * (τ p : ℝ) / 2 = 2 * ν * x by rw [← hv]; ring).ge
    rw [he, mul_one] at hb
    have hA : {p : BrownianPath | τ p < T} =ᵐ[P] A := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with p hp; exact propext (by simp only [A, mem_ofPred_eq, hp, and_true])
    rw [measure_congr hA]; convert hb using 1; congr 2; ring
  have hsub : {p : BrownianPath | ∃ u ≤ T, x < p u - ν * (u : ℝ)} ≤ᵐ[P] {p | τ p < T} := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    rintro ⟨u, hu, hxu⟩
    have h0 : brownianDriftPath (-ν) p 0 < x := by
      change p 0 + (-ν) * (0 : ℝ) < x; simpa only [mul_zero, add_zero, hp] using hx
    have hxu' : x < brownianDriftPath (-ν) p u := by
      change x < p u + (-ν) * (u : ℝ); simpa only [sub_eq_add_neg, neg_mul] using hxu
    obtain ⟨v, hv, hpv⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := u)
      (f := fun t : ℝ≥0 => brownianDriftPath (-ν) p t) zero_le (brownianDriftPath (-ν) p).continuous.continuousOn
      ⟨h0.le, hxu'.le⟩
    have hvu : v < u := lt_of_le_of_ne hv.2 fun he => hxu'.ne (he ▸ hpv).symm
    have hτv : τ p ≤ v := csInf_le (s := {t : ℝ≥0 | t ≤ T ∧ x ≤ brownianDriftPath (-ν) p t} ∪ {T})
      (OrderBot.bddBelow _) (Or.inl ⟨hv.2.trans hu, hpv ▸ le_rfl⟩)
    exact (hτv.trans_lt hvu).trans_le hu
  exact (measure_mono_ae hsub).trans hcap

end DOZZ.Proofs
