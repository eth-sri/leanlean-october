/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Barrier.KilledEndpoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Fin.Tuple

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-!
# Stopped first-hit likelihood and the actual lifetime tilt

The full-path bounded restart law factors a stopped clock and the remaining
Brownian path. Tonelli's theorem and the Gaussian exponential expectation
remove the remaining likelihood for every nonnegative measurable clock test.
No integrability restriction on that test is required.

On the event of a preterminal hit, continuity gives the exact hit value. The
terminal likelihood therefore factors into the stopped likelihood and an
independent remaining Gaussian likelihood. This proves the stopped
change-of-drift identity at the actual capped first hit.

Stopping a path at its terminal horizon preserves its capped first-hit time.
The finite-horizon path tilt consequently transports every preterminal
first-hit lifetime test with exactly the stopped scalar likelihood.

Zero drift reaches every fixed positive level almost surely: the no-hit event
lies in every finite-horizon barrier event, and the half-normal bound vanishes at
square integer horizons. Positive drift has its previously proved hitting
assertion. Both literal first-passage lifetimes have positive duration and no
overshoot.

The first-passage convention is treated explicitly. The infimum of an empty
hitting set is zero, so almost sure hitting is established before the capped and
uncapped preterminal tests are identified.

Exhausting bounded lifetime intervals gives an equality of the full lifetime
measures: the positive-drift law is the stopped-likelihood tilt of the actual
zero-drift law. This is a measure identity, rather than a conditional density
assumption. The scalar zero-drift lifetime tail is also evaluated as the literal
half-normal integral.

Differentiating that integral and proving the multi-time lifetime-marked
ceiling-grid law are separate remaining steps in the first-hit reversal.
-/

/-- Every actual deterministic Brownian terminal likelihood has integral one. -/
theorem brownian_lintegral_gaussianLikelihood_one (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (a : ℝ) (T : ℝ≥0) :
    (∫⁻ p, brownianGaussianLikelihood a T (p T) ∂P) = 1 := by
  erw [← ofReal_integral_eq_lintegral_ofReal (by
    simpa only [Function.comp_def] using (hB.hasLaw_eval T).integrable_comp
      (integrable_real_brownianGaussianLikelihood a T)) (ae_of_all _ (fun p => (Real.exp_pos _).le)),
    brownian_exponential_expectation_one hB T a,ENNReal.ofReal_one]

/-- Gaussian likelihood is jointly measurable in the elapsed time and the actual Brownian path. -/
theorem measurable_brownian_remainingLikelihood (a : ℝ) (T : ℝ≥0) :
    Measurable (fun z : ℝ≥0 × BrownianPath => brownianGaussianLikelihood a (T-z.1) (z.2 (T-z.1))) := by
  unfold brownianGaussianLikelihood
  fun_prop

/-- A bounded stopped clock may select the remaining Gaussian likelihood without changing any nonnegative clock test. -/
theorem brownianPath_bounded_restart_remainingLikelihood (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (τ : BrownianPath → ℝ≥0)
    (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      ContinuousMap.measurable_eval) (fun p => τ p))
    (T : ℝ≥0) (hτT : ∀ p, τ p ≤ T) (a : ℝ) (F : ℝ≥0 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (τ p)*brownianGaussianLikelihood a (T-τ p) (brownianShiftPath (τ p) p (T-τ p)) ∂P) =
      ∫⁻ p, F (τ p) ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  let G : ℝ≥0 × BrownianPath → ℝ≥0∞ := fun z => F z.1*brownianGaussianLikelihood a (T-z.1) (z.2 (T-z.1))
  have hG := (hF.comp measurable_fst).mul (measurable_brownian_remainingLikelihood a T)
  calc
    _ = ∫⁻ z, G z ∂P.map (fun p => (τ p,brownianShiftPath (τ p) p)) :=
      (lintegral_map hG (hmτ.prodMk (continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)))).symm
    _ = ∫⁻ z, G z ∂(P.map τ).prod P := by rw [brownianPath_bounded_restart_joint_map P hB τ hτ T hτT τ
      (measurable_finite_stoppingTime_stopped _ τ hτ)]
    _ = ∫⁻ t, ∫⁻ p, G (t,p) ∂P ∂P.map τ := lintegral_prod G hG.aemeasurable
    _ = ∫⁻ t, F t ∂P.map τ := by
      apply lintegral_congr
      intro t
      change (∫⁻ p, F t*brownianGaussianLikelihood a (T-t) (p (T-t)) ∂P) = _
      rw [lintegral_const_mul _
        (show Measurable (fun p : BrownianPath => brownianGaussianLikelihood a (T-t) (p _)) from
          (measurable_brownianGaussianLikelihood a _).comp (ContinuousMap.measurable_eval _)),
        brownian_lintegral_gaussianLikelihood_one P hB.toIsPreBrownianReal a _,mul_one]
  exact lintegral_map hF hmτ
/-- Independent Gaussian durations factor the literal scalar terminal likelihood. -/
theorem brownianGaussianLikelihood_add (a : ℝ) (s d : ℝ≥0) (x y : ℝ) :
    brownianGaussianLikelihood a (s+d) (x+y) = brownianGaussianLikelihood a s x*brownianGaussianLikelihood a d y := by
  have he : a*(x+y)-a^2*(s+d)/2 = (a*x-a^2*s/2)+(a*y-a^2*d/2) := by ring_nf
  simp only [brownianGaussianLikelihood,NNReal.coe_add,he,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- First-hit conditioning retains exactly the stopped scalar likelihood on every preterminal lifetime test. -/
theorem brownianPath_firstHit_likelihood_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (hβ : 0 < β) (T : ℝ≥0)
    (F : ℝ≥0 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in {p | cappedBrownianFirstPassage β T p < T},
      F (cappedBrownianFirstPassage β T p)*brownianGaussianLikelihood a T (p T) ∂P) =
      ∫⁻ p in {p | cappedBrownianFirstPassage β T p < T},
        F (cappedBrownianFirstPassage β T p)*brownianGaussianLikelihood a (cappedBrownianFirstPassage β T p) β ∂P := by
  classical
  let τ := cappedBrownianFirstPassage β T
  have hτ := cappedBrownianFirstPassage_isStoppingTime β T
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  let H := {p | τ p < T}
  have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
  let F' := (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β)
  have hmL : Measurable (brownianGaussianLikelihood a · β) := by
    unfold brownianGaussianLikelihood
    fun_prop
  have hi := brownianPath_bounded_restart_remainingLikelihood P hB τ hτ T
    (cappedBrownianFirstPassage_le β T) a F' ((hF.mul hmL).indicator measurableSet_Iio)
  rw [← lintegral_indicator hH,← lintegral_indicator hH]
  refine (lintegral_congr_ae ?_).trans (hi.trans (by rfl))
  filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
  by_cases hh : τ p < T
  · have brownianPath_firstHit_likelihood_factor :
        brownianGaussianLikelihood a T (p T) =
          brownianGaussianLikelihood a (cappedBrownianFirstPassage β T p) β*
            brownianGaussianLikelihood a (T-cappedBrownianFirstPassage β T p)
              (brownianShiftPath (cappedBrownianFirstPassage β T p) p (T-cappedBrownianFirstPassage β T p)) := by
      let τ := cappedBrownianFirstPassage β T p
      have hτT := cappedBrownianFirstPassage_le β T p
      rw [← show β+brownianShiftPath τ p (T-τ) = p T by
        change β+(p (τ+(T-τ))-p τ) = p T
        rw [add_tsub_cancel_of_le hτT,cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hh]
        ring_nf,
        ← brownianGaussianLikelihood_add, add_tsub_cancel_of_le hτT]
    simp only [H,F',Set.indicator_apply,mem_ofPred_eq,mem_Iio,ite_eq_left hh]
    rw [brownianPath_firstHit_likelihood_factor,mul_assoc]
  · simp [H,F',Set.indicator_apply,mem_ofPred_eq,mem_Iio,ite_eq_right hh,zero_mul]
/-- Capping a path at the same terminal horizon preserves the literal capped first-hit time. -/
theorem cappedBrownianFirstPassage_stop (β : ℝ) (T : ℝ≥0) (p : BrownianPath) :
    cappedBrownianFirstPassage β T (stopBrownianPath p T) = cappedBrownianFirstPassage β T p := by
  have he : {u : ℝ≥0 | u ≤ T ∧ β ≤ stopBrownianPath p T u} = {u : ℝ≥0 | u ≤ T ∧ β ≤ p u} := by
    ext u
    change (u ≤ T ∧ β ≤ p (min u T)) ↔ (u ≤ T ∧ β ≤ p u)
    by_cases hu : u ≤ T
    · rw [min_eq_left hu]
    · simp [hu,false_and]
  simp [cappedBrownianFirstPassage,he]

/-- Finite-horizon change of drift transports every preterminal capped first-hit lifetime test. -/
theorem brownianPath_drift_firstHit_likelihood_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (F : ℝ≥0 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in {p | cappedBrownianFirstPassage β T (driftedBrownianPath a p) < T},
      F (cappedBrownianFirstPassage β T (driftedBrownianPath a p)) ∂P) =
      ∫⁻ p in {p | cappedBrownianFirstPassage β T p < T},
        F (cappedBrownianFirstPassage β T p)*brownianGaussianLikelihood a (cappedBrownianFirstPassage β T p) β ∂P := by
  classical
  let τ := cappedBrownianFirstPassage β T
  have hmτ := measurable_finite_brownian_stoppingTime _ τ (cappedBrownianFirstPassage_isStoppingTime β T)
  let H : Set BrownianPath := {p | τ p < T}
  have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
  let G : BrownianPath → ℝ≥0∞ := H.indicator (fun p => F (τ p))
  have he := brownianFiniteTilt_stoppedPath_lintegral_all P hB.toIsPreBrownianReal a T G ((hF.comp hmτ).indicator hH)
  have hmD : Measurable (fun p => τ (driftedBrownianPath a p)) := hmτ.comp
    (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  conv at he => lhs; rhs; equals ((fun p => τ (driftedBrownianPath a p)) ⁻¹' Iio T).indicator (fun p => F (τ (driftedBrownianPath a p))) =>
    funext p
    simp only [G,H,Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio,
      cappedBrownianFirstPassage_stop,τ]
  conv at he => rhs; rhs; equals H.indicator (fun p => F (τ p)*brownianGaussianLikelihood a T (p T)) =>
    funext p
    by_cases hp : τ p < T
    · simp only [G,H,Set.indicator_apply,mem_ofPred_eq,cappedBrownianFirstPassage_stop,τ,ite_eq_left hp]
      ac_rfl
    · simp [G,H,Set.indicator_apply,mem_ofPred_eq,cappedBrownianFirstPassage_stop,τ,ite_eq_right hp,mul_zero]
  rw [lintegral_indicator (measurableSet_Iio.preimage hmD), lintegral_indicator hH] at he
  exact he.trans (brownianPath_firstHit_likelihood_lintegral P hB a β hβ T F hF)
/-- A zero-drift Brownian path reaches every positive fixed upper level almost surely. -/
theorem brownianPath_zeroDrift_hits_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ p ∂P, ∃ u : ℝ≥0, β ≤ p u := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let E : Set BrownianPath := {p | ¬∃ u : ℝ≥0, β ≤ p u}
  have hle (n : ℕ) : P E ≤ ENNReal.ofReal (Real.sqrt (2/Real.pi)*β/(n+1)) := by
    let t := ((n : ℝ)+1)^2
    have he := (brownian_zeroDrift_barrier_bound P (fun t p => p t) hB β t hβ (by positivity)).2
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)] at he
    exact (measure_mono (by
      intro p hp u hu
      exact (not_le.mp (hp ⟨u,·⟩)).le)).trans he
  have hz := ((ENNReal.toReal_eq_zero_iff (P E)).mp
    (le_antisymm (ge_of_tendsto' (by
      simpa only [mul_zero,mul_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
        (Real.sqrt (2/Real.pi)*β)) (fun n =>
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hle n))) ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)
  assumption

/-- The zero-drift first-passage lifetime is positive and reaches its level exactly. -/
theorem brownianPath_zeroDrift_firstHit_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ p ∂P, 0 < firstPassageTime p β ∧ p (firstPassageTime p β) = β := by
  filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_zeroDrift_hits_ae P hB β hβ] with p hp hh
  exact ⟨firstPassageTime_pos_of_hit p β (hp ▸ hβ) hh,firstPassageTime_value_of_hit p β (hp ▸ hβ) hh⟩
/-- For a path reaching the level, the uncapped and capped first-hit tests agree before the cap. -/
theorem firstPassageTime_capped_indicator (p : BrownianPath) (β : ℝ)
    (hh : ∃ u : ℝ≥0, β ≤ p u) (T : ℝ≥0) (F : ℝ≥0 → ℝ≥0∞) :
    (Iio T).indicator F (firstPassageTime p β) = (Iio T).indicator F (cappedBrownianFirstPassage β T p) := by
  classical
  let σ := firstPassageTime p β
  let τ := cappedBrownianFirstPassage β T p
  have ht : τ < T ↔ σ < T := by
    constructor
    · intro h
      have hm := cappedBrownianFirstPassage_mem β T p
      have hc : β ≤ p τ := by
        rcases hm with h | he
        · exact h.2
        · exact (h.ne he).elim
      have he := firstPassageTime_eq_capped_of_hit p β T ⟨τ,(cappedBrownianFirstPassage_le β T p),hc⟩
      simpa [σ,τ,he] using h
    · intro h
      have he := firstPassageTime_eq_capped_of_hit p β T ⟨σ,h.le,firstPassageTime_mem p β hh⟩
      simpa [σ,τ,← he] using h
  change (Iio T).indicator F σ = (Iio T).indicator F τ
  by_cases hs : σ < T
  · have hc := ht.mpr hs
    have he := firstPassageTime_eq_capped_of_hit p β T ⟨σ,hs.le,firstPassageTime_mem p β hh⟩
    grind
  · simp [Set.indicator_apply,mem_Iio,ite_eq_right hs,ite_eq_right (fun h => hs (ht.mp h))]

/-- The full positive-drift first-hit lifetime law is the stopped-likelihood tilt of the zero-drift lifetime law. -/
theorem brownianPath_firstHit_lifetime_map_tilt (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    P.map (fun p => firstPassageTime (driftedBrownianPath a p) β) =
      (P.map (firstPassageTime · β)).withDensity (brownianGaussianLikelihood a · β) := by
  classical
  let σ := fun p => firstPassageTime (driftedBrownianPath a p) β
  let τ := (firstPassageTime · β)
  have hmσ : Measurable σ := (measurable_firstPassageTime β).comp
    (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  have hmτ : Measurable τ := measurable_firstPassageTime β
  have hmW : Measurable (brownianGaussianLikelihood a · β) := by
    unfold brownianGaussianLikelihood
    fun_prop
  apply Measure.ext
  intro S hS
  have he (T : ℝ≥0) : P.map σ (S ∩ Iio T) =
      ((P.map τ).withDensity (brownianGaussianLikelihood a · β)) (S ∩ Iio T) := by
    let F : ℝ≥0 → ℝ≥0∞ := S.indicator (fun _ => 1)
    have hF : Measurable F := measurable_const.indicator hS
    have h1 : Measurable ((Iio T).indicator F) := hF.indicator measurableSet_Iio
    have h2 : Measurable ((Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β)) :=
      (hF.mul hmW).indicator measurableSet_Iio
    /- Positive and zero drift have the exact stopped-likelihood relation on every bounded lifetime interval. -/
    have ht :
        (∫⁻ p, (Iio T).indicator F (firstPassageTime (driftedBrownianPath a p) β) ∂P) =
          ∫⁻ p, (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (firstPassageTime p β) ∂P := by
      classical
      have hmτ := measurable_finite_brownian_stoppingTime _ _ (cappedBrownianFirstPassage_isStoppingTime β T)
      have hmD : Measurable (fun p => cappedBrownianFirstPassage β T (driftedBrownianPath a p)) := hmτ.comp
        (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
      have hr : (fun p => (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (firstPassageTime p β)) =ᵐ[P]
          (fun p => (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (cappedBrownianFirstPassage β T p)) := by
        filter_upwards [brownianPath_zeroDrift_hits_ae P hB β hβ] with p hp
        exact firstPassageTime_capped_indicator _ β hp T _
      rw [lintegral_congr_ae (by
        filter_upwards [brownianPath_positiveDrift_hits_ae P hB a β ha] with p hp
        exact firstPassageTime_capped_indicator _ β hp T F),lintegral_congr_ae hr]
      rw [show (fun p => (Iio T).indicator F (cappedBrownianFirstPassage β T (driftedBrownianPath a p))) =
        {p : BrownianPath | cappedBrownianFirstPassage β T (driftedBrownianPath a p) < T}.indicator
          (fun p => F (cappedBrownianFirstPassage β T (driftedBrownianPath a p))) by
        funext p
        simp only [Set.indicator_apply,mem_Iio,mem_ofPred_eq], show (fun p => (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (cappedBrownianFirstPassage β T p)) =
          {p : BrownianPath | cappedBrownianFirstPassage β T p < T}.indicator
            (fun p => F (cappedBrownianFirstPassage β T p)*brownianGaussianLikelihood a (cappedBrownianFirstPassage β T p) β) by
        funext p
        simp only [Set.indicator_apply,mem_Iio,mem_ofPred_eq],
        lintegral_indicator (measurableSet_lt hmD measurable_const),
        lintegral_indicator (measurableSet_lt hmτ measurable_const)]
      exact brownianPath_drift_firstHit_likelihood_lintegral P hB a β hβ T F hF
    have ht' := ht
    rw [← lintegral_map h2 hmτ, ← lintegral_map h1 hmσ] at ht'
    conv at ht' => lhs; rhs; equals (S ∩ Iio T).indicator (fun _ => 1) =>
      funext t
      by_cases hst : t ∈ S <;> by_cases htt : t < T <;>
        simp only [F,Set.indicator_apply,mem_Iio,mem_inter_iff,hst,htt,ite_true,ite_false,and_true,and_false]
    conv at ht' => rhs; rhs; equals (S ∩ Iio T).indicator (brownianGaussianLikelihood a · β) =>
      funext t
      by_cases hst : t ∈ S <;> by_cases htt : t < T <;>
        simp only [F,Set.indicator_apply,mem_Iio,mem_inter_iff,hst,htt,ite_true,ite_false,
          and_true,and_false,one_mul,zero_mul]
    rw [lintegral_indicator (hS.inter measurableSet_Iio),
      lintegral_indicator (hS.inter measurableSet_Iio), lintegral_one,
      ← withDensity_apply _ (hS.inter measurableSet_Iio)] at ht'
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using ht'
  have hmono : Monotone (fun n : ℕ => S ∩ Iio (n+1)) := by
    intro n m hnm
    exact inter_subset_inter_right S (Iio_subset_Iio (by gcongr))
  rw [← show (⋃ n : ℕ, S ∩ Iio (n+1)) = S by
    ext t
    simp only [mem_iUnion,mem_inter_iff,mem_Iio]
    constructor
    · grind
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt (t : ℝ)
      refine ⟨n,ht,lt_trans ?_ (lt_add_one _)⟩
      exact_mod_cast hn,
    hmono.measure_iUnion, hmono.measure_iUnion]
  congr 1
  funext n
  exact he _
/-- The first-hit lifetime tail is the literal half-normal integral to be differentiated in the density calculation. -/
theorem brownianPath_zeroDrift_firstHit_tail_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | T < firstPassageTime p β} = ENNReal.ofReal (Real.sqrt (2/Real.pi)*
      ∫ x in Icc 0 (β/Real.sqrt T), Real.exp (-x^2/2)) := by
  /- The exact Gaussian interval expression for the actual zero-drift first-hit lifetime tail. -/
  have brownianPath_zeroDrift_firstHit_tail_gaussian :
      P {p | T < firstPassageTime p β} = gaussianReal 0 T (Icc (-β) β) := by
    conv_lhs => equals P {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =>
      have hn : ∀ᵐ p ∂P, (⨆ u : Iic T, p u) ≠ β := by
        rw [ae_iff]
        simpa only [not_not] using brownianPath_runningMaximum_atom_zero P hB β hβ T hT
      apply measure_congr
      filter_upwards [brownianPath_zeroDrift_hits_ae P hB β hβ,hn] with p hp hn
      apply propext
      rw [← not_le, firstPassageTime_le_iff, propext (iff_false_intro (not_not_intro hp)),
        false_or]
      constructor
      · grind
      · intro h hh
        obtain ⟨u,hu,hβu⟩ := hh
        have hm := (brownianPath_barrier_iff_runningMaximum p T β).mp h
        have hl := hβu.trans (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u,hu⟩)
        grind
    rw [brownianPath_barrier_probability_interval P hB β hβ T hT]
    exact (hB.hasLaw_eval T).measure_eq measurableSet_Icc
  exact brownianPath_zeroDrift_firstHit_tail_gaussian ▸ gaussianReal_barrier_integral T hT β hβ.le

/-!
# The actual Gaussian first-hit lifetime density

The zero-drift lifetime tail is the half-normal survival integral. The
fundamental theorem of calculus differentiates it at every positive horizon
and integrates the resulting Gaussian first-hit density on compact intervals.

The actual lifetime measure agrees with that density on every positive
compact interval. A measure-identification lemma exhausts the positive axis
by intervals bounded away from zero. Both measures have zero mass on the
nonpositive axis, so this yields their full equality, including the boundary.

The previously proved stopped likelihood then gives the positive-drift
lifetime density as an equality of actual measures. Every nonnegative lifetime
test integrates against the density. Its total mass and genuine Lebesgue
integrability follow from this actual probability-law identification.

The explicit density is jointly measurable in drift, level and time. Its
heat-kernel and horizon-power forms are identified algebraically. Finally,
the positive conditioned entrance density equals the hitting density
multiplied by the Doob harmonic factor and divided by the positive drift.
This is the scalar entrance cancellation in the first-hit reversal proof.

These statements establish the first-hit density input.
They do not identify any multi-time killed-path law or lifetime-marked
reversed segment; those remain the probabilistic assembly steps.
-/

/-- The real half-normal lifetime survival function on positive horizons. -/
def brownianFirstHitSurvival (β t : ℝ) : ℝ :=
  Real.sqrt (2/Real.pi)*∫ x in (0 : ℝ)..(β/Real.sqrt t), Real.exp (-x^2/2)

/-- The scalar first-hit density, with its literal zero value off the positive time axis. -/
def brownianFirstHitDensity (a β t : ℝ) : ℝ :=
  if 0 < t then β/t*(Real.sqrt (2*Real.pi*t))⁻¹*
    Real.exp (-β^2/(2*t)+a*β-a^2*t/2) else 0

/-- Differentiating the half-normal lifetime survival function gives the zero-drift first-hit density. -/
theorem hasDerivAt_brownianFirstHitSurvival (β t : ℝ) (ht : 0 < t) :
    HasDerivAt (brownianFirstHitSurvival β) (-brownianFirstHitDensity 0 β t) t := by
  have hf : Continuous (fun x => Real.exp (-x^2/2)) := by fun_prop
  have hs0 : Real.sqrt t ≠ 0 := by positivity
  have hi := ((hf.integral_hasStrictDerivAt 0 _).hasDerivAt.comp t ((hasDerivAt_const t β).div (Real.hasDerivAt_sqrt ht.ne') hs0)).const_mul
    (Real.sqrt (2/Real.pi))
  simp only [Function.comp_def,Pi.div_def] at hi
  unfold brownianFirstHitSurvival
  convert hi using 1
  simp only [brownianFirstHitDensity,ite_eq_left ht,zero_mul,zero_pow (by norm_num : 2 ≠ 0),zero_div,add_zero,sub_zero]
  conv_rhs => rhs; lhs; rhs; equals -β^2/(2*t) =>
    conv_lhs => arg 1; arg 1; equals β^2/t => rw [div_pow,Real.sq_sqrt ht.le]
    field_simp
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), ← brownian_gaussian_normalization]
  field_simp [hs0,ht.ne']
  rw [Real.sq_sqrt ht.le]
  ring_nf

/-- The first-hit density is measurable on the whole real time axis. -/
theorem measurable_brownianFirstHitDensity (a β : ℝ) : Measurable (brownianFirstHitDensity a β) := by
  classical
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  fun_prop

/-- The first-hit density is nonnegative at every time for a nonnegative level. -/
theorem brownianFirstHitDensity_nonneg (a β t : ℝ) (hβ : 0 ≤ β) : 0 ≤ brownianFirstHitDensity a β t := by
  classical
  by_cases ht : 0 < t
  · simp only [brownianFirstHitDensity,ite_eq_left ht]
    positivity
  · simp [brownianFirstHitDensity, ite_eq_right ht]

/-- The source's Gaussian stopped likelihood multiplies the zero-drift density into the drifted density. -/
theorem brownianFirstHitDensity_tilt (a β t : ℝ) :
    brownianFirstHitDensity a β t = brownianFirstHitDensity 0 β t*Real.exp (a*β-a^2*t/2) := by
  classical
  by_cases ht : 0 < t
  · have he : -β^2/(2*t)+a*β-a^2*t/2 = -β^2/(2*t)+(a*β-a^2*t/2) := by ring_nf
    simp only [brownianFirstHitDensity,ite_eq_left ht,zero_mul,zero_pow (by norm_num : 2 ≠ 0),zero_div,add_zero,sub_zero,
      he,Real.exp_add,mul_assoc]
  · simp [brownianFirstHitDensity,ite_eq_right ht,zero_mul]

/-- The first-hit density is continuous at every positive horizon. -/
theorem continuousAt_brownianFirstHitDensity (a β t : ℝ) (ht : 0 < t) :
    ContinuousAt (brownianFirstHitDensity a β) t := by
  have hb : ContinuousAt (fun u => β/u*(Real.sqrt (2*Real.pi*u))⁻¹*
      Real.exp (-β^2/(2*u)+a*β-a^2*u/2)) t := by fun_prop (disch := positivity)
  exact hb.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change 0 < u at hu
    simp only [brownianFirstHitDensity,ite_eq_left hu])

/-- The actual zero-drift lifetime measure has the scalar survival function as its positive real tail. -/
theorem brownianPath_zeroDrift_firstHit_real_tail (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) (t : ℝ) (ht : 0 < t) :
    (P.map (fun p => (firstPassageTime p β : ℝ))).real (Ioi t) = brownianFirstHitSurvival β t := by
  let T := NNReal.mk t ht.le
  have hT : T ≠ 0 := by
    intro he
    exact ht.ne' (congrArg (fun u : ℝ≥0 => (u : ℝ)) he)
  have hm : Measurable (fun p => (firstPassageTime p β : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_firstPassageTime β)
  rw [Measure.real,Measure.map_apply hm measurableSet_Ioi]
  rw [show (fun p => (firstPassageTime p β : ℝ)) ⁻¹' Ioi t =
    {p : BrownianPath | T < firstPassageTime p β} by ext p; rfl,
    brownianPath_zeroDrift_firstHit_tail_integral P hB β hβ T hT]
  change (ENNReal.ofReal (Real.sqrt (2/Real.pi)*∫ x in Icc (0 : ℝ) (β/Real.sqrt t), Real.exp (-x^2/2))).toReal = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun x => (Real.exp_pos _).le)))]
  unfold brownianFirstHitSurvival
  rw [intervalIntegral.integral_of_le (by positivity),integral_Icc_eq_integral_Ioc]

/-- On every positive compact time interval, the actual zero-drift lifetime law equals its explicit first-hit density. -/
theorem brownianPath_zeroDrift_firstHit_density_Ioc (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    P.map (fun p => (firstPassageTime p β : ℝ)) (Ioc s t) =
      volume.withDensity (fun u => ENNReal.ofReal (brownianFirstHitDensity 0 β u)) (Ioc s t) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  calc
    _ = ENNReal.ofReal ((P.map (fun p => (firstPassageTime p β : ℝ))).real (Ioc s t)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (∫ u in Ioc s t, brownianFirstHitDensity 0 β u) := by
      /- The zero-drift density integrates to the survival-function drop on every positive compact time interval. -/
      conv_lhs => arg 1; rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi hst.le) measurableSet_Ioi (measure_ne_top _ _),
          brownianPath_zeroDrift_firstHit_real_tail P hB β hβ s hs,
          brownianPath_zeroDrift_firstHit_real_tail P hB β hβ t (hs.trans hst)]
      congr 1
      symm
      have hc : ContinuousOn (brownianFirstHitDensity 0 β) (Icc s t) := by
        intro u hu
        exact (continuousAt_brownianFirstHitDensity 0 β u (hs.trans_le hu.1)).continuousWithinAt
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (by
        intro u hu
        have hu' : u ∈ Icc s t := by simpa [uIcc_of_le hst.le] using hu
        simpa only [Pi.neg_def,Pi.neg_apply,neg_neg] using (hasDerivAt_brownianFirstHitSurvival β u (hs.trans_le hu'.1)).neg) (hc.intervalIntegrable_of_Icc hst.le)
      rw [intervalIntegral.integral_of_le hst.le] at he
      exact he.trans (by ring_nf)
  rw [withDensity_apply _ measurableSet_Ioc,ofReal_integral_eq_lintegral_ofReal (((ContinuousOn.integrableOn_Icc (by
    intro u hu
    exact (continuousAt_brownianFirstHitDensity 0 β u (hs.trans_le hu.1)).continuousWithinAt))).mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (fun u => brownianFirstHitDensity_nonneg 0 β u hβ.le))]
/-- Measures supported on positive times are identified by their masses on positive compact intervals. -/
theorem brownian_measure_eq_of_positive_Ioc (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (hμ0 : μ (Iic 0) = 0) (hν0 : ν (Iic 0) = 0)
    (hI : ∀ s t : ℝ, 0 < s → s < t → μ (Ioc s t) = ν (Ioc s t)) : μ = ν := by
  have hδ (δ : ℝ) (hδ : 0 < δ) : μ.restrict (Ioi δ) = ν.restrict (Ioi δ) := by
    apply Measure.ext_of_Ioc'
      _ _ (fun _ _ _ => measure_ne_top _ _)
    intro a b hab
    rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
    by_cases hb : δ < b
    · have he : Ioc a b ∩ Ioi δ = Ioc (max a δ) b := by
        ext t
        simp only [mem_inter_iff,mem_Ioc,mem_Ioi,max_lt_iff]
        tauto
      grind
    · have he : Ioc a b ∩ Ioi δ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro t ⟨ht,hδt⟩
        exact (lt_of_lt_of_le hδt ht.2).not_ge (le_of_not_gt hb)
      simp [he, measure_empty]
  have hm := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    rw [show {a : ℝ | a ∉ Ioi 0} = Iic 0 by ext a; simp only [mem_ofPred_eq,mem_Ioi,mem_Iic,not_lt]]
    exact hμ0)
  have hn := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    rw [show {a : ℝ | a ∉ Ioi 0} = Iic 0 by ext a; simp only [mem_ofPred_eq,mem_Ioi,mem_Iic,not_lt]]
    exact hν0)
  rw [← hm,← hn]
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
  have hmono : Monotone (fun n : ℕ => S ∩ Ioi (1/(n+1))) := by
    intro n m hnm
    exact inter_subset_inter_right S (Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have hu : (⋃ n : ℕ, S ∩ Ioi (1/(n+1))) = S ∩ Ioi 0 := by
    ext t
    simp only [mem_iUnion,mem_inter_iff,mem_Ioi]
    constructor
    · rintro ⟨n,ht,hε⟩
      exact ⟨ht,(by positivity : 0 < 1/((n : ℝ)+1)).trans hε⟩
    · rintro ⟨ht,hpos⟩
      obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hpos)).exists
      grind
  rw [← hu,hmono.measure_iUnion,hmono.measure_iUnion]
  congr 1
  funext n
  simpa using congrArg (· S) (hδ _ (by positivity))

/-- The actual positive-drift first-hit lifetime, including its full real time law, has the source's explicit hitting density. -/
theorem brownianPath_positiveDrift_firstHit_density_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    P.map (fun p => (firstPassageTime (driftedBrownianPath a p) β : ℝ)) =
      volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity a β t)) := by
  /- The whole actual zero-drift first-hit lifetime law has its explicit Gaussian hitting density. -/
  let σ := fun p => firstPassageTime (driftedBrownianPath a p) β
  let τ := (firstPassageTime · β)
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (a*β-a^2*t/2))
  have hmσ : Measurable σ := (measurable_firstPassageTime β).comp
    (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  have hmτ : Measurable τ := measurable_firstPassageTime β
  have hc : Measurable (fun t : ℝ≥0 => (t : ℝ)) := NNReal.continuous_coe.measurable
  have hw : Measurable w := by fun_prop
  have ht : (P.map τ).map (fun t : ℝ≥0 => (t : ℝ)) = P.map (fun p => (τ p : ℝ)) := by
    simp [Measure.map_map hc hmτ, Function.comp_def]
  rw [← show (P.map σ).map (fun t : ℝ≥0 => (t : ℝ)) = P.map (fun p => (σ p : ℝ)) by
    simp [Measure.map_map hc hmσ, Function.comp_def],
    brownianPath_firstHit_lifetime_map_tilt P hB a β ha hβ]
  conv_lhs => rhs; rhs; equals fun t : ℝ≥0 => w t =>
    funext t
    rfl
  rw [brownian_map_withDensity_comp _ _ hc w hw, ht]
  conv_lhs => lhs; equals volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity 0 β t)) =>
    let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
    have hm : Measurable (fun p => (firstPassageTime p β : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (measurable_firstPassageTime β)
    apply brownian_measure_eq_of_positive_Ioc
    · rw [Measure.map_apply hm measurableSet_Iic]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [brownianPath_zeroDrift_firstHit_ae P hB β hβ] with p hp
      exact not_le.mpr (NNReal.coe_pos.mpr hp.1)
    · rw [withDensity_apply _ measurableSet_Iic]
      apply (lintegral_eq_zero_iff (measurable_brownianFirstHitDensity 0 β).ennreal_ofReal).mpr
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp [brownianFirstHitDensity, ite_eq_right (not_lt.mpr ht), ENNReal.ofReal_zero]
    · intro s t hs hst
      exact brownianPath_zeroDrift_firstHit_density_Ioc P hB β hβ s t hs hst
  rw [← withDensity_mul volume (measurable_brownianFirstHitDensity 0 β).ennreal_ofReal hw]
  congr 1
  funext t
  change ENNReal.ofReal (brownianFirstHitDensity 0 β t)*ENNReal.ofReal (Real.exp (a*β-a^2*t/2)) = _
  rw [← ENNReal.ofReal_mul (brownianFirstHitDensity_nonneg 0 β t hβ.le),← brownianFirstHitDensity_tilt]

/-- Normalize the full first-hit density to the horizon-power form used by the entrance law. -/
theorem brownianFirstHitDensity_normalized (a β t : ℝ) (ht : 0 < t) :
    brownianFirstHitDensity a β t = Real.sqrt (2/Real.pi)*t^(-(3/2 : ℝ))*β/2*
      Real.exp (-β^2/(2*t)+a*β-a^2*t/2) := by
  rw [brownianFirstHitDensity,ite_eq_left ht]
  conv_lhs => lhs; equals β*((Real.sqrt (2*Real.pi*t))⁻¹/t) => ring_nf
  conv_lhs => lhs; rhs; equals Real.sqrt (2/Real.pi)/2*t^(-(3/2 : ℝ)) =>
    rw [Real.rpow_neg ht.le, show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add ht,
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
      ← brownian_gaussian_normalization]
    ring
  ring_nf

/-- The entrance density equals the hitting density times its Doob harmonic factor. -/
theorem conditionedPositiveEntranceDensity_eq_firstHit (a t β : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hβ : 0 < β) :
    conditionedPositiveEntranceDensity a t β = conditionedH a β*brownianFirstHitDensity a β t/a := by
  rw [conditionedPositiveEntranceDensity,ite_eq_left (show 0 ≤ a ∧ 0 < t ∧ 0 < β from ⟨ha.le,ht,hβ⟩),
    ite_eq_right ha.ne',brownianFirstHitDensity_normalized a β t ht]
  conv_rhs => lhs; rhs; rhs; rhs; equals (-β^2/(2*t)-a^2*t/2)+a*β => ring_nf
  rw [Real.exp_add]
  symm
  trans (conditionedH a β*Real.exp (a*β))*Real.sqrt (2/Real.pi)*t^(-(3/2 : ℝ))*β/2*
    Real.exp (-β^2/(2*t)-a^2*t/2)/a
  · ring_nf
  rw [show conditionedH a β*Real.exp (a*β) = 2*Real.sinh (a*β) by
      rw [conditionedH,ite_eq_right ha.ne',Real.sinh_eq,sub_mul,one_mul]
      conv_lhs => rhs; equals Real.exp (-(a*β)) =>
        rw [← Real.exp_add]
        congr 1
        ring_nf
      ring_nf]; ring_nf
/-- The hitting density is jointly measurable in drift, level and time. -/
theorem measurable_brownianFirstHitDensity_joint :
    Measurable (fun z : ℝ × ℝ × ℝ => brownianFirstHitDensity z.1 z.2.1 z.2.2) := by
  classical
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)) _ measurable_const
  fun_prop

/-!
# Actual killed Brownian Markov laws

The raw past at a deterministic horizon contains the whole stopped continuous
path. Its joint law with the shifted full future is the actual product law,
obtained from the already proved bounded raw stopping-time restart. Every
jointly measurable nonnegative past/future test therefore satisfies Tonelli's
factorization on the original path space.

Lower survival is measurable both in that raw past and jointly in the initial
state and future path. Splitting survival at a deterministic horizon is a
pointwise identity, including the common endpoint. These facts identify the
actual two-time killed endpoint law with the product of the two Gaussian
killed transition kernels, for either sign of the drift. They also give the
weak Chapman--Kolmogorov identity and the full product-density pushforward.
The density has mass at most one because it describes actual surviving paths.

A separate deterministic argument identifies a first hit after a horizon
with that horizon plus the first hit by the shifted future path. It respects
the empty-hit convention by requiring an actual hit. Positive drift
supplies that condition almost surely. The remaining level is positive on
the pre-hit event, so the proved first-hit density applies there.

This is an actual law construction, rather than a killed-Markov assumption.
The ceiling-grid reversed marked-path law still requires its lifetime and
multi-time assembly; these two-time identities alone do not prove reversal.
-/

/-- A raw-history evaluation is measurable at every later deterministic horizon. -/
theorem measurable_brownianPath_eval_raw (s t : ℝ≥0) (ht : t ≤ s) :
    Measurable[brownianRawFiltration (fun u (p : BrownianPath) => p u)
      ContinuousMap.measurable_eval s] (· t) := Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

/-- The entire path stopped at a deterministic time is measurable in the raw past. -/
theorem measurable_stopBrownianPath_raw (s : ℝ≥0) :
    Measurable[brownianRawFiltration (fun u p => p u)
      ContinuousMap.measurable_eval s] (stopBrownianPath · s) := by
  let := brownianRawFiltration (fun u (p : BrownianPath) => p u) ContinuousMap.measurable_eval s
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_brownianPath_eval_raw s _ (min_le_right _ _)

/-- A deterministic raw-past observable and the actual full future path have product law. -/
theorem brownianPath_deterministic_restart_joint_map {E : Type*} [MeasurableSpace E]
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (s : ℝ≥0) (X : BrownianPath → E)
    (hX : Measurable[brownianRawFiltration (fun u (p : BrownianPath) => p u)
      (fun u => ContinuousMap.measurable_eval u) s] X) :
    P.map (fun p => (X p,brownianShiftPath s p)) = (P.map X).prod P := by
  apply brownianPath_bounded_restart_joint_map P hB _
    (isStoppingTime_const _ s) s (fun _ => le_rfl) X
  rw [IsStoppingTime.measurableSpace_const]
  exact hX

/-- Every jointly measurable past/future test integrates against the actual independent future law. -/
theorem brownianPath_deterministic_restart_lintegral {E : Type*} [MeasurableSpace E]
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (s : ℝ≥0) (X : BrownianPath → E)
    (hX : Measurable[brownianRawFiltration (fun u (p : BrownianPath) => p u)
      (fun u => ContinuousMap.measurable_eval u) s] X)
    (F : E × BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (X p,brownianShiftPath s p) ∂P) =
      ∫⁻ p, ∫⁻ q, F (X p,q) ∂P ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmX := hX.mono ((brownianRawFiltration _ _).le s) le_rfl
  calc
    _ = ∫⁻ z, F z ∂P.map (fun p => (X p,brownianShiftPath s p)) :=
      (lintegral_map hF (hmX.prodMk (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)))).symm
    _ = ∫⁻ z, F z ∂(P.map X).prod P := by
      rw [brownianPath_deterministic_restart_joint_map P hB s X hX]
    _ = ∫⁻ x, ∫⁻ q, F (x,q) ∂P ∂P.map X := lintegral_prod F hF.aemeasurable
  exact lintegral_map (show Measurable (fun x => ∫⁻ q, F (x,q) ∂P) from Measurable.lintegral_prod_right hF) hmX

/-- The finite-horizon positive-half-line survival event for a path started at a real state. -/
def brownianLowerSurvival (a x : ℝ) (T : ℝ≥0) : Set BrownianPath :=
  {p | ∀ u : ℝ≥0, u ≤ T → 0 ≤ x+p u+a*(u : ℝ)}

/-- Stopping at a horizon preserves its lower survival event pointwise. -/
theorem stopBrownianPath_lowerSurvival (a x : ℝ) (T : ℝ≥0) (p : BrownianPath) :
    stopBrownianPath p T ∈ brownianLowerSurvival a x T ↔ p ∈ brownianLowerSurvival a x T := by
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro hu
  change (0 ≤ x+p _+_) ↔ _
  rw [min_eq_left hu]

/-- Lower survival is a measurable event on the continuous-path carrier. -/
theorem measurableSet_brownianLowerSurvival (a x : ℝ) (T : ℝ≥0) :
    MeasurableSet (brownianLowerSurvival a x T) := by
  have he : brownianLowerSurvival a x T =
      (fun p => -p) ⁻¹' {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u+(-a)*u ≤ x} := by
    ext p
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro hu
    change _ ↔ -p u+_ ≤ x
    constructor <;> intro h <;> linarith
  exact he ▸ (measurableSet_brownianPath_drift_barrier _ x T).preimage measurable_neg

/-- Survival is jointly measurable in the initial state and the actual future path. -/
theorem measurableSet_brownianLowerSurvival_joint (a : ℝ) (T : ℝ≥0) :
    MeasurableSet {z : ℝ × BrownianPath | z.2 ∈ brownianLowerSurvival a z.1 T} := by
  have he : {z : ℝ × BrownianPath | z.2 ∈ brownianLowerSurvival a z.1 T} =
      {z | (⨆ u : Iic T, brownianDriftPath (-a) (-z.2) u) ≤ z.1} := by
    ext z
    change (∀ u : ℝ≥0, u ≤ T → 0 ≤ z.1+z.2 u+a*u) ↔
      _ ≤ _
    rw [← brownianPath_barrier_iff_runningMaximum]
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro hu
    change _ ↔ -z.2 u+(-a)*u ≤ z.1
    constructor <;> intro h <;> linarith
  exact he ▸ measurableSet_le (((measurable_brownianPath_runningMaximum T).mono ((brownianRawFiltration _ _).le T) le_rfl).comp (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_snd.neg))) measurable_fst

/-- A surviving past can be tested jointly with the independent full Brownian future. -/
theorem brownianPath_surviving_restart_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a x : ℝ) (s : ℝ≥0)
    (F : ℝ × BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in brownianLowerSurvival a x s, F (x+p s+a*s,brownianShiftPath s p) ∂P) =
      ∫⁻ p in brownianLowerSurvival a x s, ∫⁻ q, F (x+p s+a*s,q) ∂P ∂P := by
  classical
  let J : BrownianPath × BrownianPath → ℝ≥0∞ := fun z =>
    if z.1 ∈ brownianLowerSurvival a x s then F (x+z.1 s+a*s,z.2) else 0
  have hh := brownianPath_deterministic_restart_lintegral P hB s
    _ (measurable_stopBrownianPath_raw s) J (Measurable.ite
      ((measurableSet_brownianLowerSurvival a x s).preimage measurable_fst)
      (hF.comp (((measurable_const.add ((ContinuousMap.measurable_eval s).comp measurable_fst)).add measurable_const).prodMk measurable_snd))
      measurable_const)
  have hl : (fun p => J (stopBrownianPath p s,brownianShiftPath s p)) =
      (brownianLowerSurvival a x s).indicator
        (fun p => F (x+p s+a*s,brownianShiftPath s p)) := by
    funext p
    have he : stopBrownianPath p s s = p s := by
      change p _ = _
      rw [min_self]
    simp only [J,Set.indicator_apply,stopBrownianPath_lowerSurvival,he]
  have hr : (fun p => ∫⁻ q, J (stopBrownianPath p s,q) ∂P) =
      (brownianLowerSurvival a x s).indicator
        (fun p => ∫⁻ q, F (x+p s+a*s,q) ∂P) := by
    funext p
    by_cases hp : p ∈ brownianLowerSurvival a x s
    · have he : stopBrownianPath p s s = p s := by
        change p _ = _
        rw [min_self]
      simp [J,Set.indicator_apply,stopBrownianPath_lowerSurvival,ite_eq_left hp,he]
    · simp [J, Set.indicator_apply, stopBrownianPath_lowerSurvival, ite_eq_right hp]
  rw [hl,hr,lintegral_indicator (measurableSet_brownianLowerSurvival a x s),
    lintegral_indicator (measurableSet_brownianLowerSurvival a x s)] at hh
  exact hh

/-- A first hit strictly after a deterministic time is the shifted future first hit plus that time. -/
theorem firstPassageTime_eq_add_shift (p : BrownianPath) (c : ℝ) (s : ℝ≥0)
    (hh : ∃ u : ℝ≥0, c ≤ p u) (hs : s < firstPassageTime p c) :
    firstPassageTime p c = s+firstPassageTime (brownianShiftPath s p) (c-p s) := by
  let τ := firstPassageTime p c
  let σ := firstPassageTime (brownianShiftPath s p) (c-p s)
  have hsτ := hs.le
  have hf : ∃ u : ℝ≥0, c-p s ≤ brownianShiftPath s p u := by
    refine ⟨τ-s,?_⟩
    change _ ≤ p (s+(τ-s))-p s
    exact add_tsub_cancel_of_le hsτ ▸ sub_le_sub_right (firstPassageTime_mem p c hh) _
  have hσ : σ ≤ τ-s := by
    apply csInf_le (OrderBot.bddBelow _)
    change _ ≤ p (s+(τ-s))-p s
    exact add_tsub_cancel_of_le hsτ ▸ sub_le_sub_right (firstPassageTime_mem p c hh) _
  have hτ : τ ≤ s+σ := by
    apply csInf_le (OrderBot.bddBelow _)
    change c ≤ _
    have hm := firstPassageTime_mem _ _ hf
    change _ ≤ p (s+σ)-p s at hm
    linarith
  apply le_antisymm hτ
  have hl : s+σ ≤ s+(τ-s) := by gcongr
  rwa [add_tsub_cancel_of_le hsτ] at hl

/-- Shifting a drifted path adds the same deterministic drift to its shifted Brownian increments. -/
theorem brownianShiftPath_drift (a : ℝ) (s : ℝ≥0) (p : BrownianPath) :
    brownianShiftPath s (driftedBrownianPath a p) =
      driftedBrownianPath a (brownianShiftPath s p) := by
  ext u
  change (p (s+u)+a*((s+u : ℝ≥0) : ℝ))-(p s+a*(s : ℝ)) =
    (p (s+u)-p s)+a*(u : ℝ)
  push_cast
  ring_nf

/-!
# Joint pre-hit states, lifetimes and raw pasts

A raw-past event can be retained in the deterministic full-future restart law.
The proof applies the actual product law to the observable together with its
event indicator, then uses Tonelli. Drifted barrier events belong to the raw
past. An actual finite first hit exceeds a horizon exactly when the whole
past is strictly below its level; maximum atomlessness identifies this event
with the closed barrier almost surely under the positive-drift Brownian law.

The surviving remaining level has the negative-drift killed transition
kernel. The shifted first-hit clock is jointly measurable in that level and
its actual future Brownian path. Restart at the deterministic horizon and the
proved full hitting density therefore identify the complete joint law of the
remaining level and the absolute lifetime. Both its nonnegative test identity
and its product-density pushforward are actual measure equalities.

The same argument retains every raw-past observable, including the entire
stopped continuous path, in the conditional remaining-lifetime identity.
All tests are nonnegative; no auxiliary integrability assumption is added.
Finite lifetime cells integrate the hitting density over the translated cell
while retaining every past test. This supplies actual cell identities for the
ceiling approximation rather than assuming a first-hit reversal law.

The joint density is supported on positive states and positive remaining
times. Its mass is exactly the actual pre-hit probability and hence at most
one. No assertion of Markov restart at a last exit is used here. Multi-time
killed paths and the reversed lifetime-marked limit remain to be assembled.
-/

/-- Every raw-past event can be retained while integrating a jointly measurable past/future test. -/
theorem brownianPath_past_event_restart_lintegral {E : Type*} [MeasurableSpace E]
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P)
    (s : ℝ≥0) (A : Set BrownianPath)
    (hA : MeasurableSet[brownianRawFiltration (fun u p => p u)
      ContinuousMap.measurable_eval s] A)
    (X : BrownianPath → E)
    (hX : Measurable[brownianRawFiltration (fun u (p : BrownianPath) => p u)
      (fun u => ContinuousMap.measurable_eval u) s] X)
    (F : E × BrownianPath → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in A, F (X p,brownianShiftPath s p) ∂P) =
      ∫⁻ p in A, ∫⁻ q, F (X p,q) ∂P ∂P := by
  classical
  let I : BrownianPath → ℝ≥0∞ := A.indicator (fun _ => 1)
  let J : (E × ℝ≥0∞) × BrownianPath → ℝ≥0∞ := fun z => z.1.2*F (z.1.1,z.2)
  have hJ : Measurable J := (measurable_snd.comp measurable_fst).mul
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hh := brownianPath_deterministic_restart_lintegral P hB s (fun p => (X p,I p))
    (hX.prodMk (measurable_const.indicator hA)) J hJ
  have hAg : MeasurableSet A := (brownianRawFiltration _ _).le s A hA
  have he (p : BrownianPath) (q : BrownianPath) : J ((X p,I p),q) = A.indicator (fun p => F (X p,q)) p := by
    by_cases hp : p ∈ A <;> simp only [J,I,Set.indicator_apply,hp,ite_true,ite_false,one_mul,zero_mul]
  have hr : (fun p => ∫⁻ q, J ((X p,I p),q) ∂P) = A.indicator
      (fun p => ∫⁻ q, F (X p,q) ∂P) := by
    funext p
    by_cases hp : p ∈ A
    · simp [he,Set.indicator_apply,ite_eq_left hp]
    · simp [he, Set.indicator_apply, ite_eq_right hp]
  rw [show (fun p => J ((X p,I p),brownianShiftPath s p)) = A.indicator
      (fun p => F (X p,brownianShiftPath s p)) by
    funext p
    exact he p _,
    hr, lintegral_indicator hAg, lintegral_indicator hAg] at hh
  exact hh

/-- A drifted upper barrier is measurable in the raw past of its finite horizon. -/
theorem measurableSet_brownianPath_drift_barrier_raw (a c : ℝ) (s : ℝ≥0) :
    MeasurableSet[brownianRawFiltration (fun u p => p u)
      ContinuousMap.measurable_eval s]
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} := by
  have hm := (measurableSet_brownianPath_drift_barrier a c s).preimage (measurable_stopBrownianPath_raw s)
  have he : (stopBrownianPath · s) ⁻¹'
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} =
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} := by
    ext p
    apply forall_congr'
    intro u
    apply imp_congr_right
    intro hu
    change (p _+_ ≤ c) ↔ _
    rw [min_eq_left hu]
  rwa [he] at hm

/-- A nonempty first-hit clock exceeds a horizon exactly when all earlier values are strictly below the level. -/
theorem firstPassageTime_gt_iff_strict_barrier (p : BrownianPath) (c : ℝ) (s : ℝ≥0)
    (hh : ∃ u : ℝ≥0, c ≤ p u) :
    s < firstPassageTime p c ↔ ∀ u : ℝ≥0, u ≤ s → p u < c := by
  rw [← not_le,firstPassageTime_le_iff]
  grind

/-- The literal actual pre-hit event agrees almost surely with the closed finite-horizon upper barrier. -/
theorem brownianPath_positiveDrift_firstHit_event_ae (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (s : ℝ≥0) (hs : s ≠ 0) :
    {p : BrownianPath | s < firstPassageTime (driftedBrownianPath a p) c} =ᵐ[P]
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} := by
  /- Strict and closed finite-horizon drifted barriers differ only on a null maximum atom. -/
  have brownianPath_drift_barrier_ae_strict :
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} =ᵐ[P]
        {p | ∀ u : ℝ≥0, u ≤ s → p u+a*u < c} := by
    have hn : ∀ᵐ p ∂P, (⨆ u : Iic s, driftedBrownianPath a p u) ≠ c := by
      rw [ae_iff]
      simpa only [not_not] using brownianPath_drift_runningMaximum_atom_zero P hB a c hc s hs
    filter_upwards [hn] with p hp
    apply propext
    constructor
    · intro h u hu
      exact (le_ciSup (brownianPath_Iic_bddAbove _ s) ⟨u,hu⟩).trans_lt (lt_of_le_of_ne ((brownianPath_barrier_iff_runningMaximum _ s c).mp h) hp)
    · grind
  have he : {p : BrownianPath | s < firstPassageTime (driftedBrownianPath a p) c} =ᵐ[P]
      {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u < c} := by
    filter_upwards [brownianPath_positiveDrift_hits_ae P hB a c ha] with p hp
    exact propext (firstPassageTime_gt_iff_strict_barrier _ c s hp)
  exact he.trans (brownianPath_drift_barrier_ae_strict).symm

/-- Every nonnegative remaining-level test before the upper barrier integrates against the actual killed kernel. -/
theorem brownianPath_upperKilled_remaining_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (hc : 0 < c)
    (s : ℝ≥0) (hs : s ≠ 0) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c},
      F (c-(p s+a*s)) ∂P) =
      ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)*F y := by
  calc
    _ = ∫⁻ y, F y ∂(P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c}).map
        (fun p => c-(p s+a*s)) := (lintegral_map hF (measurable_const.sub ((ContinuousMap.measurable_eval s).add measurable_const))).symm
    _ = ∫⁻ y, F y ∂volume.withDensity (fun y => ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)) := by
      /- The actual pre-hit remaining level has the negative-drift killed endpoint density. -/
      have brownianPath_upperKilled_remaining_map :
          (P.restrict {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c}).map
            (fun p => c-(p s+a*(s : ℝ))) =
            volume.withDensity (fun y => ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)) := by
        have hm : Measurable (fun p : BrownianPath => p s+a*(s : ℝ)) :=
          (ContinuousMap.measurable_eval s).add measurable_const
        have he := brownianPath_lowerKilled_endpoint_map_eq_upper P hB (-a) c s
        rw [neg_neg,Measure.map_map (show Measurable (fun y : ℝ => c-y) from
          measurable_const.sub measurable_id) hm] at he
        simp only [Function.comp_def] at he
        exact he.symm ▸ brownianPath_lowerKilled_endpoint_map P hB _ c hc s hs
      rw [brownianPath_upperKilled_remaining_map]
  exact lintegral_withDensity_eq_lintegral_mul volume
    ((measurable_brownianKilledTransitionPDF _ s).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal hF

/-- The first-hit clock of a future path is jointly measurable in that future and its remaining level. -/
theorem measurable_firstPassageTime_drift_joint (a : ℝ) :
    Measurable (fun z : ℝ × BrownianPath => firstPassageTime (driftedBrownianPath a z.2) z.1) := by
  exact measurable_firstPassageTime_joint.comp (measurable_fst.prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_snd)))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-!
# Actual finite-dimensional first-hit laws with the lifetime mark

Finite positive elapsed times give strictly ordered positive observation
horizons. The remaining-level samples split pointwise into the first state
and the samples of the shifted full future. The whole actual marked finite
observation map is jointly measurable in the starting level and path.

The first-hit state/full-future law is the negative-drift killed-state density
multiplied by the original Brownian future law. It follows from the raw-past
restart and the actual one-step surviving state measure; no conditional path
law is assumed. The shifted clock identity splits the pre-hit event at the
complete observation horizon into its first-step pre-hit event and its
future pre-hit event, including the absolute lifetime mark.

Induction over the number of observations identifies every nonnegative
measurable finite observation/lifetime test with the iterated killed/hitting
integral. The base case is the actual full hitting density, including the
positive-lifetime boundary. Every subsequent step uses the actual state and
full-future law. Measurability of the iterated integral is proved with an
arbitrary external measurable parameter so later state integrations retain
all their earlier observations.

The observation times lie below the final horizon, which equals their last
observation time and the sum of the elapsed times. Every observed remaining
level is positive on the pre-hit event. The resulting finite marked measure
has exactly the actual survival mass. Its tests preserve order and every
bounded test is bounded by the same constant.

These are the actual deterministic finite marked laws needed by the ceiling
reversal argument. Passing from deterministic samples to samples indexed by
the random lifetime and identifying the conditioned last-exit marked law are
separate assembly steps, and neither is asserted by this module.
-/

/-- Absolute observation times obtained from a finite tuple of elapsed times. -/
def brownianFirstHitTimes : (n : ℕ) → (Fin n → ℝ≥0) → Fin n → ℝ≥0
  | 0, _ => fun i => Fin.elim0 i
  | n+1, ds => Fin.cons (ds 0) (fun i => ds 0+brownianFirstHitTimes n (Fin.tail ds) i)

/-- The horizon of a finite tuple of elapsed times. -/
def brownianFirstHitHorizon : (n : ℕ) → (Fin n → ℝ≥0) → ℝ≥0
  | 0, _ => 0
  | n+1, ds => ds 0+brownianFirstHitHorizon n (Fin.tail ds)

/-- Remaining-level samples at all the finite deterministic observation times. -/
def brownianFirstHitSamples (n : ℕ) (ds : Fin n → ℝ≥0) (a c : ℝ) (p : BrownianPath) : Fin n → ℝ :=
  fun i => c-(p (brownianFirstHitTimes n ds i)+a*(brownianFirstHitTimes n ds i : ℝ))

/-- Joint measurability of the actual finite sample tuple in the starting level and path. -/
theorem measurable_brownianFirstHitSamples (n : ℕ) (ds : Fin n → ℝ≥0) (a : ℝ) :
    Measurable (fun z : ℝ × BrownianPath => brownianFirstHitSamples n ds a z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_fst.sub (((ContinuousMap.measurable_eval _).comp measurable_snd).add measurable_const)

/-- Inserting a scalar at the beginning of a finite real tuple is jointly measurable. -/
theorem measurable_fin_cons_real (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) z.1 z.2) := by
  fun_prop

/-- The actual deterministic sample tuple splits into the first remaining level and shifted future samples. -/
theorem brownianFirstHitSamples_cons (n : ℕ) (ds : Fin (n+1) → ℝ≥0) (a c : ℝ) (p : BrownianPath) :
    brownianFirstHitSamples (n+1) ds a c p = Fin.cons (c-(p (ds 0)+a*ds 0))
      (brownianFirstHitSamples n (Fin.tail ds) a (c-(p (ds 0)+a*ds 0)) (brownianShiftPath (ds 0) p)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [brownianFirstHitSamples,brownianFirstHitTimes,Fin.cons_succ]
    change c-(p (ds 0+brownianFirstHitTimes n (Fin.tail ds) j)+
      a*((ds 0+brownianFirstHitTimes n (Fin.tail ds) j : ℝ≥0) : ℝ)) =
      (c-(p (ds 0)+a*(ds 0 : ℝ)))-((p (ds 0+brownianFirstHitTimes n (Fin.tail ds) j)-p (ds 0))+
        a*(brownianFirstHitTimes n (Fin.tail ds) j : ℝ))
    push_cast
    ring_nf

/-- The killed/hitting iterated integral for a finite deterministic sample tuple and its absolute lifetime. -/
def brownianFirstHitFiniteIntegral (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (((Fin n → ℝ) × ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, c, H => ∫⁻ t, ENNReal.ofReal (brownianFirstHitDensity a c t)*H ((fun i : Fin 0 => Fin.elim0 i),t)
  | n+1, ds, c, H => ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c y)*
      brownianFirstHitFiniteIntegral a n (Fin.tail ds) y
        (fun z => H (Fin.cons y z.1,(ds 0 : ℝ)+z.2))

/-- The actual finite sample tuple and first-hit lifetime are jointly measurable in level and path. -/
theorem measurable_brownianFirstHitObservation (n : ℕ) (ds : Fin n → ℝ≥0) (a : ℝ) :
    Measurable (fun z : ℝ × BrownianPath =>
      (brownianFirstHitSamples n ds a z.1 z.2,(firstPassageTime (driftedBrownianPath a z.2) z.1 : ℝ))) :=
  (measurable_brownianFirstHitSamples n ds a).prodMk
    (NNReal.continuous_coe.measurable.comp (measurable_firstPassageTime_drift_joint a))

/-- Prepending a sampled state and translating the lifetime clock is jointly measurable. -/
theorem measurable_brownianFirstHit_prepend (n : ℕ) (s : ℝ≥0) :
    Measurable (fun z : ℝ × ((Fin n → ℝ) × ℝ) =>
      (Fin.cons (α := fun _ : Fin (n+1) => ℝ) z.1 z.2.1,(s : ℝ)+z.2.2)) := by
  fun_prop

/-- Finite future observations retained only before their last horizon form a jointly measurable test. -/
theorem measurable_brownianFirstHit_future_test (n : ℕ) (ds : Fin n → ℝ≥0) (a : ℝ) (s : ℝ≥0)
    (H : ((Fin (n+1) → ℝ) × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    Measurable (fun z : ℝ × BrownianPath =>
      if brownianFirstHitHorizon n ds < firstPassageTime (driftedBrownianPath a z.2) z.1 then
        H (Fin.cons z.1 (brownianFirstHitSamples n ds a z.1 z.2),
          (s : ℝ)+(firstPassageTime (driftedBrownianPath a z.2) z.1 : ℝ)) else 0) := by
  classical
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_firstPassageTime_drift_joint a))
  · exact (hH.comp (measurable_brownianFirstHit_prepend n s)).comp
      (measurable_fst.prodMk (measurable_brownianFirstHitObservation n ds a))
  · exact measurable_const

/-- Every actual finite pre-hit sample tuple together with the absolute first-hit lifetime has the full iterated killed/hitting density law. -/
theorem brownianPath_firstHit_finite_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i)
    (H : ((Fin n → ℝ) × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ p in {p : BrownianPath | brownianFirstHitHorizon n ds < firstPassageTime (driftedBrownianPath a p) c},
      H (brownianFirstHitSamples n ds a c p,(firstPassageTime (driftedBrownianPath a p) c)) ∂P) =
      brownianFirstHitFiniteIntegral a n ds c H := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  induction n generalizing c with
  | zero =>
      /- Every nonnegative positive-drift first-hit lifetime test integrates against the literal hitting density. -/
      have brownianPath_positiveDrift_firstHit_density_lintegral (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
          (∫⁻ p, F (firstPassageTime (driftedBrownianPath a p) c) ∂P) =
            ∫⁻ t, ENNReal.ofReal (brownianFirstHitDensity a c t)*F t := by
        calc
          _ = ∫⁻ t, F t ∂P.map (fun p => (firstPassageTime (driftedBrownianPath a p) c : ℝ)) :=
            (lintegral_map hF (NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime c).comp
              (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))))).symm
          _ = ∫⁻ t, F t ∂volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity a c t)) := by
            rw [brownianPath_positiveDrift_firstHit_density_map P hB a c ha hc]
        exact lintegral_withDensity_eq_lintegral_mul volume (measurable_brownianFirstHitDensity a c).ennreal_ofReal hF
      have he : {p : BrownianPath | brownianFirstHitHorizon 0 ds < firstPassageTime (driftedBrownianPath a p) c} =ᵐ[P] univ := by
        filter_upwards [brownianPath_positiveDrift_firstHit_ae P hB a c ha hc] with p hp
        exact propext ⟨fun _ => mem_univ p,fun _ => hp.1⟩
      rw [Measure.restrict_congr_set he,Measure.restrict_univ]
      have hempty (p : BrownianPath) : brownianFirstHitSamples 0 ds a c p = (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      simp only [hempty,brownianFirstHitFiniteIntegral]
      exact brownianPath_positiveDrift_firstHit_density_lintegral
        _
        (hH.comp (show Measurable (fun t => ((fun i => Fin.elim0 i),t)) from
          measurable_const.prodMk measurable_id))
  | succ n ih =>
      /- The actual pre-hit remaining state and full Brownian future have the killed-state density times the original future path law. -/
      have brownianPath_firstHit_state_future_lintegral (s : ℝ≥0) (hs : s ≠ 0)
          (J : ℝ × BrownianPath → ℝ≥0∞) (hJ : Measurable J) :
          (∫⁻ p in {p : BrownianPath | s < firstPassageTime (driftedBrownianPath a p) c},
            J (c-(p s+a*s),brownianShiftPath s p) ∂P) =
            ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)*∫⁻ q, J (y,q) ∂P := by
        let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
        rw [Measure.restrict_congr_set (brownianPath_positiveDrift_firstHit_event_ae P hB a c ha hc s hs)]
        exact Eq.trans (brownianPath_past_event_restart_lintegral P hB s _
          (measurableSet_brownianPath_drift_barrier_raw a c s) _ (measurable_const.sub ((measurable_brownianPath_eval_raw s s le_rfl).add measurable_const)) J hJ) (brownianPath_upperKilled_remaining_lintegral P hB a c hc s hs
          (fun y => ∫⁻ q, J (y,q) ∂P) (Measurable.lintegral_prod_right (f := fun y q => J (y,q)) hJ))
      let J : ℝ × BrownianPath → ℝ≥0∞ := fun z =>
        if brownianFirstHitHorizon n (Fin.tail ds) < firstPassageTime (driftedBrownianPath a z.2) z.1 then
          H (Fin.cons z.1 (brownianFirstHitSamples n (Fin.tail ds) a z.1 z.2),
            ds 0+firstPassageTime (driftedBrownianPath a z.2) z.1) else 0
      have hJ : Measurable J := measurable_brownianFirstHit_future_test n _ a _ H hH
      have hmτ : Measurable (fun p => firstPassageTime (driftedBrownianPath a p) c) :=
        (measurable_firstPassageTime c).comp
          (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
      have hA : MeasurableSet {p : BrownianPath | brownianFirstHitHorizon _ ds < firstPassageTime (driftedBrownianPath a p) c} :=
        measurableSet_lt measurable_const hmτ
      have hS : MeasurableSet {p : BrownianPath | ds 0 < firstPassageTime (driftedBrownianPath a p) c} :=
        measurableSet_lt measurable_const hmτ
      have hsplit : (∫⁻ p in {p : BrownianPath | brownianFirstHitHorizon _ ds < firstPassageTime (driftedBrownianPath a p) c},
          H (brownianFirstHitSamples _ ds a c p,(firstPassageTime (driftedBrownianPath a p) c)) ∂P) =
          ∫⁻ p in {p : BrownianPath | ds 0 < firstPassageTime (driftedBrownianPath a p) c},
            J (c-(p (ds 0)+a*ds 0),brownianShiftPath (ds 0) p) ∂P := by
        /- The finite marked observation test at the whole horizon splits almost surely into the pre-hit first-step event and the actual future marked test. -/
        have brownianFirstHit_observation_split_ae :
            (fun p => if brownianFirstHitHorizon (n+1) ds < firstPassageTime (driftedBrownianPath a p) c then
                H (brownianFirstHitSamples (n+1) ds a c p,(firstPassageTime (driftedBrownianPath a p) c)) else 0) =ᵐ[P]
              (fun p => if ds 0 < firstPassageTime (driftedBrownianPath a p) c then
                if brownianFirstHitHorizon n (Fin.tail ds) <
                    firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*ds 0)) then
                  H (Fin.cons (c-(p (ds 0)+a*ds 0))
                    (brownianFirstHitSamples n (Fin.tail ds) a (c-(p (ds 0)+a*ds 0)) (brownianShiftPath (ds 0) p)),
                    ds 0+firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*ds 0)))
                else 0 else 0) := by
          classical
          /- The actual first-hit clock has the deterministic shift identity on its pre-hit event. -/
          have brownianPath_positiveDrift_firstHit_shift_ae (s : ℝ≥0) :
              ∀ᵐ p ∂P, s < firstPassageTime (driftedBrownianPath a p) c →
                firstPassageTime (driftedBrownianPath a p) c =
                  s+firstPassageTime (driftedBrownianPath a (brownianShiftPath s p)) (c-(p s+a*s)) := by
            filter_upwards [brownianPath_positiveDrift_hits_ae P hB a c ha] with p hp hs
            have he := firstPassageTime_eq_add_shift _ c s hp hs
            rw [brownianShiftPath_drift] at he
            assumption
          filter_upwards [brownianPath_positiveDrift_firstHit_shift_ae _] with p hp
          by_cases hpre : ds 0 < firstPassageTime (driftedBrownianPath a p) c
          · have hc := hp hpre
            have hg : brownianFirstHitHorizon _ ds < firstPassageTime (driftedBrownianPath a p) c ↔
                brownianFirstHitHorizon n (Fin.tail ds) <
                  firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*ds 0)) := by
              rw [brownianFirstHitHorizon,hc]
              exact add_lt_add_iff_left _
            simp [ite_eq_left hpre, hg, brownianFirstHitSamples_cons]
            simp [hc,NNReal.coe_add]
          · have hg : ¬ brownianFirstHitHorizon _ ds < firstPassageTime (driftedBrownianPath a p) c := by
              intro hg
              exact hpre ((le_add_of_nonneg_right (show 0 ≤ brownianFirstHitHorizon n (Fin.tail ds) from zero_le)).trans_lt hg)
            grind
        rw [← lintegral_indicator hA,← lintegral_indicator hS]
        exact lintegral_congr_ae (brownianFirstHit_observation_split_ae)
      rw [hsplit,brownianPath_firstHit_state_future_lintegral (ds 0) (ne_of_gt (hds 0)) J hJ]
      apply lintegral_congr
      intro y
      by_cases hy : 0 < y
      · congr 1
        have hqt : Measurable (fun q => firstPassageTime (driftedBrownianPath a q) y) :=
          (measurable_firstPassageTime y).comp
            (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
        rw [show (fun q => J (y,q)) =
            {q : BrownianPath | brownianFirstHitHorizon n (Fin.tail ds) < firstPassageTime (driftedBrownianPath a q) y}.indicator
              (fun q => H (Fin.cons y (brownianFirstHitSamples n (Fin.tail ds) a y q),
                ds 0+firstPassageTime (driftedBrownianPath a q) y)) by
          funext q
          simp only [J,Set.indicator_apply,mem_ofPred_eq],
          lintegral_indicator (measurableSet_lt measurable_const hqt)]
        exact ih y hy (Fin.tail ds) (hds ·.succ)
          (fun z => H (Fin.cons y z.1,ds 0+z.2))
          ((hH.comp (measurable_brownianFirstHit_prepend n _)).comp
            (measurable_const.prodMk measurable_id))
      · simp [brownianKilledTransitionPDF, hy, and_false, ENNReal.ofReal_zero, zero_mul]

/-- Positive elapsed times give positive deterministic observation times. -/
theorem brownianFirstHitTimes_pos (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (i : Fin n) :
    0 < brownianFirstHitTimes n ds i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.cases (hds 0) (fun j => ?_) i
      exact (hds 0).trans_le (le_add_of_nonneg_right (show 0 ≤ brownianFirstHitTimes n (Fin.tail ds) j from zero_le))

/-- The last observation time is exactly the complete elapsed-time horizon. -/
theorem brownianFirstHitTimes_last (n : ℕ) (ds : Fin (n+1) → ℝ≥0) :
    brownianFirstHitTimes (n+1) ds (Fin.last n) = brownianFirstHitHorizon (n+1) ds := by
  induction n with
  | zero => simp [brownianFirstHitTimes,brownianFirstHitHorizon,Fin.last_zero,Fin.cons_zero,add_zero]
  | succ n ih =>
      change ds 0+brownianFirstHitTimes _ (Fin.tail ds) (Fin.last n) = ds 0+brownianFirstHitHorizon _ (Fin.tail ds)
      rw [ih]

/-- The finite absolute observation times are strictly ordered when all elapsed times are positive. -/
theorem strictMono_brownianFirstHitTimes (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) :
    StrictMono (brownianFirstHitTimes n ds) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      change StrictMono (Fin.cons (ds 0) (ds 0+brownianFirstHitTimes n (Fin.tail ds) ·))
      rw [Fin.strictMono_cons]
      constructor
      · intro i
        exact lt_add_of_pos_right _ (brownianFirstHitTimes_pos n _ (hds ·.succ) i)
      · intro i j hij
        exact add_lt_add_right (ih (Fin.tail ds) (hds ·.succ) hij) _

/-!
# Explicit finite first-hit density measures

The iterated killed/hitting integrals are converted into product-density
measures with the absolute lifetime as a real coordinate. Separating the
first coordinate of a finite real tuple preserves Lebesgue volume. Translating
remaining lifetime to absolute lifetime also preserves volume. Tonelli and
these two transformations identify the entire finite density, with every
killed transition factor and the final hitting factor retained.

Joint measurability is proved in the starting level, sampled states and
absolute lifetime. The density vanishes if any observed state is nonpositive
or the lifetime is no later than the complete observation horizon. Every
pointwise density value is finite directly from its scalar formula.

The resulting actual finite marked pushforward equals Lebesgue product
volume with this explicit density. Positive strictly ordered absolute times
are converted to their positive elapsed times; the cumulative reconstruction
recovers every original observation time and its exact last-time horizon.
Thus the density law applies at the exact absolute times in the source.

The finite density has exactly the actual pre-hit probability as its mass
and defines a finite subprobability measure. Its lifetime marginal is the
proved full first-hit density restricted beyond the last observation horizon.
Every measurable lifetime cell consequently has its exact restricted hitting
density mass. No independent normalization premise is introduced.

The killed kernel is jointly measurable in elapsed time and both states.
The heat density is jointly continuous at positive times, and the first-hit
density is jointly continuous in level and positive remaining time. These
are analytic inputs for the later localized ceiling-cell limit.

The lifetime-indexed reversed samples and the conditioned last-exit marked
law still require that limit and their separate identification. This module
asserts only the actual deterministic finite density laws proved here.
-/

/-- Tail projection of a finite real tuple is measurable. -/
theorem measurable_fin_tail_real (n : ℕ) : Measurable (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ) := by
  fun_prop

/-- The explicit finite killed/hitting density in absolute lifetime coordinates. -/
def brownianFirstHitFinitePDF (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (Fin n → ℝ) → ℝ → ℝ≥0∞
  | 0, _, c, _, t => ENNReal.ofReal (brownianFirstHitDensity a c t)
  | n+1, ds, c, xs, t => ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c (xs 0))*
      brownianFirstHitFinitePDF a n (Fin.tail ds) (xs 0) (Fin.tail xs) (t-(ds 0 : ℝ))

/-- Joint measurability of the finite killed/hitting density in the starting level, finite states and absolute lifetime. -/
theorem measurable_brownianFirstHitFinitePDF (a : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0) :
    Measurable (fun z : ℝ × ((Fin n → ℝ) × ℝ) => brownianFirstHitFinitePDF a n ds z.1 z.2.1 z.2.2) := by
  induction n with
  | zero =>
      exact (measurable_brownianFirstHitDensity_joint.comp
        (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).ennreal_ofReal
  | succ n ih =>
      have hmX : Measurable (fun z : ℝ × ((Fin (n+1) → ℝ) × ℝ) => z.2.1 0) :=
        (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
      exact (((measurable_brownianKilledTransitionPDF _ _).comp (measurable_fst.prodMk hmX)).ennreal_ofReal).mul
        ((ih (Fin.tail ds)).comp (hmX.prodMk (((measurable_fin_tail_real n).comp (measurable_fst.comp measurable_snd)).prodMk ((measurable_snd.comp measurable_snd).sub measurable_const))))

/-- Nonnegative integration over a finite real tuple separates its first coordinate and tail. -/
theorem brownian_lintegral_fin_cons (n : ℕ) (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ xs, F xs) = ∫⁻ y, ∫⁻ ys : Fin n → ℝ, F (Fin.cons y ys) := by
  have he := (volume_preserving_piFinSuccAbove _ 0).symm.lintegral_comp hF
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Fin.zero_succAbove,
    cast_eq] at he
  exact he.symm ▸ lintegral_prod _ (hF.comp (measurable_fin_cons_real n)).aemeasurable

/-- Real Lebesgue translation changes a remaining lifetime into its absolute clock without a Jacobian factor. -/
theorem brownian_lintegral_lifetime_translate (s : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u, F (s+u)) = ∫⁻ t, F t :=
  (measurePreserving_add_left volume s).lintegral_comp hF

/-- With a fixed starting level, the explicit finite density remains jointly measurable in all states and the absolute lifetime. -/
theorem measurable_brownianFirstHitFinitePDF_fixed (a c : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => brownianFirstHitFinitePDF a n ds c z.1 z.2) :=
  (measurable_brownianFirstHitFinitePDF a n ds).comp (measurable_const.prodMk measurable_id)

/-- The complete iterated killed/hitting integral equals integration against its explicit finite product density in absolute lifetime coordinates. -/
theorem brownianFirstHitFiniteIntegral_eq_density (a c : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (H : ((Fin n → ℝ) × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    brownianFirstHitFiniteIntegral a n ds c H =
      ∫⁻ z : (Fin n → ℝ) × ℝ, brownianFirstHitFinitePDF a n ds c z.1 z.2*H z ∂volume.prod volume := by
  induction n generalizing c with
  | zero =>
      have hm : Measurable (fun z => brownianFirstHitFinitePDF a 0 ds c z.1 z.2*H z) :=
        (measurable_brownianFirstHitFinitePDF_fixed a c 0 ds).mul hH
      rw [lintegral_prod_symm _ hm.aemeasurable]
      apply lintegral_congr
      intro t
      rw [lintegral_unique]
      have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := Measure.pi_empty_univ _
      rw [hv,mul_one]
      rfl
  | succ n ih =>
      let W : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c y)
      let K : ℝ → ((Fin n → ℝ) × ℝ) → ℝ≥0∞ := fun y z =>
        brownianFirstHitFinitePDF a n (Fin.tail ds) y z.1 z.2
      let J : ℝ → ((Fin n → ℝ) × ℝ) → ℝ≥0∞ := fun y z =>
        H (Fin.cons y z.1,(ds 0 : ℝ)+z.2)
      have hK (y : ℝ) := measurable_brownianFirstHitFinitePDF_fixed a y n (Fin.tail ds)
      have hJ (y : ℝ) : Measurable (J y) :=
        (hH.comp (measurable_brownianFirstHit_prepend n _)).comp (measurable_const.prodMk measurable_id)
      have hD : Measurable (fun z => brownianFirstHitFinitePDF a _ ds c z.1 z.2*H z) :=
        (measurable_brownianFirstHitFinitePDF_fixed a c _ ds).mul hH
      calc
        _ = ∫⁻ y, W y*∫⁻ z : (Fin n → ℝ) × ℝ, K y z*J y z ∂volume.prod volume := by
          apply lintegral_congr
          intro y
          rw [ih y (Fin.tail ds) (J y) (hJ y)]
        _ = ∫⁻ y, ∫⁻ ys : Fin n → ℝ, ∫⁻ u, W y*K y (ys,u)*J y (ys,u) := by
          apply lintegral_congr
          intro y
          rw [← lintegral_const_mul (W y) (show Measurable (fun z => K y z*J y z) from (hK y).mul (hJ y))]
          have hm : Measurable (fun z => W y*(K y z*J y z)) :=
            measurable_const.mul ((hK y).mul (hJ y))
          rw [lintegral_prod _ hm.aemeasurable]
          ac_rfl
        _ = ∫⁻ y, ∫⁻ ys : Fin n → ℝ, ∫⁻ t,
            W y*K y (ys,t-(ds 0 : ℝ))*H (Fin.cons y ys,t) := by
          apply lintegral_congr
          intro y
          apply lintegral_congr
          intro ys
          have he := brownian_lintegral_lifetime_translate (ds 0 : ℝ)
            (fun t => W y*K y (ys,t-(ds 0 : ℝ))*H (Fin.cons y ys,t)) ((measurable_const.mul ((hK y).comp (measurable_const.prodMk (measurable_id.sub measurable_const)))).mul
              (hH.comp (measurable_const.prodMk measurable_id)))
          grind
        _ = ∫⁻ xs : Fin (n+1) → ℝ, ∫⁻ t, brownianFirstHitFinitePDF a _ ds c xs t*H (xs,t) := by
          rw [brownian_lintegral_fin_cons n _ (Measurable.lintegral_prod_right (f := fun xs t => brownianFirstHitFinitePDF a (n+1) ds c xs t*H (xs,t)) hD)]
          rfl
      exact (lintegral_prod _ hD.aemeasurable).symm

/-- The actual complete finite observation/lifetime measure has the explicit killed/hitting product density. -/
theorem brownianPath_firstHit_finite_density_map (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) :
    (P.restrict {p : BrownianPath | brownianFirstHitHorizon n ds < firstPassageTime (driftedBrownianPath a p) c}).map
      (fun p => (brownianFirstHitSamples n ds a c p,(firstPassageTime (driftedBrownianPath a p) c : ℝ))) =
      (volume.prod volume).withDensity (fun z => brownianFirstHitFinitePDF a n ds c z.1 z.2) := by
  /- The literal finite sample/lifetime map is measurable on the original continuous-path carrier. -/
  have measurable_brownianFirstHitObservation_fixed :
      Measurable (fun p =>
        (brownianFirstHitSamples n ds a c p,(firstPassageTime (driftedBrownianPath a p) c : ℝ))) := (measurable_brownianFirstHitObservation n ds a).comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH (measurable_brownianFirstHitObservation_fixed),
    brownianPath_firstHit_finite_lintegral P hB a c ha hc n ds hds H hH,
    brownianFirstHitFiniteIntegral_eq_density a c n ds H hH,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_brownianFirstHitFinitePDF_fixed a c n ds) hH]
  rfl

/-- Absolute ordered observation times are converted to their elapsed times. -/
def brownianFirstHitElapsed : (n : ℕ) → (Fin n → ℝ≥0) → Fin n → ℝ≥0
  | 0, _ => fun i => Fin.elim0 i
  | _n+1, ts => Fin.cons (ts 0) (fun i => ts i.succ-ts i.castSucc)

/-- Successive cumulative observation times differ by their elapsed time. -/
theorem brownianFirstHitTimes_step (n : ℕ) (ds : Fin (n+1) → ℝ≥0) (i : Fin n) :
    brownianFirstHitTimes (n+1) ds i.succ = brownianFirstHitTimes (n+1) ds i.castSucc+ds i.succ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change ds 0+brownianFirstHitTimes _ (Fin.tail ds) j.succ =
          (ds 0+brownianFirstHitTimes _ (Fin.tail ds) j.castSucc)+ds j.succ.succ
        rw [ih]
        unfold Fin.tail
        ac_rfl

/-- Reconstructing cumulative times from the elapsed times recovers every monotone absolute time tuple. -/
theorem brownianFirstHitTimes_elapsed (n : ℕ) (ts : Fin (n+1) → ℝ≥0) (hts : Monotone ts) :
    brownianFirstHitTimes (n+1) (brownianFirstHitElapsed (n+1) ts) = ts := by
  funext i
  refine Fin.induction ?_ (fun j hj => ?_) i
  · rfl
  · rw [brownianFirstHitTimes_step,hj]
    exact add_tsub_cancel_of_le (hts (Fin.castSucc_le_succ j))

/-- Strictly ordered positive absolute times have strictly positive elapsed times. -/
theorem brownianFirstHitElapsed_pos (n : ℕ) (ts : Fin n → ℝ≥0)
    (ht0 : ∀ i, 0 < ts i) (hts : StrictMono ts) (i : Fin n) :
    0 < brownianFirstHitElapsed n ts i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.cases (ht0 0) (fun j => ?_) i
      change 0 < ts j.succ-ts j.castSucc
      bound

/-- The final horizon reconstructed from ordered absolute times is their last observation time. -/
theorem brownianFirstHitHorizon_elapsed (n : ℕ) (ts : Fin (n+1) → ℝ≥0) (hts : Monotone ts) :
    brownianFirstHitHorizon (n+1) (brownianFirstHitElapsed (n+1) ts) = ts (Fin.last n) := by
  rw [← brownianFirstHitTimes_last,brownianFirstHitTimes_elapsed n ts hts]

/-- The explicit finite marked density vanishes when any observed remaining level is nonpositive. -/
theorem brownianFirstHitFinitePDF_of_state_le_zero (a c : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (xs : Fin n → ℝ) (t : ℝ) (i : Fin n) (hi : xs i ≤ 0) :
    brownianFirstHitFinitePDF a n ds c xs t = 0 := by
  classical
  induction n generalizing c t with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h0
        simp only [brownianFirstHitFinitePDF,brownianKilledTransitionPDF,not_lt.mpr h0,and_false,ite_false,
          ENNReal.ofReal_zero,zero_mul]
      · intro hj
        rw [brownianFirstHitFinitePDF,ih (xs 0) (Fin.tail ds) (Fin.tail xs) _ j hj,mul_zero]

/-- All finite density values are finite ENNReal values, directly from their scalar formulas. -/
theorem brownianFirstHitFinitePDF_ne_top (a c : ℝ) (n : ℕ) (ds : Fin n → ℝ≥0)
    (xs : Fin n → ℝ) (t : ℝ) : brownianFirstHitFinitePDF a n ds c xs t ≠ ⊤ := by
  induction n generalizing c t with
  | zero => exact ENNReal.ofReal_ne_top
  | succ n ih =>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih (xs 0) (Fin.tail ds) (Fin.tail xs) _)

/-- The exact scalar killed kernel is jointly measurable in elapsed time and both states. -/
theorem measurable_brownianKilledTransitionPDF_time (a : ℝ) :
    Measurable (fun z : ℝ≥0 × (ℝ × ℝ) => brownianKilledTransitionPDF a z.1 z.2.1 z.2.2) := by
  classical
  have hx : Measurable (fun z : ℝ≥0 × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun z : ℝ≥0 × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
  refine Measurable.ite ((measurableSet_lt measurable_const hx).inter (measurableSet_lt measurable_const hy))
    (Measurable.mul ?_ ((measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk (measurable_fst.prodMk (hy.sub hx)))).sub (measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk (measurable_fst.prodMk (hy.add hx)))))) measurable_const
  fun_prop

/-- The Gaussian heat density is jointly continuous in positive elapsed time and state. -/
theorem continuousAt_brownian_heatPDF (T : ℝ≥0) (x : ℝ) (hT : T ≠ 0) :
    ContinuousAt (fun z => gaussianPDFReal 0 z.1 z.2) (T,x) := by
  unfold gaussianPDFReal
  fun_prop (disch := positivity)

/-- The first-hit density is jointly continuous in remaining level and positive remaining time. -/
theorem continuousAt_brownianFirstHitDensity_joint (a c t : ℝ) (ht : 0 < t) :
    ContinuousAt (fun z => brownianFirstHitDensity a z.1 z.2) (c,t) := by
  have hc : ContinuousAt (fun z => z.1/z.2*(Real.sqrt (2*Real.pi*z.2))⁻¹*
      Real.exp (-z.1^2/(2*z.2)+a*z.1-a^2*z.2/2)) (c,t) := by
    fun_prop (disch := positivity)
  exact hc.congr_of_eventuallyEq (by
    filter_upwards [(continuous_snd.tendsto (c,t)).eventually (Ioi_mem_nhds ht)] with z hz
    change 0 < z.2 at hz
    simp only [brownianFirstHitDensity,ite_eq_left hz])

end DOZZ.Proofs
