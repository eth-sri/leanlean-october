/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.CountableLimit
public import DOZZ.Brownian.WienerExists
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Extension of an ordered rational-drift family -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Topology Uniformity Classical

namespace DOZZ.Proofs

private noncomputable def couplingRationalApprox (n : ℕ) (a : ℝ) : ℚ :=
  (⌊((n : ℝ) + 1) * a⌋ : ℚ) / ((n : ℚ) + 1)

private theorem couplingRationalApprox_tendsto (a : ℝ) :
    Tendsto (fun n => (couplingRationalApprox n a : ℝ)) atTop (𝓝 a) := by
  have herr (n : ℕ) : 0 ≤ a - (couplingRationalApprox n a : ℝ) ∧ a - (couplingRationalApprox n a : ℝ) < 1 / ((n : ℝ) + 1) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    simp only [couplingRationalApprox, Rat.cast_div, Rat.cast_intCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa only [mul_comm] using Int.floor_le (((n : ℝ) + 1) * a))),
      (lt_div_iff₀ hn).mpr ?_⟩
    rw [show (a - (⌊((n : ℝ) + 1) * a⌋ : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
      ((n : ℝ) + 1) * a - (⌊((n : ℝ) + 1) * a⌋ : ℝ) by field_simp]
    linarith [Int.lt_floor_add_one (((n : ℝ) + 1) * a)]
  simpa using (tendsto_const_nhds (x := a)).sub
    (squeeze_zero (fun n => (herr n).1) (fun n => (herr n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem clipped_order {F : ℚ → BrownianPath} (hF : F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ)) :
    ∀ q r : ℚ, q ≤ r → ∀ t : ℝ≥0,
      F (max r 0) t ≤ F (max q 0) t ∧ F (max q 0) t ≤ F (max r 0) t + ((r : ℝ) - (q : ℝ)) * (t : ℝ) := by
  intro q r hqr t
  have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  by_cases hr : r ≤ 0
  · simp only [max_eq_right hr, max_eq_right (hqr.trans hr)]
    exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hqrR) t.2)⟩
  · have hr0 : 0 ≤ r := (lt_of_not_ge hr).le
    by_cases hq : q ≤ 0
    · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
      have hrR : 0 ≤ (r : ℝ) := by exact_mod_cast hr0
      have h := hF 0 r (by norm_num) (by simpa only [Rat.cast_zero] using hrR) t
      simp only [max_eq_left hr0, max_eq_right hq]
      simp only [Rat.cast_zero, sub_zero] at h
      exact ⟨h.1, by nlinarith [h.2, t.2]⟩
    · have hq0 : 0 ≤ q := (lt_of_not_ge hq).le
      simpa only [max_eq_left hr0, max_eq_left hq0] using hF q r (by exact_mod_cast hq0) hqrR t

private theorem uniformContinuous_clipped {F : ℚ → BrownianPath}
    (hF : F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ)) :
    UniformContinuous (fun q : ℚ => F (max q 0)) := by
  have habs (q r : ℚ) (t : ℝ≥0) : |F (max q 0) t - F (max r 0) t| ≤ |(q : ℝ) - (r : ℝ)| * (t : ℝ) := by
    rcases le_total q r with hqr | hrq
    · have h := clipped_order hF q r hqr t; have hR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
      rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonpos (sub_nonpos.mpr hR)]; linarith [h.2]
    · have h := clipped_order hF r q hrq t; have hR : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
      rw [abs_of_nonpos (sub_nonpos.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hR)]; linarith [h.2]
  intro U hU
  obtain ⟨K, V, hK, hV, hVU⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff U).mp hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded K hK
  change {p : ℚ × ℚ | (F (max p.1 0), F (max p.2 0)) ∈ U} ∈ 𝓤 ℚ
  filter_upwards [Metric.dist_mem_uniformity (div_pos hε hTpos)] with p hp
  refine hVU fun t ht => hεV ?_
  rw [Real.dist_eq]
  have hsrc : |(p.1 : ℝ) - (p.2 : ℝ)| < ε / T := by simpa only [Rat.dist_eq] using hp
  exact ((habs p.1 p.2 t).trans (mul_le_mul_of_nonneg_left (hT t ht) (abs_nonneg _))).trans_lt ((lt_div_iff₀ hTpos).mp hsrc)

/-- A real-parameter family defined on every sample. Off the closed order set use the zero path;
this choice permits a measurable extension without assuming order on exceptional samples. -/
noncomputable def orderedRationalPathExtension (F : ℚ → BrownianPath) (a : ℝ) : BrownianPath :=
  if F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
    Rat.isDenseEmbedding_coe_real.isDenseInducing.extend (fun q => F (max q 0)) a else 0

private theorem orderedRationalPathExtension_approx_tendsto (F : ℚ → BrownianPath) (a : ℝ) :
    Tendsto (fun n => if F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
      F (max (couplingRationalApprox n a) 0) else 0) atTop (𝓝 (orderedRationalPathExtension F a)) := by
  by_cases hF : F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ)
  · have huc := uniformContinuous_clipped hF
    have h := (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
      Rat.denseRange_cast huc).continuous.continuousAt.tendsto.comp (couplingRationalApprox_tendsto a)
    have hrat (q : ℚ) : Rat.isDenseEmbedding_coe_real.isDenseInducing.extend (fun q => F (max q 0)) q = F (max q 0) :=
      uniformly_extend_of_ind Rat.isUniformEmbedding_coe_real.isUniformInducing Rat.denseRange_cast huc q
    simpa only [orderedRationalPathExtension, ite_eq_left hF, Function.comp_def, hrat] using h
  · simpa only [orderedRationalPathExtension, ite_eq_right hF] using tendsto_const_nhds

private theorem measurable_clipped_selector (n : ℕ) :
    Measurable (fun p : ℝ × (ℚ → BrownianPath) => p.2 (max (couplingRationalApprox n p.1) 0)) :=
  (measurable_from_prod_countable_right fun q : ℚ => measurable_pi_apply (max q 0)).comp
    ((((measurable_of_countable (fun k : ℤ => (k : ℚ) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))).comp measurable_fst).prodMk measurable_snd)

private theorem measurable_orderedRationalPathExtension_at (a : ℝ) :
    Measurable (fun F : ℚ → BrownianPath => orderedRationalPathExtension F a) :=
  (measurable_of_tendsto_metrizable
    (f := fun n (p : ℝ × (ℚ → BrownianPath)) => if p.2 ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
      p.2 (max (couplingRationalApprox n p.1) 0) else 0)
    (fun n => (measurable_clipped_selector n).ite
      ((isClosed_negativeEntranceOrderSet ((↑) : ℚ → ℝ)).measurableSet.preimage measurable_snd) measurable_const)
    (tendsto_pi_nhds.mpr fun p => orderedRationalPathExtension_approx_tendsto p.2 p.1)).comp
    (measurable_const.prodMk measurable_id)

/-- The real-drift family on two independent copies of the rational-path carrier. -/
noncomputable def realDriftCouplingOfRationalPaths
    (a : ℝ) (F : (ℚ → BrownianPath) × (ℚ → BrownianPath)) :
    BrownianPath × BrownianPath :=
  (orderedRationalPathExtension F.1 a, orderedRationalPathExtension F.2 a)

/-- Only real-drift marginal identification remains in the final conditional assembly. The
simultaneous order event, path continuity, measurability and two-half independence are proved. -/
theorem realDriftCouplingOfRationalPaths_isOrdered_of_marginals
    (Q : Measure (ℚ → BrownianPath)) [IsProbabilityMeasure Q]
    (hlaw : ∀ a : ℝ, 0 ≤ a → IsNegativeConditionedBrownianLaw a
      (Q.map (fun F => orderedRationalPathExtension F a))) :
    IsOrderedTwoSidedConditionedCoupling (Q.prod Q) realDriftCouplingOfRationalPaths := by
  have hord (F : ℚ → BrownianPath) : NegativeEntranceFamilyOrder (orderedRationalPathExtension F) := by
    by_cases hF : F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ)
    · intro a b _ hab t
      have ha := (continuous_eval_const t).continuousAt.tendsto.comp (orderedRationalPathExtension_approx_tendsto F a)
      have hb := (continuous_eval_const t).continuousAt.tendsto.comp (orderedRationalPathExtension_approx_tendsto F b)
      simp only [ite_eq_left hF] at ha hb
      have hmono (n : ℕ) : couplingRationalApprox n a ≤ couplingRationalApprox n b :=
        div_le_div_of_nonneg_right (by exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left hab (by positivity))) (by positivity)
      exact ⟨le_of_tendsto_of_tendsto hb ha (Eventually.of_forall fun n => (clipped_order hF _ _ (hmono n) t).1),
        le_of_tendsto_of_tendsto ha (hb.add (((couplingRationalApprox_tendsto b).sub (couplingRationalApprox_tendsto a)).mul_const (t : ℝ)))
          (Eventually.of_forall fun n => (clipped_order hF _ _ (hmono n) t).2)⟩
    · intro a b _ hab t
      simp only [orderedRationalPathExtension, ite_eq_right hF, ContinuousMap.zero_apply, zero_add]
      exact ⟨le_rfl, mul_nonneg (sub_nonneg.mpr hab) t.2⟩
  refine ⟨fun a ha => independentEntranceCopies_twoSided (F := fun a F => orderedRationalPathExtension F a)
      ⟨(measurable_orderedRationalPathExtension_at a).aemeasurable, hlaw a ha⟩,
    ae_of_all _ fun F => ⟨fun a b ha hab t =>
      ⟨(hord F.1 a b ha hab t).1, (hord F.1 a b ha hab t).2, (hord F.2 a b ha hab t).1, (hord F.2 a b ha hab t).2⟩,
      (negativeEntranceFamilyOrder_tendsto_zero (hord F.1)).prodMk_nhds
        (negativeEntranceFamilyOrder_tendsto_zero (hord F.2))⟩⟩

/-- Fix an enumeration of all rational drifts for the countable-product compactness argument. -/
noncomputable def couplingRationalEnumeration : ℚ ≃ ℕ := Denumerable.eqv ℚ

/-- Reindex the extracted countable path family by actual rational drifts. -/
noncomputable def couplingRationalReindex (x : ℕ → BrownianPath) : ℚ → BrownianPath :=
  fun q => x (couplingRationalEnumeration q)

theorem measurable_couplingRationalReindex : Measurable couplingRationalReindex :=
  measurable_pi_iff.mpr fun q => measurable_pi_apply (couplingRationalEnumeration q)

/-- Clipping negative drifts before enumeration provides nonnegative entrance marginals. -/
noncomputable def couplingEnumeratedDrift (n : ℕ) : ℝ :=
  max (couplingRationalEnumeration.symm n : ℝ) 0

/-- The reindexed limit retains the simultaneous rational order event. -/
theorem couplingRationalReindex_mem_orderSet (x : ℕ → BrownianPath)
    (hx : x ∈ negativeEntranceOrderSet couplingEnumeratedDrift) :
    couplingRationalReindex x ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) := by
  intro q r hq hqr t
  have hq' : couplingEnumeratedDrift (couplingRationalEnumeration q) = (q : ℝ) := by
    simp [couplingEnumeratedDrift, max_eq_left hq]
  have hr' : couplingEnumeratedDrift (couplingRationalEnumeration r) = (r : ℝ) := by
    simp [couplingEnumeratedDrift, max_eq_left (hq.trans hqr)]
  simpa only [couplingRationalReindex, hq', hr'] using
    hx (couplingRationalEnumeration q) (couplingRationalEnumeration r) (hq'.symm ▸ hq) (by rw [hq', hr']; exact hqr) t

/-- Almost-sure convergence of measurable random paths gives convergence of their full path laws. -/
theorem coupling_probabilityMap_tendsto_of_ae
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (Q : ProbabilityMeasure Ω) (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hlim : ∀ᵐ ω ∂(Q : Measure Ω), Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => Q.map (f n)) atTop (𝓝 (Q.map g)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun test => ?_
  simp_rw [show ∀ n, (∫ x, test x ∂(Q.map (f n) : Measure E)) = ∫ ω, test (f n ω) ∂(Q : Measure Ω) from
      fun n => integral_map (hf n).aemeasurable test.continuous.measurable.aestronglyMeasurable,
    show (∫ x, test x ∂(Q.map g : Measure E)) = ∫ ω, test (g ω) ∂(Q : Measure Ω) from
      integral_map hg.aemeasurable test.continuous.measurable.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖test‖)
    (fun n => (test.continuous.measurable.comp (hf n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => test.norm_coe_le_norm (f n ω))
    (hlim.mono fun ω hω => test.continuous.continuousAt.tendsto.comp hω)

/-- A probability-measure version of the unconditional negative radial path candidate. -/
noncomputable def negativeRogersPitmanWienerProbability (a : ℝ) : ProbabilityMeasure BrownianPath :=
  ProbabilityMeasure.map (⟨wienerTripleMeasure, inferInstance⟩ : ProbabilityMeasure BrownianTriple)
    (negativeRogersPitmanPath a)

/-- Once the actual radial candidate is characterized, every real marginal of the completed
family has the literal conditioned law. -/
theorem orderedRationalPathExtension_real_law_of_radial
    (Q : ProbabilityMeasure (ℚ → BrownianPath))
    (hgood : ∀ᵐ F ∂(Q : Measure (ℚ → BrownianPath)),
      F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ))
    (hrational : ∀ q : ℚ, 0 ≤ q →
      Q.map (fun F => F q) = negativeRogersPitmanWienerProbability q)
    (hradial : ∀ a : ℝ, 0 ≤ a → IsNegativeConditionedBrownianLaw a
      (negativeRogersPitmanWienerProbability a : Measure BrownianPath))
    (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a
      ((Q : Measure (ℚ → BrownianPath)).map (fun F => orderedRationalPathExtension F a)) := by
  have hmap (n : ℕ) : Q.map (fun F => if F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
        F (max (couplingRationalApprox n a) 0) else 0) =
      negativeRogersPitmanWienerProbability ((max (couplingRationalApprox n a) 0 : ℚ) : ℝ) :=
    (Subtype.ext (Measure.map_congr (hgood.mono fun F hF => by dsimp only; rw [ite_eq_left hF]))).trans
      (hrational _ (le_max_right _ _))
  have hparam : Tendsto (fun n => ((max (couplingRationalApprox n a) 0 : ℚ) : ℝ)) atTop (𝓝 a) := by
    simp only [Rat.cast_max, Rat.cast_zero]
    simpa only [max_eq_left ha] using (couplingRationalApprox_tendsto a).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hcont (V : BrownianTriple) : Continuous (fun r : ℝ => negativeRogersPitmanPath r V) :=
    (ContinuousMap.continuous_of_continuous_uncurry <|
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        change Continuous (fun p : ℝ × ℝ≥0 => V i p.2 + (if i = 0 then p.1 * (p.2 : ℝ) else 0))
        split_ifs <;> fun_prop)).norm).neg
  have hrad : Tendsto (fun n => negativeRogersPitmanWienerProbability ((max (couplingRationalApprox n a) 0 : ℚ) : ℝ))
      atTop (𝓝 (negativeRogersPitmanWienerProbability a)) :=
    coupling_probabilityMap_tendsto_of_ae _ _ _ (fun n => measurable_negativeRogersPitmanPath _)
      (measurable_negativeRogersPitmanPath a) (ae_of_all _ fun V => (hcont V).continuousAt.tendsto.comp hparam)
  simp_rw [← hmap] at hrad
  have hprob : Tendsto (fun n => Q.map (fun F => if F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) then
        F (max (couplingRationalApprox n a) 0) else 0)) atTop (𝓝 (Q.map (fun F => orderedRationalPathExtension F a))) :=
    coupling_probabilityMap_tendsto_of_ae Q _ _
      (fun n => ((measurable_clipped_selector n).comp (measurable_const.prodMk measurable_id)).ite
        (isClosed_negativeEntranceOrderSet ((↑) : ℚ → ℝ)).measurableSet measurable_const)
      (measurable_orderedRationalPathExtension_at a) (ae_of_all _ fun F => orderedRationalPathExtension_approx_tendsto F a)
  have heq := congrArg (fun R : ProbabilityMeasure BrownianPath => (R : Measure BrownianPath))
    (tendsto_nhds_unique hprob hrad)
  change (Q : Measure (ℚ → BrownianPath)).map (fun F => orderedRationalPathExtension F a) =
    (negativeRogersPitmanWienerProbability a : Measure BrownianPath) at heq
  rw [heq]; exact hradial a ha

end DOZZ.Proofs
