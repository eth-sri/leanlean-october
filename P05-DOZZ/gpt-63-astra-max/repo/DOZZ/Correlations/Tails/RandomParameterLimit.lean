/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ReflectionMassMeasurability
public import DOZZ.GMC.Moments.ChaosLawFDD
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! Correlated finite test selection in the pin-copy limit passage. -/

/-! Uniform probability approximation for correlated random compact tests. -/

/-- A uniformly negligible probability approximation preserves the cutoff limit.
The approximants may be selected using the same outcome as the chaos. -/
theorem tendstoInMeasure_uniform_approximation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (a : ℕ → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (hconv : ∀ k, TendstoInMeasure P (a k) atTop (b k))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ e : ℕ → ℝ≥0∞,
      Tendsto e atTop (𝓝 0) ∧
      (∀ k n, P {ω | ε ≤ ‖f n ω - a k n ω‖} ≤ e k) ∧
      (∀ k, P {ω | ε ≤ ‖b k ω - g ω‖} ≤ e k)) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let t : ℝ := ε / 3
  have ht : 0 < t := by positivity
  obtain ⟨e, he, hleft, hright⟩ := happrox t ht
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hd : 0 < δ / 3 := ENNReal.div_pos_iff.mpr ⟨hδ.ne', by norm_num⟩
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp he) (δ / 3) hd
  have hk := hK K le_rfl
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_norm.mp (hconv K)) t ht)) (δ / 3) hd
  refine ⟨N, fun n hn => ?_⟩
  let L := {ω | t ≤ ‖f n ω - a K n ω‖}
  let C := {ω | t ≤ ‖a K n ω - b K ω‖}
  let R := {ω | t ≤ ‖b K ω - g ω‖}
  trans P L + P C + P R
  · refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
    intro ω hω
    by_contra hnot
    have hL : ‖f n ω - a K n ω‖ < t := lt_of_not_ge (fun h => hnot (Or.inl (Or.inl h)))
    have hC : ‖a K n ω - b K ω‖ < t := lt_of_not_ge (fun h => hnot (Or.inl (Or.inr h)))
    have hR : ‖b K ω - g ω‖ < t := lt_of_not_ge (fun h => hnot (Or.inr h))
    have htriangle : ‖f n ω - g ω‖ ≤ ‖f n ω - a K n ω‖ +
        ‖a K n ω - b K ω‖ + ‖b K ω - g ω‖ := by
      have h1 := norm_add_le (f n ω - a K n ω) (a K n ω - b K ω)
      have h2 := norm_add_le (f n ω - b K ω) (b K ω - g ω)
      conv at h1 => lhs; rhs; ring
      conv at h2 => lhs; rhs; ring
      linarith
    have hsum : ‖f n ω - g ω‖ < ε := by
      dsimp [t] at hL hC hR
      simp only [Real.norm_eq_abs] at htriangle ⊢
      linarith
    exact (not_le_of_gt hsum) hω
  refine le_of_le_of_eq (add_le_add (add_le_add ((hleft K n).trans hk) (hN n hn)) ((hright K).trans hk)) ?_
  simp

/-! Passing correlated random tests to the chaos limit by uniform mean approximation. -/

/-- Uniform mean approximation by tests whose limits are already known suffices for a
random test. The test choice may depend on the same outcome as the random measure. -/
theorem tendstoInMeasure_L1_approximation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (a : ℕ → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (hconv : ∀ k, TendstoInMeasure P (a k) atTop (b k))
    (c : ℕ → ℝ≥0∞) (hc : Tendsto c atTop (𝓝 0))
    (hleftmeas : ∀ k n, AEMeasurable (fun ω => ENNReal.ofReal ‖f n ω - a k n ω‖) P)
    (hrightmeas : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal ‖b k ω - g ω‖) P)
    (hleft : ∀ k n, ∫⁻ ω, ENNReal.ofReal ‖f n ω - a k n ω‖ ∂P ≤ c k)
    (hright : ∀ k, ∫⁻ ω, ENNReal.ofReal ‖b k ω - g ω‖ ∂P ≤ c k) :
    TendstoInMeasure P f atTop g := by
  apply tendstoInMeasure_uniform_approximation P f g a b hconv
  intro ε hε
  have hε0 := (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨(c · / ENNReal.ofReal ε), ?_, ?_, ?_⟩
  · simpa using ENNReal.Tendsto.div_const hc (Or.inr hε0)
  · intro k n
    have heq : {ω | ε ≤ ‖f n ω - a k n ω‖} =
        {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖f n ω - a k n ω‖} := by
      ext ω
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).symm
    exact heq ▸ (meas_ge_le_lintegral_div (hleftmeas k n) hε0 ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hleft k n) _)
  · intro k
    have heq : {ω | ε ≤ ‖b k ω - g ω‖} =
        {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖b k ω - g ω‖} := by
      ext ω
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).symm
    exact heq ▸ (meas_ge_le_lintegral_div (hrightmeas k) hε0 ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (hright k) _)

/-! Countably many deterministic test limits permit an outcome-dependent test choice. -/

/-- Correlated selection from a countable test family preserves convergence in measure.
Finite truncation reduces the assertion to finite-coordinate convergence; the discarded
choice tail vanishes by continuity of the finite source measure. -/
theorem tendstoInMeasure_countable_selection
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℕ → ℝ) (g : Ω → ℕ → ℝ) (choice : Ω → ℕ)
    (hc : Measurable choice)
    (hcoord : ∀ i, TendstoInMeasure P (fun n ω => f n ω i) atTop (g · i)) :
    TendstoInMeasure P (fun n ω => f n ω (choice ω)) atTop (fun ω => g ω (choice ω)) := by
  let select : (k : ℕ) → Ω → Fin (k+1) :=
    fun k ω => ⟨min (choice ω) k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let a : ℕ → ℕ → Ω → ℝ := fun k n ω => f n ω (select k ω)
  let b : ℕ → Ω → ℝ := fun k ω => g ω (select k ω)
  /- Choosing a test from a finite family, even using the source outcome, preserves its limit.
No independence between the choice and the cutoff chaos is required. -/
  have hab (k : ℕ) : TendstoInMeasure P (a k) atTop (b k) :=
    by
    let f := fun n ω (i : Fin (k+1)) => f n ω i
    let g := fun ω (i : Fin (k+1)) => g ω i
    have hv := tendstoInMeasure_pi_finite P f g (fun i => hcoord i)
    rw [tendstoInMeasure_iff_norm] at hv ⊢
    intro ε hε
    have hsubset n : {ω | ε ≤ ‖f n ω ((select k) ω) - g ω ((select k) ω)‖} ⊆
        {ω | ε ≤ ‖f n ω - g ω‖} := by
      intro ω hω
      exact hω.trans (norm_le_pi_norm _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv ε hε)
      (fun _ => zero_le) (fun n => measure_mono (hsubset n))
  let S : ℕ → Set Ω := fun k => {ω | k < choice ω}
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_lt measurable_const hc
  have hanti : Antitone S := by
    intro i j hij ω hω
    exact lt_of_le_of_lt hij hω
  have hempty : (⋂ k, S k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact (lt_irrefl (choice ω)) ((mem_iInter.mp hω) (choice ω))
  apply tendstoInMeasure_uniform_approximation P _ _ a b hab
  intro ε hε
  refine ⟨fun k => P (S k), (by
    simpa only [Function.comp_def, hempty, measure_empty] using tendsto_measure_iInter_atTop (fun k => (hS k).nullMeasurableSet)
      hanti ⟨0, measure_ne_top P _⟩), ?_, ?_⟩
  · intro k n
    apply measure_mono
    intro ω hω
    by_contra hn
    have hle : choice ω ≤ k := le_of_not_gt hn
    have hsame : select k ω = choice ω := min_eq_left hle
    change ε ≤ ‖f n ω (choice ω) - f n ω (select k ω)‖ at hω
    rw [hsame, sub_self, norm_zero] at hω
    exact (not_le_of_gt hε) hω
  · intro k
    apply measure_mono
    intro ω hω
    by_contra hn
    have hle : choice ω ≤ k := le_of_not_gt hn
    have hsame : select k ω = choice ω := min_eq_left hle
    change ε ≤ ‖g ω (select k ω) - g ω (choice ω)‖ at hω
    rw [hsame, sub_self, norm_zero] at hω
    exact (not_le_of_gt hε) hω

/-! Correlated real parameters in cutoff test functions. -/

/-- A countable grid approximating a real parameter from below. -/
def parameterGrid (k : ℕ) (t : ℝ) : ℝ :=
  (Int.floor (((k : ℝ) + 1) * t) : ℝ) / ((k : ℝ) + 1)

theorem parameter_grid_error (k : ℕ) (t : ℝ) :
    |t - parameterGrid k t| ≤ 1 / ((k : ℝ) + 1) := by
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have hlo := Int.floor_le (((k : ℝ) + 1) * t)
  have hhi := Int.lt_floor_add_one (((k : ℝ) + 1) * t)
  have hle : parameterGrid k t ≤ t := (div_le_iff₀ hd).mpr (by simpa [mul_comm] using hlo)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  dsimp [parameterGrid]
  conv_lhs => equals (t * (k + 1) - Int.floor ((k + 1) * t)) / (k + 1) => field_simp
  rw [div_le_div_iff_of_pos_right hd]
  nlinarith

/-- A random parameter can be substituted into deterministic cutoff limits when the
parameter approximation has a uniform integrable error envelope. Neither the parameter
nor the envelope is required to be independent of the random measures. -/
theorem tendstoInMeasure_random_parameter
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ → ℝ) (g : Ω → ℝ → ℝ)
    (θ : Ω → ℝ) (hθ : Measurable θ)
    (hcoord : ∀ t, TendstoInMeasure P (fun n ω => f n ω t) atTop (g · t))
    (L : ℕ → Ω → ℝ≥0∞) (Llim : Ω → ℝ≥0∞)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hL : ∀ n, ∫⁻ ω, L n ω ∂P ≤ C) (hLlim : ∫⁻ ω, Llim ω ∂P ≤ C)
    (hmeas : ∀ k n, AEMeasurable (fun ω => ENNReal.ofReal
      ‖f n ω (θ ω) - f n ω (parameterGrid k (θ ω))‖) P)
    (hmeaslim : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal
      ‖g ω (parameterGrid k (θ ω)) - g ω (θ ω)‖) P)
    (herror : ∀ k n ω, ENNReal.ofReal
      ‖f n ω (θ ω) - f n ω (parameterGrid k (θ ω))‖ ≤
        ENNReal.ofReal (1 / (k + 1)) * L n ω)
    (herrorlim : ∀ k ω, ENNReal.ofReal
      ‖g ω (parameterGrid k (θ ω)) - g ω (θ ω)‖ ≤
        ENNReal.ofReal (1 / (k + 1)) * Llim ω) :
    TendstoInMeasure P (fun n ω => f n ω (θ ω)) atTop (fun ω => g ω (θ ω)) := by
  let a : ℕ → ℕ → Ω → ℝ := fun k n ω => f n ω (parameterGrid k (θ ω))
  let b : ℕ → Ω → ℝ := fun k ω => g ω (parameterGrid k (θ ω))
  have hab (k : ℕ) : TendstoInMeasure P (a k) atTop (b k) := by
    let choice : Ω → ℕ := fun ω => Encodable.encode
      (Int.floor ((k + 1) * θ ω))
    let param : ℕ → ℝ := fun i =>
      (Encodable.decode (α := ℤ) i).getD 0 / (k + 1)
    have hp (ω : Ω) : param (choice ω) = parameterGrid k (θ ω) := by
      unfold param
      rw [Encodable.encodek]
      rfl
    simpa only [hp] using tendstoInMeasure_countable_selection P
      (fun n ω i => f n ω (param i)) (fun ω i => g ω (param i)) choice ((measurable_of_countable (Encodable.encode : ℤ → ℕ)).comp
        (Int.measurable_floor.comp (hθ.const_mul _)))
        (fun i => hcoord (param i))
  have hi : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  apply tendstoInMeasure_L1_approximation P _ _ a b hab _ (by
    simpa only [ENNReal.ofReal_zero, zero_mul, Function.comp_def] using
      ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hi) (Or.inr hC)) hmeas hmeaslim
  · intro k n
    exact (lintegral_mono (herror k n)).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      bound)
  · intro k
    exact (lintegral_mono (herrorlim k)).trans (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr)

/-! Scalar pin removal in the cutoff-to-limit passage. No independence is needed. -/

/-! Attach an independent pin multiplier to equal mass laws. -/

theorem independent_product_law
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (R : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (f : Ω → ℝ≥0∞) (g : Ξ → ℝ≥0∞) (S : Ω → ℝ≥0∞)
    (hf : AEMeasurable f P) (hg : AEMeasurable g R) (hS : AEMeasurable S P)
    (hl : P.map f = R.map g) :
    (P.prod P).map (fun q => S q.2*f q.1) =
      (R.prod P).map (fun q => S q.2*g q.1) := by
  have hfl : HasLaw f (P.map f) P := ⟨hf,rfl⟩
  have hgl : HasLaw g (P.map f) R := ⟨hg,hl.symm⟩
  have hSl : HasLaw S (P.map S) P := ⟨hS,rfl⟩
  have h₁ := hfl.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  have h₂ := hgl.comp (measurePreserving_fst (μ := R) (ν := P)).hasLaw
  have h₃ := hSl.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
  have h₄ := hSl.comp (measurePreserving_snd (μ := R) (ν := P)).hasLaw
  have hid₁ : IdentDistrib (f ∘ Prod.fst) (g ∘ Prod.fst) (P.prod P) (R.prod P) :=
    ⟨h₁.aemeasurable,h₂.aemeasurable,h₁.map_eq.trans h₂.map_eq.symm⟩
  exact ((hid₁.prodMk ⟨h₃.aemeasurable,h₄.aemeasurable,h₃.map_eq.trans h₄.map_eq.symm⟩ (indepFun_prod₀ hf hS) (indepFun_prod₀ hg hS)).comp (measurable_snd.mul measurable_fst)).map_eq

end DOZZ.Proofs

namespace DOZZ.Proofs

open Metric Set

/-! A common compact localization, equal to one on a smaller insertion ball. -/

theorem localization_bump (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ χ : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      tsupport χ ⊆ ball 0 ρ ∧
      ∀ x ∈ closedBall 0 (ρ/4), χ x = 1 := by
  let b : ContDiffBump (0 : ℂ) :=
    { rIn := ρ/4, rOut := ρ/2,
      rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (b : ℂ → ℝ)
    b.continuous 1 (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      exact b.le_one),b.hasCompactSupport,fun x => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · erw [b.tsupport_eq]
    exact closedBall_subset_ball (by grind)
  · intro x hx
    exact b.one_of_mem_closedBall hx

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! Pointwise localization comparisons retain infinite singular masses. -/

theorem localized_mass_comparison
    (μ : Measure ℂ) (z : ℂ) (δ : ℝ)
    (χ : ℂ → ℝ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x ∉ Metric.ball z 1, χ x = 0)
    (hχone : ∀ x ∈ Metric.ball z δ, χ x = 1)
    (w : ℂ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, ENNReal.ofReal (χ x)*w x ∂μ) ≤ (∫⁻ x in Metric.ball z 1, w x ∂μ) ∧
    (∫⁻ x in Metric.ball z 1, w x ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (χ x)*w x ∂μ)+
        (∫⁻ x in Metric.ball z 1 \ Metric.ball z δ, w x ∂μ) := by
  have hball := (Metric.isOpen_ball (x := z) (ε := (1 : ℝ))).measurableSet
  have hdiff := hball.diff ((Metric.isOpen_ball (x := z) (ε := δ)).measurableSet)
  constructor
  · rw [← lintegral_indicator hball]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ Metric.ball z 1
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hχ x).2)
    · rw [indicator_of_notMem hx,hχzero x hx,ENNReal.ofReal_zero,zero_mul]
  · rw [← lintegral_indicator hball, ← lintegral_indicator hdiff,
      ← lintegral_add_right _ (hw.indicator hdiff)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ Metric.ball z 1
    · rw [indicator_of_mem hx]
      by_cases hxδ : x ∈ Metric.ball z δ
      · rw [hχone x hxδ,ENNReal.ofReal_one,one_mul]
        exact le_self_add
      · exact le_add_of_le_right (by rw [indicator_of_mem (show x ∈ Metric.ball z 1 \ Metric.ball z δ from ⟨hx,hxδ⟩)])
    · rw [indicator_of_notMem hx]
      exact zero_le

theorem copied_mass_comparison
    (μ : Measure ℂ) (δ ρ : ℝ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1)
    (χ : ℂ → ℝ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x ∉ Metric.ball (0 : ℂ) ρ, χ x = 0)
    (hχone : ∀ x ∈ Metric.ball (0 : ℂ) δ, χ x = 1)
    (u v e : ℂ → ℝ≥0∞) (hv : Measurable v) (he : Measurable e)
    (huv : ∀ x ∈ Metric.ball (0 : ℂ) ρ, u x ≤ v x+e x ∧ v x ≤ u x+e x) :
    (∫⁻ x, ENNReal.ofReal (χ x)*u x ∂μ) ≤
      (∫⁻ x in Metric.ball (0 : ℂ) 1, v x ∂μ)+(∫⁻ x in Metric.ball (0 : ℂ) ρ, e x ∂μ) ∧
    (∫⁻ x in Metric.ball (0 : ℂ) 1, v x ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (χ x)*u x ∂μ)+
        (∫⁻ x in Metric.ball (0 : ℂ) ρ, e x ∂μ)+
        (∫⁻ x in Metric.ball (0 : ℂ) 1 \ Metric.ball (0 : ℂ) δ, v x ∂μ) := by
  have hb := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := (1 : ℝ))).measurableSet
  have hρm := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ)).measurableSet
  have hd := hb.diff ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := δ)).measurableSet)
  constructor
  · rw [← lintegral_indicator hb,← lintegral_indicator hρm,← lintegral_add_left (hv.indicator hb)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ Metric.ball (0 : ℂ) ρ
    · rw [indicator_of_mem hx,indicator_of_mem (Metric.ball_subset_ball hρ1 hx)]
      exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hχ x).2)).trans (huv x hx).1
    · rw [hχzero x hx,ENNReal.ofReal_zero,zero_mul]
      exact zero_le
  · rw [← lintegral_indicator hb,← lintegral_indicator hρm,← lintegral_indicator hd,
      ← lintegral_add_right _ (he.indicator hρm),← lintegral_add_right _ (hv.indicator hd)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hx]
      by_cases hxδ : x ∈ Metric.ball (0 : ℂ) δ
      · have hxρ := Metric.ball_subset_ball hδρ hxδ
        rw [hχone x hxδ,ENNReal.ofReal_one,one_mul,indicator_of_mem hxρ]
        exact (huv x hxρ).2.trans le_self_add
      · exact le_add_of_le_right (by rw [indicator_of_mem (show x ∈ Metric.ball (0 : ℂ) 1 \ Metric.ball 0 δ from ⟨hx,hxδ⟩)])
    · rw [indicator_of_notMem hx]
      exact zero_le

/-! An independent Gaussian pin preserves the exponential last-cut moment rate. -/

theorem independent_prefactor_moment_gap
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [SFinite P] [SFinite Q]
    (J Jc : Ω → ℝ≥0∞) (S : Ξ → ℝ≥0∞)
    (hJ : AEMeasurable J P) (hJc : AEMeasurable Jc P) (hS : AEMeasurable S Q)
    (p L D γ c : ℝ) (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hSm : (∫⁻ ω, S ω^p ∂Q).toReal ≤ L)
    (hgap : (∫⁻ ω, J ω^p ∂P).toReal-(∫⁻ ω, Jc ω^p ∂P).toReal ≤ D*Real.exp (-γ*c)) :
    (∫⁻ q : Ω × Ξ, (S q.2*J q.1)^p ∂P.prod Q).toReal -
      (∫⁻ q : Ω × Ξ, (S q.2*Jc q.1)^p ∂P.prod Q).toReal ≤ L*D*Real.exp (-γ*c) := by
  have hprod (A : Ω → ℝ≥0∞) (hA : AEMeasurable A P) :
      (∫⁻ q : Ω × Ξ, (S q.2*A q.1)^p ∂P.prod Q).toReal =
        (∫⁻ ω, S ω^p ∂Q).toReal*(∫⁻ ω, A ω^p ∂P).toReal := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp,mul_comm (S _ ^ p)]
    rw [lintegral_prod_mul (hA.pow_const p) (hS.pow_const p),ENNReal.toReal_mul,mul_comm]
  rw [hprod J hJ,hprod Jc hJc,← mul_sub]
  refine le_trans (mul_le_mul_of_nonneg_left hgap ENNReal.toReal_nonneg) ?_
  refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
  exact mul_le_mul_of_nonneg_right hSm (mul_nonneg hD (Real.exp_nonneg _))

/-! Uniform power-tail variation under a small relative threshold shift. -/

theorem shifted_negative_power_bound (p P y : ℝ)
    (hp : 0 ≤ p) (hpP : p ≤ P) (hy : y ∈ Icc (1/2) (3/2)) :
    |y^(-p)-1| ≤ P*2^(P+1)*|y-1| := by
  have hder (t : ℝ) (ht : t ∈ Icc (1/2) (3/2)) :
      HasDerivWithinAt (·^(-p)) ((-p)*t^(-p-1))
        (Icc (1/2) (3/2)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith only [ht.1])))).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc (1/2) (3/2)) :
      ‖(-p)*t^(-p-1)‖ ≤ P*2^(P+1) := by
    have ht0 : 0 < t := by linarith only [ht.1]
    rw [norm_mul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hp,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    refine mul_le_mul hpP ?_ (Real.rpow_nonneg ht0.le _) (hp.trans hpP)
    refine le_trans (Real.rpow_le_rpow_of_nonpos
      (by norm_num) ht.1 (by linarith)) ?_
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add hpP le_rfl))
    rw [one_div,Real.inv_rpow zero_le_two,← Real.rpow_neg zero_le_two]
    congr 1
    ring
  simpa using (convex_Icc (1/2 : ℝ) (3/2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (by constructor <;> norm_num : (1 : ℝ) ∈ Icc (1/2 : ℝ) (3/2 : ℝ)) hy

/-! Uniform control of the leading tail at the shifted thresholds in the localization sandwich. -/

theorem uniform_power_tail_shift
    (T : ℝ → ℝ) (x y p P η a c cmax E : ℝ)
    (hx : 1 ≤ x) (hy : y ∈ Icc (1/2) (3/2))
    (hp : 0 ≤ p) (hpP : p ≤ P) (hη : 0 < η) (ha : η ≤ a)
    (hc : 0 ≤ c) (hcc : c ≤ cmax) (hE : 0 ≤ E)
    (hshift : |y-1| ≤ x^(-a))
    (hTail : |T (x*y)-c*(x*y)^(-p)| ≤ E*(x*y)^(-p-η)) :
    |T (x*y)-c*x^(-p)| ≤
      (E*2^(P+η)+cmax*P*2^(P+1))*x^(-p-η) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := by linarith only [hy.1]
  have hP : 0 ≤ P := hp.trans hpP
  have hpow (q : ℝ) : (x*y)^q = x^q*y^q := Real.mul_rpow hx0.le hy0.le
  have hybound : y^(-p-η) ≤ 2^(P+η) := by
    refine le_trans (Real.rpow_le_rpow_of_nonpos
      (by norm_num) hy.1 (by linarith)) ?_
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add hpP le_rfl))
    rw [one_div,Real.inv_rpow zero_le_two,← Real.rpow_neg zero_le_two]
    congr 1
    ring
  have hLeading : E*(x*y)^(-p-η) ≤ (E*2^(P+η))*x^(-p-η) := by
    rw [hpow]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hybound (mul_nonneg hE (Real.rpow_nonneg hx0.le _))
  have hDifference : |c*(x*y)^(-p)-c*x^(-p)| ≤
      (cmax*P*2^(P+1))*x^(-p-η) := by
    have hv := shifted_negative_power_bound p P y hp hpP hy
    have h0 : 0 ≤ c*x^(-p) := mul_nonneg hc (Real.rpow_nonneg hx0.le _)
    conv_lhs => rhs; equals (c*x^(-p))*(y^(-p)-1) =>
      rw [hpow]
      ring
    rw [abs_mul, abs_of_nonneg h0]
    refine le_trans (mul_le_mul_of_nonneg_left hv h0) ?_
    trans (cmax*P*2^(P+1))*(x^(-p)*x^(-a))
    · calc _ ≤ (c*x^(-p))*(P*2^(P+1)*x^(-a)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hshift
                (mul_nonneg hP (Real.rpow_nonneg zero_le_two _))) h0
        _ = c*(P*2^(P+1)*(x^(-p)*x^(-a))) := by ring
        _ ≤ cmax*(P*2^(P+1)*(x^(-p)*x^(-a))) :=
            mul_le_mul_of_nonneg_right hcc (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (mul_nonneg (mul_nonneg (hc.trans hcc) hP) (Real.rpow_nonneg zero_le_two _))
  trans |T (x*y)-c*(x*y)^(-p)|+|c*(x*y)^(-p)-c*x^(-p)|
  · exact abs_sub_le _ _ _
  refine le_of_le_of_eq (add_le_add (hTail.trans hLeading) hDifference) ?_
  ring

/-! The polynomial error threshold retains a fixed relative margin for every x at least one. -/

theorem polynomial_shift_size (x a : ℝ) (hx : 1 ≤ x) (ha : 0 ≤ a) :
    0 < x^(1-a)/4 ∧ x^(1-a)/4 ≤ x/4 ∧
      (x^(1-a)/4)/x = x^(-a)/4 := by
  have hx0 := zero_lt_one.trans_le hx
  refine ⟨by positivity,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le hx (sub_le_self _ ha)) (Real.rpow_one x)
  · rw [Real.rpow_sub hx0,Real.rpow_one,Real.rpow_neg hx0.le]
    field_simp

theorem polynomial_shift_relative (x a s : ℝ) (hx : 1 ≤ x) (ha : 0 ≤ a)
    (hs : |s| ≤ 2) :
    let h := x^(1-a)/4
    let y := (x+s*h)/x
    y ∈ Icc (1/2 : ℝ) (3/2 : ℝ) ∧ |y-1| ≤ x^(-a) := by
  dsimp only
  have hbound : |(x+s*(x^(1-a)/4))/x-1| ≤ x^(-a)/2 := by
    trans |s| *(x^(-a)/4)
    · conv_lhs => rhs; equals s*((x^(1-a)/4)/x) =>
        field_simp
        ring
      rw [abs_mul, (polynomial_shift_size x a hx ha).2.2,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hx).le (-a)) (by norm_num : (0 : ℝ) ≤ 4))]
    linarith only [(mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x^(-a)/4))]
  refine ⟨?_,hbound.trans (by bound)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (hbound.trans (div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr ha)) (by norm_num)))
  grind

/-! Uniform tail errors from the two localization comparisons and their moment bounds. -/

theorem uniform_tail_sandwich_bound
    (T L : ℝ → ℝ) (p P η a r R c cmax E K₁ K₂ : ℝ)
    (hp : 0 ≤ p) (hpP : p ≤ P) (hη : 0 < η) (ha : η ≤ a)
    (hrR : r ≤ R) (hslack : p+η ≤ (1-a)*r)
    (hc : 0 ≤ c) (hcc : c ≤ cmax) (hE : 0 ≤ E) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hT : ∀ x : ℝ, 1 ≤ x → 0 ≤ T x ∧ T x ≤ 1)
    (hL : ∀ x : ℝ, 1 ≤ x → |L x-c*x^(-p)| ≤ E*x^(-p-η))
    (hSand : ∀ x : ℝ, 2 ≤ x →
      let h := x^(1-a)/4
      L (x+h)-K₂*h^(-r) ≤ T x ∧ T x ≤ L (x-2*h)+(K₁+K₂)*h^(-r))
    (x : ℝ) (hx : 1 ≤ x) :
    |T x-c*x^(-p)| ≤
      ((1+cmax)*2^(P+η)+E*2^(P+η)+cmax*P*2^(P+1)+(K₁+K₂)*4^R)*x^(-p-η) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hP : 0 ≤ P := hp.trans hpP
  have hcm : 0 ≤ cmax := hc.trans hcc
  let Csmall := (1+cmax)*2^(P+η)
  let Cshift := E*2^(P+η)+cmax*P*2^(P+1)
  let Cerr := (K₁+K₂)*4^R
  have hCs : 0 ≤ Csmall := by positivity
  have hCl : 0 ≤ Cshift := by positivity
  have hCe : 0 ≤ Cerr := by positivity
  suffices H : |T x-c*x^(-p)| ≤ (Csmall+Cshift+Cerr)*x^(-p-η) by
    linarith
  by_cases hx2 : 2 ≤ x
  · let h := x^(1-a)/4
    have hs := hSand x hx2
    have hrate : h^(-r) ≤ 4^R*x^(-p-η) :=
      by
      have hx0 := zero_lt_one.trans_le hx
      conv_lhs => equals 4^r*x^(-(1-a)*r) =>
        rw [Real.div_rpow (Real.rpow_nonneg hx0.le _) (by norm_num),
          ← Real.rpow_mul hx0.le,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),div_inv_eq_mul,mul_comm]
        congr 1
        congr 1
        ring
      bound
    have hshift (s : ℝ) (hs : |s| ≤ 2) :
        |L (x+s*h)-c*x^(-p)| ≤ Cshift*x^(-p-η) := by
      let y := (x+s*h)/x
      have hy := polynomial_shift_relative x a s hx (hη.le.trans ha) hs
      have hxy1 : 1 ≤ x*y := by
        have hb := mul_le_mul_of_nonneg_left hy.1.1 hx0.le
        nlinarith only [hb,hx2]
      have hb := uniform_power_tail_shift L x y p P η a c cmax E hx hy.1
        hp hpP hη ha hc hcc hE hy.2 (hL _ hxy1)
      convert hb using 4
      symm
      dsimp [y]; field_simp
    have hupper := (abs_le.mp (hshift (-2) (by norm_num))).2
    have hlower := (abs_le.mp (hshift 1 (by norm_num))).1
    rw [one_mul] at hlower
    have herr₁ : K₂*h^(-r) ≤ Cerr*x^(-p-η) := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hK₁) (Real.rpow_nonneg (by positivity) _)) ?_
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hrate (add_nonneg hK₁ hK₂)) ?_
      ring
    have herr₂ : (K₁+K₂)*h^(-r) ≤ Cerr*x^(-p-η) := by
      simpa [Cerr,mul_assoc] using mul_le_mul_of_nonneg_left hrate (add_nonneg hK₁ hK₂)
    have hsmall : 0 ≤ Csmall*x^(-p-η) := mul_nonneg hCs (Real.rpow_nonneg hx0.le _)
    have hU : L (x-2*h)-c*x^(-p) ≤ Cshift*x^(-p-η) := by
      grind
    apply abs_le.mpr
    constructor <;> rw [add_mul,add_mul] <;> dsimp only at hs <;> linarith only [hs.1,hs.2,hlower,hU,herr₁,herr₂,hsmall]
  · have hx2' : x ≤ 2 := le_of_not_ge hx2
    have hpone : x^(-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hp)
    have hcx : c*x^(-p) ≤ cmax := (mul_le_of_le_one_right hc hpone).trans hcc
    have hcx0 : 0 ≤ c*x^(-p) := mul_nonneg hc (Real.rpow_nonneg hx0.le _)
    have hrough : |T x-c*x^(-p)| ≤ 1+cmax := by
      apply abs_le.mpr
      obtain ⟨ht0,ht1⟩ := hT x hx
      constructor <;> linarith only [ht0,ht1,hcx,hcx0,hcm]
    have hpow : 2^(-(P+η)) ≤ x^(-p-η) := by
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (Real.rpow_le_rpow_of_nonpos hx0 hx2' (by linarith))
    have hmain : 1+cmax ≤ Csmall*x^(-p-η) := by
      have h := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (show 0 ≤ 1+cmax by linarith) (Real.rpow_nonneg zero_le_two (P+η)))
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero,
        mul_one] at h
      exact h
    exact hrough.trans (hmain.trans (mul_le_mul_of_nonneg_right
      (by linarith) (Real.rpow_nonneg hx0.le _)))

/-! Event bounds for the sum of two possibly dependent positive masses. -/

theorem two_mass_tail_sandwich
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A B : Ω → ℝ) (hB : AEMeasurable B P)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) (x h : ℝ) :
    P.real {ω | x < A ω} + P.real {ω | x < B ω} -
      P.real {ω | x < A ω ∧ x < B ω} ≤ P.real {ω | x < A ω+B ω} ∧
    P.real {ω | x < A ω+B ω} ≤
      P.real {ω | x-h < A ω} + P.real {ω | x-h < B ω} +
        P.real {ω | h < A ω ∧ h < B ω} := by
  constructor
  · have hi : {ω | x < A ω} ∪ {ω | x < B ω} ⊆ {ω | x < A ω+B ω} := by
      intro ω hω
      rcases hω with hω | hω
      · grind
      · grind
    have hm := measureReal_mono hi (μ := P)
    have hu := measureReal_union_add_inter₀ (μ := P)
      (s := {ω | x < A ω}) (nullMeasurableSet_lt aemeasurable_const hB)
    change P.real ({ω | x < A ω} ∪ {ω | x < B ω}) +
      P.real {ω | x < A ω ∧ x < B ω} = _ at hu
    linarith
  · have hi : {ω | x < A ω+B ω} ⊆
        ({ω | x-h < A ω} ∪ {ω | x-h < B ω}) ∪ {ω | h < A ω ∧ h < B ω} := by
      intro ω hω
      by_cases ha : x-h < A ω
      · exact Or.inl (Or.inl ha)
      by_cases hb : x-h < B ω
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨by dsimp at *; linarith, by dsimp at *; linarith⟩
    have hm := measureReal_mono hi (μ := P)
    have h1 := measureReal_union_le (μ := P)
      ({ω | x-h < A ω} ∪ {ω | x-h < B ω}) {ω | h < A ω ∧ h < B ω}
    have h2 := measureReal_union_le (μ := P) {ω | x-h < A ω} {ω | x-h < B ω}
    linarith

/-! Keep one threshold of order x in the two-insertion remainder event. -/

theorem two_mass_tail_half_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A B : Ω → ℝ) (x h : ℝ) :
    P.real {ω | x < A ω+B ω} ≤
      P.real {ω | x-h < A ω} + P.real {ω | x-h < B ω} +
        (P.real {ω | x/2 < A ω ∧ h < B ω} +
          P.real {ω | h < A ω ∧ x/2 < B ω}) := by
  let E₁ := {ω | x-h < A ω}
  let E₂ := {ω | x-h < B ω}
  let J₁ := {ω | x/2 < A ω ∧ h < B ω}
  let J₂ := {ω | h < A ω ∧ x/2 < B ω}
  have hi : {ω | x < A ω+B ω} ⊆ (E₁ ∪ E₂) ∪ (J₁ ∪ J₂) := by
    intro ω hω
    by_cases ha : x-h < A ω
    · exact Or.inl (Or.inl ha)
    by_cases hb : x-h < B ω
    · exact Or.inl (Or.inr hb)
    by_cases hx : x/2 < A ω
    · exact Or.inr (Or.inl ⟨hx,by dsimp at *; linarith⟩)
    · exact Or.inr (Or.inr ⟨by dsimp at *; linarith,by dsimp at *; linarith⟩)
  have hm := measureReal_mono hi (μ := P)
  have h1 := measureReal_union_le (μ := P) (E₁ ∪ E₂) (J₁ ∪ J₂)
  have h2 := measureReal_union_le (μ := P) E₁ E₂
  have h3 := measureReal_union_le (μ := P) J₁ J₂
  linarith

/-! Tail comparison by a positive extended-real remainder. -/

theorem ennreal_tail_domination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A B E : Ω → ℝ≥0∞) (hcomp : ∀ᵐ ω ∂P, A ω ≤ B ω+E ω)
    (x h : ℝ) (hh : 0 ≤ h) (hhx : h ≤ x) :
    (P {ω | ENNReal.ofReal x < A ω}).toReal ≤
      (P {ω | ENNReal.ofReal (x-h) < B ω}).toReal+
        (P {ω | ENNReal.ofReal h < E ω}).toReal := by
  have hsub : {ω | ENNReal.ofReal x < A ω} ≤ᵐ[P]
      {ω | ENNReal.ofReal (x-h) < B ω} ∪ {ω | ENNReal.ofReal h < E ω} := by
    filter_upwards [hcomp] with ω hω
    intro hx
    by_cases hb : ENNReal.ofReal (x-h) < B ω
    · exact Or.inl hb
    by_cases he : ENNReal.ofReal h < E ω
    · exact Or.inr he
    · have hsum : B ω+E ω ≤ ENNReal.ofReal x := by
        refine le_of_le_of_eq (add_le_add (le_of_not_gt hb) (le_of_not_gt he)) ?_
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hhx) hh,sub_add_cancel]
      grind
  have ht := ENNReal.toReal_mono (by finiteness) ((measure_mono_ae hsub).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at ht
  exact ht

/-! Moment bounds for the literal extended-real remainder events. -/

theorem ennreal_power_tail_le_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E : Ω → ℝ≥0∞) (hE : AEMeasurable E P) (r h : ℝ)
    (hr : 0 < r) (hh : 0 < h) (C : ℝ≥0∞) (hC : C < ⊤)
    (hm : (∫⁻ ω, E ω^r ∂P) ≤ C) :
    (P {ω | ENNReal.ofReal h < E ω}).toReal ≤ C.toReal*h^(-r) := by
  have hsub : {ω | ENNReal.ofReal h < E ω} ⊆
      {ω | ENNReal.ofReal (h^r) ≤ E ω^r} := by
    intro ω hω
    rw [← ENNReal.ofReal_rpow_of_pos hh]
    exact ENNReal.rpow_le_rpow hω.le hr.le
  have hp :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hh r)).ne'
  have hb0 := meas_ge_le_lintegral_div (hE.pow_const r) hp ENNReal.ofReal_ne_top
  change _ ≤ _ at hb0
  have ht := ENNReal.toReal_mono
    (ENNReal.div_ne_top hC.ne hp) (((measure_mono hsub).trans hb0).trans (ENNReal.div_le_div_right hm _))
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le _)] at ht
  exact ht.trans_eq (by rw [Real.rpow_neg hh.le,div_eq_mul_inv])

/-! Transport a localized law while bounding the two remainders on their own probability spaces. -/

theorem two_space_localization_tail_sandwich
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure P']
    (A L E : Ω → ℝ≥0∞) (B L' E' : Ω' → ℝ≥0∞)
    (hL : AEMeasurable L P) (hL' : AEMeasurable L' P') (hLaw : P.map L = P'.map L')
    (hSource : ∀ᵐ ω ∂P, L ω ≤ A ω ∧ A ω ≤ L ω+E ω)
    (hCopy : ∀ᵐ ω ∂P', L' ω ≤ B ω+E' ω ∧ B ω ≤ L' ω+E' ω)
    (x h : ℝ) (hh : 0 ≤ h) (hhx : 2*h ≤ x) :
    (P' {ω | ENNReal.ofReal (x+h) < B ω}).toReal-
      (P' {ω | ENNReal.ofReal h < E' ω}).toReal ≤
        (P {ω | ENNReal.ofReal x < A ω}).toReal ∧
    (P {ω | ENNReal.ofReal x < A ω}).toReal ≤
      (P' {ω | ENNReal.ofReal (x-2*h) < B ω}).toReal+
        (P {ω | ENNReal.ofReal h < E ω}).toReal+
        (P' {ω | ENNReal.ofReal h < E' ω}).toReal := by
  have hT (y : ℝ) : P {ω | ENNReal.ofReal y < L ω} =
      P' {ω | ENNReal.ofReal y < L' ω} := by
    have h := congrArg (· (Ioi (ENNReal.ofReal y))) hLaw
    rw [Measure.map_apply_of_aemeasurable hL measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable hL' measurableSet_Ioi] at h
    exact h
  constructor
  · have hb := ennreal_tail_domination P' B L' E'
      (hCopy.mono fun _ h => h.2) (x+h) h hh (by linarith)
    rw [add_sub_cancel_right,← hT x] at hb
    have hm : P {ω | ENNReal.ofReal x < L ω} ≤ P {ω | ENNReal.ofReal x < A ω} :=
      measure_mono_ae (hSource.mono fun ω hω hlt => hlt.trans_le hω.1)
    have ht := ENNReal.toReal_mono (by finiteness) hm
    linarith
  · have ha := ennreal_tail_domination P A L E
      (hSource.mono fun _ h => h.2) x h hh (by linarith)
    have hb := ennreal_tail_domination P' L' B E'
      (hCopy.mono fun _ h => h.1) (x-h) h hh (by linarith)
    rw [hT (x-h)] at ha
    grind

/-! Exact scalar tails of the independent Williams maximum. -/

theorem williams_maximum_tail (ν : ℝ) (hν : 0 < ν) (u : ℝ) :
    ((brownianMaximumReferenceLaw ν) (Ioi u)).toReal =
      if 0 ≤ u then Real.exp (-(2*ν*u)) else 1 := by
  let : IsProbabilityMeasure (expMeasure (2*ν)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hsum := probReal_add_probReal_compl (μ := expMeasure (2*ν)) (s := Iic u) measurableSet_Iic
  rw [compl_Iic] at hsum
  have hc := cdf_expMeasure_eq (by positivity : 0 < 2*ν) u
  rw [cdf_eq_real, Measure.real_def] at hc
  rw [brownianMaximumReferenceLaw_eq_expMeasure]
  split_ifs with hu
  · rw [ite_eq_left hu] at hc
    change ((expMeasure (2*ν)) (Iic u)).toReal + ((expMeasure (2*ν)) (Ioi u)).toReal = 1 at hsum
    linarith
  · rw [ite_eq_right hu] at hc
    change ((expMeasure (2*ν)) (Iic u)).toReal + ((expMeasure (2*ν)) (Ioi u)).toReal = 1 at hsum
    linarith

/-! Exact conditioning on the independent Pareto factor in the one-insertion tail estimate. -/

theorem williams_scaled_pareto_tail (ν γ x a : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hx : 0 < x) :
    ((brownianMaximumReferenceLaw ν) {m | x < a*Real.exp (γ*m)}).toReal =
      if a ≤ 0 then 0 else if a ≤ x then (a/x)^(2*ν/γ) else 1 := by
  by_cases ha0 : a ≤ 0
  · have he : {m : ℝ | x < a*Real.exp (γ*m)} = ∅ := by
      ext m
      simpa using not_lt.mpr ((mul_nonpos_of_nonpos_of_nonneg ha0 (Real.exp_nonneg _)).trans hx.le)
    rw [he, measure_empty, ENNReal.toReal_zero, ite_eq_left ha0]
  · have ha := lt_of_not_ge ha0
    have hy := div_pos hx ha
    conv_lhs => rhs; rhs; equals Ioi (Real.log (x/a)/γ) =>
      ext m
      simp [mem_ofPred_eq, mem_Ioi, div_lt_iff₀ hγ, mul_comm m γ, Real.log_lt_iff_lt_exp hy,
        div_lt_iff₀ ha, mul_comm a]
    rw [williams_maximum_tail ν hν, ite_eq_right ha0]
    by_cases hax : a ≤ x
    · rw [ite_eq_left (div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hax)) hγ.le), ite_eq_left hax, Real.rpow_def_of_pos (div_pos ha hx),
        Real.log_div hx.ne' ha.ne', Real.log_div ha.ne' hx.ne']
      congr 1
      ring
    · rw [ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos
        (Real.log_neg hy ((div_lt_one ha).mpr (lt_of_not_ge hax))) hγ)), ite_eq_right hax]

/-! The exact Pareto identity gives a remainder controlled by a higher moment. -/

theorem pareto_scalar_error_le (a x p r : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x) (hp : 0 < p) (hpr : p ≤ r) :
    |(if a ≤ 0 then 0 else if a ≤ x then (a/x)^p else 1)-(a/x)^p| ≤ (a/x)^r := by
  by_cases ha0 : a ≤ 0
  · simp only [le_antisymm ha0 ha, zero_div, Real.zero_rpow hp.ne', ite_eq_left le_rfl,
      sub_zero, abs_zero]
    positivity
  · rw [ite_eq_right ha0]
    by_cases hax : a ≤ x
    · rw [ite_eq_left hax, sub_self, abs_zero]
      positivity
    · rw [ite_eq_right hax]
      have hu := (one_le_div hx).mpr (le_of_not_ge hax)
      have hv := Real.one_le_rpow hu hp.le
      rw [abs_of_nonpos (by linarith)]
      linarith [Real.rpow_le_rpow_of_exponent_le hu hpr]

/-- The Pareto remainder in the one-insertion tail estimate uses only the indicated moments of the
independent amplitude. -/
theorem williams_pareto_tail_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → ℝ) (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω)
    (ν γ x r : ℝ) (hν : 0 < ν) (hγ : 0 < γ) (hx : 0 < x)
    (hpr : 2*ν/γ ≤ r)
    (hAp : Integrable (A ·^(2*ν/γ)) P)
    (hAr : Integrable (A ·^r) P) :
    |(((brownianMaximumReferenceLaw ν).prod P) {q : ℝ × Ω | x < A q.2*Real.exp (γ*q.1)}).toReal -
      x^(-(2*ν/γ)) * ∫ ω, A ω^(2*ν/γ) ∂P| ≤ x^(-r) * ∫ ω, A ω^r ∂P := by
  /- Conditioning is an exact probability identity before imposing moment assumptions. -/
  let p := 2*ν/γ
  have hp : 0 < p := by positivity
  let F : Ω → ℝ := fun ω => if A ω ≤ 0 then 0 else if A ω ≤ x then (A ω/x)^p else 1
  have hFb (ω : Ω) : 0 ≤ F ω ∧ F ω ≤ 1 := by
    dsimp [F]
    split_ifs with h0 hax
    · simp
    · exact ⟨Real.rpow_nonneg (div_nonneg (hA0 ω) hx.le) _,
        Real.rpow_le_one (div_nonneg (hA0 ω) hx.le) ((div_le_one hx).mpr hax) hp.le⟩
    · simp
  have heq (a : ℝ) (ha : 0 ≤ a) (s : ℝ) : (a/x)^s = x^(-s)*a^s := by
    rw [Real.div_rpow ha hx.le, Real.rpow_neg hx.le]
    ring
  conv_lhs => rhs; lhs; equals ∫ ω, (if A ω ≤ 0 then 0 else if A ω ≤ x then (A ω/x)^(2*ν/γ) else 1) ∂P =>
    let μ := brownianMaximumReferenceLaw ν
    let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
    have hs : MeasurableSet {q : ℝ × Ω | x < A q.2*Real.exp (γ*q.1)} :=
      measurableSet_lt measurable_const ((hA.comp measurable_snd).mul
        (measurable_fst.const_mul γ).exp)
    rw [Measure.prod_apply_symm hs, ← integral_toReal (measurable_measure_prodMk_right (μ := μ) hs).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top μ _)]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => williams_scaled_pareto_tail ν γ x (A ω) hν hγ hx
  change |(∫ ω, F ω ∂P)-x^(-p)*(∫ ω, A ω^p ∂P)| ≤ _
  rw [← integral_const_mul]
  simp_rw [← heq _ (hA0 _) p]
  rw [← integral_sub ((integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by
    apply Measurable.ite (measurableSet_le hA measurable_const) measurable_const
    exact Measurable.ite (measurableSet_le hA measurable_const)
      ((hA.div_const x).pow_const p) measurable_const))
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hFb ω).1]; exact (hFb ω).2)) (by simpa [heq _ (hA0 _) p] using hAp.const_mul (x^(-p)))]
  have hg : Integrable (fun ω => (A ω/x)^r) P := by
    simpa [heq _ (hA0 _) r] using hAr.const_mul (x^(-r))
  have hb := norm_integral_le_of_norm_le hg (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact pareto_scalar_error_le _ x p r (hA0 ω) hx hp hpr)
  simp only [Real.norm_eq_abs] at hb
  simpa [heq _ (hA0 _) r, integral_const_mul] using hb

/-! Higher moments control the excluded and perturbation events in the one-insertion tail
estimate. -/

/-! Event comparison for the maximum-dependent retained amplitude in the one-insertion tail
estimate. -/

/-! Quantitative scalar tail estimate before choosing the logarithmic cut level. -/

theorem truncated_williams_tail_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ × Ω → ℝ) (J Jc : Ω → ℝ)
    (hJ : Measurable J) (hJc : Measurable Jc)
    (hJ0 : ∀ ω, 0 ≤ J ω) (hJc0 : ∀ ω, 0 ≤ Jc ω)
    (ν γ x c r D : ℝ) (hν : 0 < ν) (hγ : 0 < γ) (hx : 0 < x) (hD : 0 ≤ D)
    (hpr : 2*ν/γ ≤ r)
    (hJp : Integrable (J ·^(2*ν/γ)) P)
    (hJcp : Integrable (Jc ·^(2*ν/γ)) P)
    (hJr : Integrable (J ·^r) P)
    (hJcr : Integrable (fun ω => Jc ω^r) P)
    (hupper : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, A q ≤ J q.2)
    (hlower : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P, c ≤ q.1 → Jc q.2 ≤ A q)
    (hgap : (∫ ω, J ω^(2*ν/γ) ∂P)-(∫ ω, Jc ω^(2*ν/γ) ∂P) ≤ D*Real.exp (-γ*c)) :
    |(((brownianMaximumReferenceLaw ν).prod P) {q | x < A q*Real.exp (γ*q.1)}).toReal -
        x^(-(2*ν/γ))*(∫ ω, J ω^(2*ν/γ) ∂P)| ≤
      x^(-(2*ν/γ))*(D*Real.exp (-γ*c)) +
        x^(-r)*((∫ ω, J ω^r ∂P)+(∫ ω, Jc ω^r ∂P)) +
          (x*Real.exp (-γ*c))^(-r)*(∫ ω, Jc ω^r ∂P) := by
  have power_tail_le_moment (r b : ℝ) (hr : 0 < r) (hb : 0 < b) (hAi : Integrable (Jc ·^r) P) :
      (P {ω | b < Jc ω}).toReal ≤ b^(-r) * ∫ ω, Jc ω^r ∂P := by
    have hbpow := Real.rpow_pos_of_pos hb r
    have hle : (P {ω | b < Jc ω}).toReal ≤ (∫ ω, Jc ω^r ∂P)/(b^r) := by
      apply (le_div_iff₀ hbpow).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono (by
        intro ω hω
        exact Real.rpow_le_rpow hb.le hω.le hr.le) (measure_ne_top _ _)) hbpow.le).trans (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω => Real.rpow_nonneg (hJc0 ω) r) hAi (b^r))
    exact hle.trans_eq (by
      rw [Real.rpow_neg hb.le]
      ring)
  let μ := brownianMaximumReferenceLaw ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hp : 0 < 2*ν/γ := by positivity
  have hr : 0 < r := hp.trans_le hpr
  /- The retained amplitude is bounded above by the full one and, above the cut level,
bounded below by the fixed-cut amplitude. The excluded event is a marginal amplitude tail. -/
  have hs :
      (μ.prod P).real {q | x < A q*Real.exp (γ*q.1)} ≤
          (μ.prod P).real {q | x < J q.2*Real.exp (γ*q.1)} ∧
        (μ.prod P).real {q | x < Jc q.2*Real.exp (γ*q.1)} -
          P.real {ω | x*Real.exp (-γ*c) < Jc ω} ≤
            (μ.prod P).real {q | x < A q*Real.exp (γ*q.1)} := by
    constructor
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hupper] with q hq
      intro he
      exact he.trans_le (mul_le_mul_of_nonneg_right hq (Real.exp_nonneg _))
    · let E := {q : ℝ × Ω | x < A q*Real.exp (γ*q.1)}
      let Ec := {q : ℝ × Ω | x < Jc q.2*Real.exp (γ*q.1)}
      let T := {ω | x*Real.exp (-γ*c) < Jc ω}
      have hinc : Ec ≤ᵐ[μ.prod P] E ∪ (univ ×ˢ T) := by
        filter_upwards [hlower] with q hq
        intro he
        by_cases hc : c ≤ q.1
        · exact Or.inl (he.trans_le (mul_le_mul_of_nonneg_right (hq hc) (Real.exp_nonneg _)))
        · have hh := mul_lt_mul_of_pos_right (he.trans_le
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (lt_of_not_ge hc).le hγ.le)) (hJc0 q.2))) (Real.exp_pos (-γ*c))
          rw [mul_assoc, ← Real.exp_add] at hh
          conv at hh => rhs; rhs; rhs; ring
          rw [Real.exp_zero, mul_one] at hh
          grind
      have hprob : (μ.prod P).real Ec ≤ (μ.prod P).real (E ∪ (univ ×ˢ T)) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)
      have hu := measureReal_union_le (μ := μ.prod P) E (univ ×ˢ T)
      have ht : (μ.prod P).real (univ ×ˢ T) = P.real T := by
        simp
      linarith
  have hu := williams_pareto_tail_error P J hJ hJ0 ν γ x r hν hγ hx hpr hJp hJr
  have hl := williams_pareto_tail_error P Jc hJc hJc0 ν γ x r hν hγ hx hpr hJcp hJcr
  have he := power_tail_le_moment r (x*Real.exp (-γ*c)) hr
    (mul_pos hx (Real.exp_pos _)) hJcr
  have hd := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hx.le (-(2*ν/γ)))
  have hJi : 0 ≤ ∫ ω, J ω^r ∂P := integral_nonneg (fun ω => Real.rpow_nonneg (hJ0 ω) r)
  have hJci : 0 ≤ ∫ ω, Jc ω^r ∂P := integral_nonneg (fun ω => Real.rpow_nonneg (hJc0 ω) r)
  have hXr : 0 ≤ x^(-r) := Real.rpow_nonneg hx.le _
  have hXc : 0 ≤ (x*Real.exp (-γ*c))^(-r) := Real.rpow_nonneg (by positivity) _
  have hXd : 0 ≤ x^(-(2*ν/γ))*(D*Real.exp (-γ*c)) := by positivity
  have h1 := (abs_le.mp hu).2
  have h2 := (abs_le.mp hl).1
  apply abs_le.mpr
  constructor
  · have hlower' := hs.2
    unfold MeasureTheory.Measure.real at hlower'
    nlinarith only [hlower',h2,he,hd,hXr,hJi]
  · have hupper' := hs.1
    unfold MeasureTheory.Measure.real at hupper'
    nlinarith only [hupper',h1,hXd,hXr,hJci,hXc]

end DOZZ.Proofs
