/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.DOZZAlgebra.FormulaShiftBinv
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Moments of the two-sided reflection mass

With Hölder exponent `5/4` the block envelopes are summable: polynomially, uniformly for
`0 ≤ ν ≤ ν₀`, giving a uniform subunit moment, and exponentially at positive drift, giving every
moment below `4/γ²` uniformly on compact parameter ranges ([KRV, §12.3]). On the transplanted
ordered coupling the small-power moments tend to one at zero drift, given a.s. nonvanishing of the
lateral measure, and the initial unit block has inverse moments given the lateral inverse unit
moments.
-/

/-- The reciprocal power `n^{-3/2}` is at most `2^{3/2} (n+1)^{-3/2}` for `n ≥ 1`. -/
theorem nat_rpow_neg_three_halves_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_neg hn0.le, Real.rpow_neg (by linarith)]
  have hpos1 : 0 < ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hmono : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hn0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  rw [← div_eq_mul_inv, le_div_iff₀ hpos1, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
  linarith

/-- One-time exponential moments of a conditioned entrance law along integer times, in the shifted
polynomial form `K (n+1)^{-3/2}` valid also at `n = 0`. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_succ (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ν : ℝ, ∀ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν Q →
      ∀ n : ℕ, (∫⁻ p, ENNReal.ofReal (Real.exp (a * p n)) ∂Q) ≤
        ENNReal.ofReal (K * (n + 1) ^ (-(3 / 2 : ℝ))) := by
  set K₀ : ℝ := Real.sqrt (2 / Real.pi) * (2 / a ^ 3) with hK₀
  refine ⟨max 1 (2 ^ (3 / 2 : ℝ) * K₀), le_max_left _ _, ?_⟩
  intro ν Q hQ n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (isNegativeConditionedBrownianLaw_exp_eval_le_one ha.le hQ _).trans ?_
    simp
  · refine (isNegativeConditionedBrownianLaw_exp_eval_le ha hQ _ (by exact_mod_cast hn)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_left (nat_rpow_neg_three_halves_le n hn) (by positivity)) ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
    ring

/-- Polynomial block envelopes for conditioned entrance laws with bounded drift. -/
theorem negativeConditioned_blockEnvelope_le_poly (θ r ν₀ : ℝ) (hθ : 0 < θ) (hr : 1 < r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ Q : Measure BrownianPath,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
        (∫⁻ p, positiveBlockEnvelope θ n p ∂Q) ≤
          ENNReal.ofReal (K * (n + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) * C ^ ((r - 1) / r) := by
  have hr0 := lt_trans zero_lt_one hr
  have hr1 := sub_pos.mpr hr
  obtain ⟨K, hK, hKbound⟩ := isNegativeConditionedBrownianLaw_exp_eval_le_succ (r * θ)
    (mul_pos hr0 hθ)
  obtain ⟨C, hC, hCbound⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * θ) ν₀ (mul_nonneg (div_nonneg hr0.le hr1.le) hθ.le)
  refine ⟨K, hK, C, hC, ?_⟩
  intro ν hν Q hQ n
  refine (positiveBlockEnvelope_lintegral_le Q θ r hθ.le hr n).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hKbound ν Q hQ n) (one_div_nonneg.mpr hr0.le))
    (ENNReal.rpow_le_rpow (hCbound ν hν Q hQ n) (div_nonneg hr1.le hr0.le))

/-- Exponential block envelopes for conditioned entrance laws with drift in a compact range
bounded away from zero. -/
theorem negativeConditioned_blockEnvelope_le_exp (θ r ν₁ ν₂ : ℝ) (hθ : 0 < θ) (hr : 1 < r)
    (hν₁ : 0 < ν₁) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ →
      ∀ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
        (∫⁻ p, positiveBlockEnvelope θ n p ∂Q) ≤
          ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r) := by
  have hr0 := lt_trans zero_lt_one hr
  have hr1 := sub_pos.mpr hr
  obtain ⟨K, c, hK, hc, hKbound⟩ :=
    isNegativeConditionedBrownianLaw_exp_eval_le_exp (ν₂ := ν₂) hν₁ (mul_pos hr0 hθ)
  obtain ⟨C, hC, hCbound⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * θ) ν₂ (mul_nonneg (div_nonneg hr0.le hr1.le) hθ.le)
  refine ⟨K, c, hK, hc, C, hC, ?_⟩
  intro ν hν₁ν hνν₂ Q hQ n
  refine (positiveBlockEnvelope_lintegral_le Q θ r hθ.le hr n).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (hKbound ν hν₁ν hνν₂ Q hQ n)
      (one_div_nonneg.mpr hr0.le))
    (ENNReal.rpow_le_rpow (hCbound ν hνν₂ Q hQ n) (div_nonneg hr1.le hr0.le))

/-- Shifted polynomial envelopes of order `s > 1` are summable in the extended reals. -/
theorem ennreal_tsum_ofReal_succ_rpow_lt_top (K s : ℝ) (hs : 1 < s) :
    ∑' n : ℕ, ENNReal.ofReal (K * (n + 1) ^ (-s)) < ⊤ := by
  have hsum : Summable (fun n : ℕ => K * (n + 1) ^ (-s)) := by
    refine (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)).mul_left K).congr fun n => ?_
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_neg (by positivity)]
  exact hsum.tsum_ofReal_lt_top

/-- Roots of exponential envelopes are summable. -/
theorem ennreal_tsum_exp_envelope_lt_top (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (C : ℝ≥0∞) (hC : C < ⊤) {r e : ℝ} (hr : 0 < r) (he : 0 ≤ e) :
    ∑' n : ℕ, ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ e < ⊤ := by
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg he hC.ne)
  have heq : ∀ n : ℕ, ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) =
      ENNReal.ofReal (K ^ (1 / r) * Real.exp (-(c / r)) ^ n) := by
    intro n
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (Real.exp_pos _).le)
      (one_div_nonneg.mpr hr.le), Real.mul_rpow hK (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_nat_mul]
    congr 3
    ring
  simp_rw [heq]
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by
    have : 0 < c / r := div_pos hc hr
    linarith))).mul_left _).tsum_ofReal_lt_top

/-- Roots of Hölder exponential envelopes are again exponential envelopes. -/
theorem exp_envelope_rpow_eq (K c r e q : ℝ) (C : ℝ≥0∞) (hr : 0 < r) (hq : 0 < q) (n : ℕ) :
    (ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ e) ^ (1 / q) =
      ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / (r * q)) * C ^ (e / q) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  ring

/-- The pushed-forward envelope expectation of a path coordinate. -/
theorem lintegral_positiveBlockEnvelope_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : ℝ) (n : ℝ≥0) (X : Ω → BrownianPath) (hX : AEMeasurable X P) :
    (∫⁻ ω, positiveBlockEnvelope θ n (X ω) ∂P) = ∫⁻ p, positiveBlockEnvelope θ n p ∂P.map X :=
  (lintegral_map' (measurable_positiveBlockEnvelope θ n).aemeasurable hX).symm

/-- A lateral measure has uniformly bounded closed unit-window moments at every nonnegative
subcritical order. -/
theorem lateralGMC_Icc_unit_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (a : ℝ) :
    (∫⁻ ω, Z ω (Icc a (a + 1)) ^ q ∂P) ≤ ∫⁻ ω, Z ω (Ioc 0 1) ^ q ∂P := by
  rw [lateralGMC_Icc_moment_eq_Ioc P γ Z hZ a (a + 1) q (by linarith)]
  have h := lateralGMC_interval_moment_translation_eq P γ Z hZ 0 1 q a
  grind

/-- At a fixed positive drift, every positive moment below `4/γ²` of the two-sided
reflection mass is finite. -/
theorem twoSidedReflectionMass_rpow_lintegral_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν q : ℝ) (hγ : 0 < γ) (hν : 0 < ν)
    (hq0 : 0 < q) (hq : q < 4 / γ ^ 2)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun B Z P) :
    (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) < ⊤ := by
  set r : ℝ := 5 / 4 with hr
  have hr0 : 0 < r := by positivity
  have he : 0 ≤ (r - 1) / r := by positivity
  obtain ⟨K, c, hK, hc, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_exp (q * γ) r ν ν (mul_pos hq0 hγ) (by norm_num) hν
  let g : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
  let L := ∫⁻ ω, Z ω (Ioc 0 1) ^ q ∂P
  have hS : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq0 (lateralGMC_interval_nonnegative_moment_finite P γ Z hZ 0 1 q hq0.le hq) (fun _ => ?_) (fun _ => ?_)
    · exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC hr0 he
    · simp_rw [g, exp_envelope_rpow_eq K c r ((r - 1) / r) q C hr0 hq0]
      exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC (mul_pos hr0 hq0)
        (div_nonneg he hq0.le)
  have hbound := twoSidedReflectionMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 B Z
    (aemeasurable_of_twoSidedConditioned hB) hZ.2.2.2.1 hZ.2.2.2.2.1
    (lateralGMC_singleton_ae P γ Z hZ 0) hInd L
    (lateralGMC_Icc_unit_moment_le P γ q Z hZ) g (by
      intro n
      exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.1.1 ▸ henv ν le_rfl le_rfl _ hB.1.2 n) (by
      intro n
      exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.2.1.1 ▸ henv ν le_rfl le_rfl _ hB.2.1.2 n)
  refine lt_of_le_of_lt hbound (ENNReal.mul_lt_top ?_ (ENNReal.add_lt_top.mpr ⟨hS, hS⟩))
  finiteness

/-- One subunit moment of the two-sided reflection mass is bounded uniformly over all drifts
`ν ≤ ν₀`. The lateral measure enters only through measurability, local finiteness, a null origin
and a uniform bound for its closed unit-window moments. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_zeroDrift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₀ q : ℝ) (hγ : 0 < γ)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (Z : Ω → Measure ℝ) (hZm : AEMeasurable Z P)
    (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) (hZ0 : ∀ᵐ ω ∂P, Z ω {0} = 0)
    (L : ℝ≥0∞) (hL : L < ⊤) (hLb : ∀ a : ℝ, (∫⁻ ω, Z ω (Icc a (a + 1)) ^ q ∂P) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ B : Ω → BrownianPath × BrownianPath,
      IsTwoSidedConditionedBrownianProcess P B ν → IndepFun B Z P →
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) ≤ C := by
  set r : ℝ := 5 / 4 with hr
  obtain ⟨K, hK, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_poly (q * γ) r ν₀ (mul_pos hq0 hγ) (by norm_num)
  let g : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (K * (n + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) * C ^ ((r - 1) / r)
  have hS : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq0 hL (fun _ => ?_) (fun h => absurd hq1 (not_le.mpr h))
    /- Roots of shifted polynomial envelopes, the form produced by Hölder. -/
    have hK : 0 ≤ K := by linarith
    have hr : 0 < r := by positivity
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne)
    have heq : ∀ n : ℕ, ENNReal.ofReal (K * (n + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) =
        ENNReal.ofReal (K ^ (1 / r) * (n + 1) ^ (-(3 / 2 * (1 / r)))) := by
      intro n
      have hn : (0 : ℝ) ≤ n + 1 := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (Real.rpow_nonneg hn _))
        (one_div_nonneg.mpr hr.le), Real.mul_rpow hK (Real.rpow_nonneg hn _),
        ← Real.rpow_mul hn]
      ring_nf
    simp_rw [heq]
    exact ennreal_tsum_ofReal_succ_rpow_lt_top _ _ (by norm_num)
  refine ⟨3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨hS, hS⟩), ?_⟩
  intro ν hν B hB hInd
  exact twoSidedReflectionMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 B Z
    (aemeasurable_of_twoSidedConditioned hB) hZm hZfin hZ0 hInd L hLb g (by
      intro n
      exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.1.1 ▸ henv ν hν _ hB.1.2 n) (by
      intro n
      exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.2.1.1 ▸ henv ν hν _ hB.2.1.2 n)

/-- Half-line moments at the top order of a compact range, uniformly over a compact range of
positive drifts, for an arbitrary measure whose closed unit-window moments are bounded. -/
theorem positiveLateralMass_rpow_lintegral_le_compact_drift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₁ ν₂ q : ℝ) (hγ : 0 < γ)
    (hν₁ : 0 < ν₁) (hq0 : 0 < q) (Z : Ω → Measure ℝ) (hZm : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤)
    (L : ℝ≥0∞) (hL : L < ⊤) (hLb : ∀ n : ℕ, (∫⁻ ω, Z ω (Ioc n (n + 1)) ^ q ∂P) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ X : Ω → BrownianPath,
      IsNegativeConditionedBrownianProcess P X ν → IndepFun X Z P →
        (∫⁻ ω, (positiveLateralMass γ (X ω) (Z ω)) ^ q ∂P) ≤ C := by
  set r : ℝ := 5 / 4 with hr
  have hr0 : 0 < r := by positivity
  have he : 0 ≤ (r - 1) / r := by positivity
  obtain ⟨K, c, hK, hc, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_exp (q * γ) r ν₁ ν₂ (mul_pos hq0 hγ) (by norm_num) hν₁
  let g : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
  refine ⟨halfLineBlockBound q L g, ?_, ?_⟩
  · refine halfLineBlockBound_lt_top hq0 hL (fun _ => ?_) (fun _ => ?_)
    · exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC hr0 he
    · simp_rw [g, exp_envelope_rpow_eq K c r ((r - 1) / r) q C hr0 hq0]
      exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC (mul_pos hr0 hq0)
        (div_nonneg he hq0.le)
  intro ν hν₁ν hνν₂ X hX hInd
  apply positiveLateralMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 X Z hX.1 hZm hfin hInd
    L hLb g
  intro n
  exact lintegral_positiveBlockEnvelope_comp P _ _ _ hX.1 ▸ henv ν hν₁ν hνν₂ _ hX.2 n

/-- Two-sided reflection moments of every order in `[0, q]`, uniformly over a compact range of
positive drifts, for a lateral measure with `q < 4/γ²`. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_compact
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₁ ν₂ q : ℝ) (hγ : 0 < γ)
    (hν₁ : 0 < ν₁) (hq0 : 0 < q) (hq : q < 4 / γ ^ 2)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ s : ℝ, 0 ≤ s → s ≤ q →
      ∀ B : Ω → BrownianPath × BrownianPath, IsTwoSidedConditionedBrownianProcess P B ν →
        IndepFun B Z P → (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) s ∂P) ≤ C := by
  have hP := hZ.2.2.1
  set r : ℝ := 5 / 4 with hr
  have hr0 : 0 < r := by positivity
  have he : 0 ≤ (r - 1) / r := by positivity
  obtain ⟨K, c, hK, hc, C, hC, henv⟩ :=
    negativeConditioned_blockEnvelope_le_exp (q * γ) r ν₁ ν₂ (mul_pos hq0 hγ) (by norm_num) hν₁
  let g : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
  let L := ∫⁻ ω, Z ω (Ioc 0 1) ^ q ∂P
  have hS : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq0 (lateralGMC_interval_nonnegative_moment_finite P γ Z hZ 0 1 q hq0.le hq) (fun _ => ?_) (fun _ => ?_)
    · exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC hr0 he
    · simp_rw [g, exp_envelope_rpow_eq K c r ((r - 1) / r) q C hr0 hq0]
      exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC (mul_pos hr0 hq0)
        (div_nonneg he hq0.le)
  let Ctop : ℝ≥0∞ := 3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g)
  refine ⟨1 + Ctop, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num))
    (ENNReal.add_lt_top.mpr ⟨hS, hS⟩)⟩, ?_⟩
  intro ν hν₁ν hνν₂ s hs0 hsq B hB hInd
  refine le_trans (lintegral_mono fun ω => ennreal_rpow_le_one_add_rpow _ hs0 hsq) ?_
  refine le_of_eq_of_le ?_ (add_le_add le_rfl (by
    apply twoSidedReflectionMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 B Z
      (aemeasurable_of_twoSidedConditioned hB) hZ.2.2.2.1 hZ.2.2.2.2.1
      (lateralGMC_singleton_ae P γ Z hZ 0) hInd L
      (lateralGMC_Icc_unit_moment_le P γ q Z hZ) g
    · intro n
      exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.1.1 ▸ henv ν hν₁ν hνν₂ _ hB.1.2 n
    · intro n
      exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.2.1.1 ▸ henv ν hν₁ν hνν₂ _ hB.2.1.2 n))
  simp

/-- A lateral measure has closed unit-window moments of order at most one bounded by the
corresponding power of its intensity. -/
theorem lateralGMC_Icc_unit_moment_le_intensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℝ) :
    (∫⁻ ω, Z ω (Icc a (a + 1)) ^ q ∂P) ≤ ENNReal.ofReal (2 * Real.pi) ^ q := by
  refine (lintegral_rpow_le_mean_rpow P hZ.2.2.1 _ ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1) q hq0 hq1).trans ?_
  apply ENNReal.rpow_le_rpow _ hq0
  have he : (∫⁻ ω, Z ω (Icc a (a + 1)) ∂P) = ∫⁻ ω, Z ω (Ioc a (a + 1)) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [lateralGMC_Icc_eq_Ioc_ae P γ Z hZ a (a + 1) (by linarith)] with ω hω
    exact hω
  simp [he, hZ.2.2.2.2.2.2.2.1 a (a + 1) (by linarith)]

/-- Facts about the lateral measure on the product carrier, read off from the second
coordinate. -/
theorem lateral_prod_snd_facts {Ωc Ω : Type*} [MeasurableSpace Ωc] [MeasurableSpace Ω]
    (Pc : Measure Ωc) [IsProbabilityMeasure Pc] (P : Measure Ω) (γ q : ℝ)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    AEMeasurable (fun ω : Ωc × Ω => Z ω.2) (Pc.prod P) ∧
      (∀ᵐ ω ∂(Pc.prod P), ∀ a b : ℝ, Z ω.2 (Icc a b) < ⊤) ∧
      (∀ᵐ ω ∂(Pc.prod P), Z ω.2 {0} = 0) ∧
      ∀ a : ℝ, (∫⁻ ω, (Z ω.2 (Icc a (a + 1))) ^ q ∂(Pc.prod P)) ≤
        ENNReal.ofReal (2 * Real.pi) ^ q := by
  have hP : IsProbabilityMeasure P := hZ.2.2.1
  have hsnd := (measurePreserving_snd (μ := Pc) (ν := P))
  refine ⟨hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving,
    hsnd.quasiMeasurePreserving.ae (p := fun x => ∀ a b : ℝ, Z x (Icc a b) < ⊤)
      hZ.2.2.2.2.1,
    hsnd.quasiMeasurePreserving.ae (p := fun x => Z x {0} = 0)
      (lateralGMC_singleton_ae P γ Z hZ 0), fun a => ?_⟩
  have hm : AEMeasurable (fun x => Z x (Icc a (a + 1)) ^ q) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1)
  have he : (∫⁻ ω, (Z ω.2 (Icc a (a + 1))) ^ q ∂(Pc.prod P)) =
      ∫⁻ x, (Z x (Icc a (a + 1))) ^ q ∂P := by
    rw [← hsnd.map_eq] at hm
    rw [← lintegral_map' hm measurable_snd.aemeasurable, hsnd.map_eq]
  exact he ▸ lateralGMC_Icc_unit_moment_le_intensity P γ q Z hZ hq0 hq1 a

/-- Independence is preserved by precomposition with a measure-preserving map. -/
theorem indepFun_comp_measurePreserving {Ω Ω' β β' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace β'] {μ : Measure Ω}
    {ν : Measure Ω'} {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ) {f : Ω → β} {g : Ω → β'}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (h : IndepFun f g μ) :
    IndepFun (fun x => f (φ x)) (fun x => g (φ x)) ν := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hfs := hf.nullMeasurableSet_preimage hs
  have hgt := hg.nullMeasurableSet_preimage ht
  have h1 := hφ.measure_preimage (hfs.inter hgt)
  simp only [Set.preimage_inter] at h1
  change ν (φ ⁻¹' (f ⁻¹' s) ∩ φ ⁻¹' (g ⁻¹' t)) =
    ν (φ ⁻¹' (f ⁻¹' s)) * ν (φ ⁻¹' (g ⁻¹' t))
  rw [h1, hφ.measure_preimage hfs, hφ.measure_preimage hgt]
  exact h s t hs ht

/-- Small-power reflection moments tend to one at the zero-drift endpoint, for any exponent
`e(ν) ↓ 0`, on the given probability space. The drift laws and independence are required only for
`0 < ν < ν₁`; the lateral measure must be almost surely nonzero. -/
theorem twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₁ : ℝ) (hγ : 0 < γ) (hν₁ : 0 < ν₁)
    (Z : Ω → Measure ℝ) (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → ν < ν₁ → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z) (hInd : ∀ ν : ℝ, 0 < ν → ν < ν₁ → IndepFun (B ν) Z P)
    (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0)
    (e : ℝ → ℝ) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (he0 : ∀ ν : ℝ, 0 < ν → 0 ≤ e ν) :
    Tendsto (fun ν =>
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (e ν) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have hP := hZ.2.2.1
  obtain ⟨Ωc, _, Pc, Bc, hPc, hcoup⟩ := twoSidedConditionedBrownian_orderedCoupling_exists
  have hfacts := lateral_prod_snd_facts Pc P γ (1 / 2) Z hZ (by norm_num) (by norm_num)
  -- one subunit moment of the coupled zero-drift mass on the product carrier
  obtain ⟨C, hC, hCbound⟩ := twoSidedReflectionMass_rpow_lintegral_le_zeroDrift _ γ 0
    _ hγ (by norm_num) (by norm_num) _ hfacts.1 hfacts.2.1
    hfacts.2.2.1 _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    hfacts.2.2.2
  have hBc0 : IsTwoSidedConditionedBrownianProcess (Pc.prod P) (fun ω : Ωc × Ω => Bc 0 ω.1) 0 := by
    have h := hcoup.1 0 le_rfl
    have hfst := (measurePreserving_fst (μ := Pc) (ν := P))
    have hlaw (X : Ωc → BrownianPath) (hX : AEMeasurable X Pc) :
        (Pc.prod P).map (fun ω : Ωc × Ω => X ω.1) = Pc.map X := by
      have h' := AEMeasurable.map_map_of_aemeasurable
        (by simpa using hX) measurable_fst.aemeasurable (μ := Pc.prod P) (g := X)
      rw [hfst.map_eq] at h'
      exact h'.symm
    refine ⟨⟨h.1.1.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, ?_⟩,
      ⟨h.2.1.1.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, ?_⟩, ?_⟩
    · rw [hlaw _ h.1.1]
      exact h.1.2
    · rw [hlaw _ h.2.1.1]
      exact h.2.1.2
    · exact indepFun_comp_measurePreserving hfst h.1.1 h.2.1.1 h.2.2
  have hmom := lt_of_le_of_lt (hCbound 0 le_rfl _ hBc0 (indepFun_prod₀ (aemeasurable_of_twoSidedConditioned (hcoup.1 0 le_rfl)) hZ.2.2.2.1)) hC
  -- dominated convergence on the coupling, then transfer back for small positive drift
  have heq : ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (fun ω : Ωc × Ω => Bc ν ω.1)
        (fun ω => Z ω.2) ω) (e ν) ∂(Pc.prod P)) =
      ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (e ν) ∂P := by
    filter_upwards [Ioo_mem_nhdsGT hν₁] with ν hν
    exact (twoSidedReflectionMass_rpow_lintegral_eq_prod_carrier P Pc γ ν (e ν) (B ν) Z
      (Bc ν) (hB ν hν.1 hν.2) hZ (hInd ν hν.1 hν.2) (hcoup.1 ν hν.1.le)).symm
  exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ((coupling_zeroDrift_rpow_tendsto_one Pc Bc hcoup P γ hγ Z hZ hZpos (1 / 2)
    (by norm_num) hmom e he he0).congr' heq)

/-- The initial positive unit block of the reflection mass, as written in the statement
`DOZZ.conditionedMass_zeroDrift_uniform_moments`. -/
def initialUnitBlockMass (γ : ℝ) (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal
    (if h : 0 ≤ t ∧ t ≤ 1 then Real.exp (γ * p ⟨t, h.1⟩) else 0) ∂μ

/-- The initial block is at least the oscillation-attenuated lateral unit mass. -/
theorem initialUnitBlockMass_ge (γ : ℝ) (hγ : 0 ≤ γ) (p : BrownianPath) (μ : Measure ℝ) :
    ENNReal.ofReal (Real.exp (γ * (p 0 - brownianUnitNorm (brownianShiftPath 0 p)))) *
        μ (Icc 0 1) ≤ initialUnitBlockMass γ p μ := by
  unfold initialUnitBlockMass
  rw [← lintegral_indicator_const measurableSet_Icc]
  apply lintegral_mono
  intro t
  beta_reduce
  by_cases ht : t ∈ Icc 0 1
  · rw [indicator_of_mem ht]
    have h := ht
    simp only [h.1, h.2, and_self, dite_true]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hγ
    let s : ℝ≥0 := ⟨t, h.1⟩
    have hn := ((brownianShiftPath 0 p).restrict (Icc 0 1)).norm_coe_le_norm
      ⟨s, ⟨bot_le, (h.2)⟩⟩
    change |p (0 + s) - p 0| ≤ brownianUnitNorm _ at hn
    rw [zero_add] at hn
    grind
  · rw [indicator_of_notMem ht]
    exact zero_le

/-- The initial block is measurable along an a.e.-measurable path and lateral measure that is
a.s. finite on bounded intervals. -/
theorem initialUnitBlockMass_aemeasurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (X : Ω → BrownianPath) (Z : Ω → Measure ℝ) (hX : AEMeasurable X P)
    (hZ : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    AEMeasurable (fun ω => initialUnitBlockMass γ (X ω) (Z ω)) P := by
  let I : Set ℝ := Icc 0 1
  let f : BrownianPath × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (if 0 ≤ z.2 ∧ z.2 ≤ 1 then Real.exp (γ * z.1 (Real.toNNReal z.2)) else 0)
  have hf : Measurable f := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.ite
    · measurability
    · fun_prop
    · exact measurable_const
  have hk := measurable_lintegral_finiteMeasure_parameter hf
  have hr :=
    measurable_finiteRestrictionOnSet I measurableSet_Icc
  apply (hk.comp_aemeasurable (hX.prodMk (hr.comp_aemeasurable hZ))).congr
  filter_upwards [hfin] with ω hω
  have hI : Z ω I < ⊤ := hω 0 1
  simp [finiteRestrictionOnSet, hI]
  rw [initialUnitBlockMass, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht]
    have h : 0 ≤ t ∧ t ≤ 1 := ht
    simp only [f, h.1, h.2, and_self, ite_true, dite_true, Real.toNNReal_of_nonneg]
    rfl
  · rw [indicator_of_notMem ht]
    have h : ¬ (0 ≤ t ∧ t ≤ 1) := ht
    simp [h]

/-- Inverse moments of the initial block, uniformly over bounded drifts, from the lateral inverse
unit moment. -/
theorem initialUnitBlockMass_inverse_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ ν₀ v : ℝ) (hγ : 0 < γ) (hv : 0 < v) (Z : Ω → Measure ℝ) (hZm : AEMeasurable Z P)
    (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ X : Ω → BrownianPath,
      IsNegativeConditionedBrownianProcess P X ν → IndepFun X Z P →
        (∫⁻ ω, ENNReal.rpow (initialUnitBlockMass γ (X ω) (Z ω)) (-v) ∂P) ≤
          C * ∫⁻ ω, Z ω (Icc 0 1) ^ (-v) ∂P := by
  obtain ⟨C, hC, hCbound⟩ :=
    isNegativeConditionedBrownianLaw_unitIncrement_exp_le (v * γ) ν₀ (mul_pos hv hγ).le
  refine ⟨C, hC, ?_⟩
  intro ν hν X hX hInd
  let f : BrownianPath → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (v * γ * brownianUnitNorm (brownianShiftPath 0 p)))
  let g : Measure ℝ → ℝ≥0∞ := fun μ => μ (Icc 0 1) ^ (-v)
  have hshift : Continuous (brownianShiftPath 0) :=
    continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_brownianUnitNorm.comp hshift).measurable))
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Icc)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hX.1) (hg.comp_aemeasurable hZm) (hInd.comp hf hg)
  trans ∫⁻ ω, f (X ω) * g (Z ω) ∂P
  · apply lintegral_mono_ae
    filter_upwards [(ae_of_ae_map hX.1 hX.2.2.2.1), hZfin] with ω h0 hω
    have hlow := initialUnitBlockMass_ge γ hγ.le (X ω) (Z ω)
    rw [h0, zero_sub] at hlow
    have h := ennreal_rpow_antitone_nonpos _ _ (-v) hlow (by linarith)
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hω 0 1).ne, ennreal_exp_rpow] at h
    conv at h => rhs; lhs; rhs; rhs; equals v * γ * brownianUnitNorm (brownianShiftPath 0 (X ω)) =>
      ring
    exact h
  exact le_of_eq_of_le hprod (mul_le_mul_left ((lintegral_map' hf.aemeasurable hX.1).symm ▸ hCbound ν hν _ hX.2 0) _)

/-!
# Positivity and finiteness of the unit-volume reflection moment

On the physical interval the reflection exponent `p_α = 2(Q-α)/γ` lies in `(0, 4/γ²)` and the
drift `Q-α` is positive. The block-envelope estimate makes the defining moment finite, and the
exact lateral intensity makes it strictly positive ([KRV, Lemma 3.3], [KRV, §12.3]).
-/

/-- On the physical interval, the defining reflection moment is strictly positive and finite.
The exponent is below the lateral-chaos threshold because `α > γ/2`. -/
theorem reflectionBarR_positive_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hα : γ / 2 < α ∧ α < Q γ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z) :
    0 < reflectionBarR P γ α B Z ∧
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω)
        (reflectionExponent γ α) ∂P) < ⊤ := by
  have hrange := reflectionExponent_in_subcritical_range γ α hγ hα
  exact reflectionBarR_pos_of_reflectionData_of_moment_finite P γ α hγ hγ2 hα B Z hData
    (twoSidedReflectionMass_rpow_lintegral_lt_top P γ (Q γ - α) (reflectionExponent γ α) hγ
      hrange.1 hrange.2.1 hrange.2.2 B Z hData.1 hData.2.1 hData.2.2)

/-!
# Witness independence of the reflection coefficients

Reflection data fix the joint law of the two conditioned paths and the lateral measure: the
conditioned path law by FDD uniqueness, the lateral law by `isLateralGMCOf_map_eq`, and the
product structure by independence. The unit-volume moment is a function of that joint law, and
the full coefficient is a scalar function of the moment.
-/

/-- The reflection moment does not depend on the probability space or chosen reflection data.
Its law is pinned by the conditioned entrance law, lateral-law uniqueness, and independence. -/
theorem reflectionBarR_eq_of_isReflectionData
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (γ α : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (B' : Ω' → BrownianPath × BrownianPath) (Z' : Ω' → Measure ℝ)
    (hData : IsReflectionData P γ α B Z) (hData' : IsReflectionData P' γ α B' Z') :
    reflectionBarR P γ α B Z = reflectionBarR P' γ α B' Z' := by
  /- Reflection moments agree as soon as the lateral marginal law is unique across the two
  reflection-data realizations. -/
  exact reflectionBarR_eq_of_joint_input_law_of_reflectionData P P' γ α B Z B' Z'
    hData hData' (reflection_jointInputLaw_eq_of_lateralLaw_eq
      P P' γ α B Z B' Z' hData hData' (isLateralGMCOf_map_eq P P' γ Z Z' hData.2.1 hData'.2.1))

/-- Well-definedness of the full coefficient follows from that of its reflection moment. -/
theorem reflectionR_eq_of_isReflectionData
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (γ μ α : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (B' : Ω' → BrownianPath × BrownianPath) (Z' : Ω' → Measure ℝ)
    (hData : IsReflectionData P γ α B Z) (hData' : IsReflectionData P' γ α B' Z') :
    reflectionR P γ μ α B Z = reflectionR P' γ μ α B' Z' := by
  /- Equality of the unit-volume reflection moments implies equality of the full coefficients. -/
  simp [DOZZ.reflectionR, (reflectionBarR_eq_of_isReflectionData P P' γ α B Z B' Z' hData hData')]

/-!
# Analytic inputs for the identification `R = R^DOZZ`

Germ statements `=ᶠ[𝓝[≠] z]` are used throughout, so no value of a totalized function at an
isolated point is constrained.

*Quasi-periodic quotients.* A meromorphic function on a strip that is `T₁`-periodic, quasi-periodic
under `T₂` with multiplier `κ`, and positive and continuous on a real interval longer than `T₁` has
`κ = 1`. In meromorphic normal form it is analytic, positive, and bounded above and below on the
real axis, and iterating the quasi-period forces `κ = 1`. Codiscrete properties restrict to
punctured germs and are translation invariant. Meromorphic functions sharing a punctured germ at
one point of a preconnected set share it at every point, and quotients of functions with common
shift laws are (quasi-)periodic.

*The two coefficients.* `reflectionDOZZ` is meromorphic on the plane and real at real charges. It
is nonvanishing on the physical interval `(γ/2, Q)` away from the Gamma poles `p_α ∈ ℕ_{>0}`. There
the probabilistic coefficient divided by it is the explicit positive continuous ratio
`reflectionDOZZRatio`, which only involves the unit-volume moment `R̄(α)`. The poles are isolated,
and off them both coefficients are continuous along real charges.
-/

/-- Real points lie in every horizontal strip of positive height. -/
theorem ofReal_mem_horizontalStrip {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (x : ℂ) ∈ horizontalStrip h := by
  simp [horizontalStrip, hh]

/-- Horizontal strips are invariant under real translations. -/
theorem add_ofReal_mem_horizontalStrip {h : ℝ} {z : ℂ} (hz : z ∈ horizontalStrip h) (t : ℝ) :
    z + (t : ℂ) ∈ horizontalStrip h := by
  simpa [horizontalStrip] using hz

/-- The real embedding maps punctured neighborhoods into punctured neighborhoods. -/
theorem tendsto_ofReal_nhdsNE (x : ℝ) :
    Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h => hy (Complex.ofReal_injective h)

/-- Real translations map punctured neighborhoods into punctured neighborhoods. -/
theorem tendsto_add_const_nhdsNE (z : ℂ) (t : ℂ) :
    Tendsto (· + t) (𝓝[≠] z) (𝓝[≠] (z + t)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    grind

/-- A normal-form meromorphic function that agrees, on a real punctured neighborhood, with a real
function continuous at the point is analytic there and takes that function's value. -/
theorem analyticAt_and_eq_of_eventually_eq_real {g : ℂ → ℂ} {x : ℝ}
    (hg : MeromorphicNFAt g x) {E : ℝ → ℝ} (hE : ContinuousAt E x)
    (hgE : ∀ᶠ y : ℝ in 𝓝[≠] x, g y = E y) :
    AnalyticAt ℂ g x ∧ g x = E x := by
  have hEt := (((Complex.continuous_ofReal.tendsto _).comp hE.tendsto).mono_left nhdsWithin_le_nhds).congr' (hgE.mono fun y hy => hy.symm)
  have han := hg.meromorphicOrderAt_nonneg_iff_analyticAt.1 (by
    by_contra hneg
    have hreal := (tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge hneg)).comp (tendsto_ofReal_nhdsNE x)
    rw [← tendsto_norm_atTop_iff_cobounded] at hreal
    exact not_tendsto_atTop_of_tendsto_nhds hEt.norm hreal)
  refine ⟨han, ?_⟩
  exact tendsto_nhds_unique (han.continuousAt.tendsto.comp ((tendsto_ofReal_nhdsNE x).mono_right nhdsWithin_le_nhds)) hEt

/-- A punctured-germ translation identity transfers to the normal form on the strip. -/
theorem toMeromorphicNFOn_add_eq {h : ℝ} {f : ℂ → ℂ} (hf : MeromorphicOn f (horizontalStrip h))
    {z : ℂ} (hz : z ∈ horizontalStrip h) (T : ℝ) (c : ℂ) (hc : c ≠ 0)
    (hper : f =ᶠ[𝓝[≠] z] fun w => c * f (w + T)) :
    toMeromorphicNFOn f (horizontalStrip h) z =
      c * toMeromorphicNFOn f (horizontalStrip h) (z + T) := by
  set S := horizontalStrip h
  set g := toMeromorphicNFOn f S
  have hzT : z + T ∈ S := add_ofReal_mem_horizontalStrip hz T
  have hNF : MeromorphicNFOn g S := meromorphicNFOn_toMeromorphicNFOn f S
  have hgz : g =ᶠ[𝓝[≠] z] f := hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hgzT := hf.toMeromorphicNFOn_eq_self_on_nhdsNE hzT
  have hshift : (fun w => g (w + T)) =ᶠ[𝓝[≠] z] fun w => f (w + T) :=
    (tendsto_add_const_nhdsNE z T).eventually hgzT
  have hgerm : g =ᶠ[𝓝[≠] z] fun w => c * g (w + T) := by
    filter_upwards [hgz, hper, hshift] with w h1 h2 h3
    rw [h1, h2, h3]
  /- Two normal-form functions with the same punctured germ agree at the point. -/
  exact (((hNF hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ((meromorphicNFAt_const_smul_iff_meromorphicNFAt hc).2 (meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt.2 (hNF hzT)))).1 hgerm).eq_of_nhds

/-- A quasi-period multiplier of a periodic meromorphic function on a strip that is continuous
and positive on a real interval longer than the period equals one. -/
theorem quasiPeriod_multiplier_eq_one {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ}
    (hf : MeromorphicOn f (horizontalStrip h)) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    {κ : ℂ}
    (hp₁ : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] fun w => f (w + T₁))
    (hq : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] fun w => κ * f (w + T₂))
    {a b : ℝ} (hab : a + T₁ < b) {E : ℝ → ℝ} (hE : ContinuousOn E (Ioo a b))
    (hEpos : ∀ x ∈ Ioo a b, 0 < E x)
    (hfE : ∀ x ∈ Ioo a b, ∀ᶠ y : ℝ in 𝓝[≠] x, f y = E y) :
    κ = 1 := by
  set S := horizontalStrip h with hSdef
  set g := toMeromorphicNFOn f S with hgdef
  have hNF : MeromorphicNFOn g S := meromorphicNFOn_toMeromorphicNFOn f S
  have hmemR : ∀ x : ℝ, (x : ℂ) ∈ S := ofReal_mem_horizontalStrip hh
  -- the normal form is analytic and equal to `E` on the interval
  have hgE : ∀ x ∈ Ioo a b, g x = E x := by
    intro x hx
    have hcont : ContinuousAt E x := hE.continuousAt (Ioo_mem_nhds hx.1 hx.2)
    have hgf : ∀ᶠ y : ℝ in 𝓝[≠] x, g y = f y :=
      (tendsto_ofReal_nhdsNE x).eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (hmemR x))
    have hgE' : ∀ᶠ y : ℝ in 𝓝[≠] x, g y = E y := by
      filter_upwards [hgf, hfE x hx] with y h1 h2
      rw [h1, h2]
    exact (analyticAt_and_eq_of_eventually_eq_real (hNF (hmemR x)) hcont hgE').2
  -- the multiplier is nonzero, since `E` is positive
  have hκ : κ ≠ 0 := by
    intro hκ0
    set x₀ : ℝ := (a + b) / 2
    have hx₀ : x₀ ∈ Ioo a b := ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩
    have hzero : ∀ᶠ y : ℝ in 𝓝[≠] x₀, f y = 0 := by
      filter_upwards [(tendsto_ofReal_nhdsNE x₀).eventually (hq _ (hmemR x₀))] with y hy
      rw [hy, hκ0, zero_mul]
    obtain ⟨y, hy⟩ := (hzero.and ((hfE x₀ hx₀).and (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)))).exists
    obtain ⟨hy1, hy2, hy3⟩ := hy
    have := hEpos y hy3
    rw [hy1] at hy2
    have hE0 : E y = 0 := by exact_mod_cast hy2.symm
    linarith
  -- periodicity and quasi-periodicity of the normal form
  have hper : ∀ z ∈ S, g z = g (z + T₁) := fun z hz => by
    have := toMeromorphicNFOn_add_eq hf hz T₁ 1 one_ne_zero (by simpa using hp₁ z hz)
    simpa using this
  -- every real value of the normal form is a value of `E` on one fundamental interval
  set c₀ : ℝ := (a + b - T₁) / 2 with hc₀def
  have hK : Icc c₀ (c₀ + T₁) ⊆ Ioo a b := fun y hy =>
    ⟨by grind,
     by grind⟩
  have hreal : ∀ x : ℝ, ∃ y ∈ Icc c₀ (c₀ + T₁), g x = E y := by
    /- Integer iterates of a pointwise period on the strip. -/
    have eq_add_int_mul_of_periodic (z : ℂ) (hz : z ∈ horizontalStrip h) (n : ℤ) : g (z + n * T₁) = g z := by
      have hnat : ∀ (m : ℕ) (w : ℂ), w ∈ horizontalStrip h → g (w + m * T₁) = g w := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          intro w hw
          have hmem : w + m * T₁ ∈ horizontalStrip h := by
            simpa using add_ofReal_mem_horizontalStrip hw (m * T₁)
          rw [← ih w hw, hper _ hmem]
          congr 1
          push_cast
          ring
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · exact hnat m z hz
      · have hmem : z + (-m : ℤ) * T₁ ∈ horizontalStrip h := by
          simpa using add_ofReal_mem_horizontalStrip hz (-(m * T₁))
        have h1 := hnat m _ hmem
        conv at h1 => lhs; rhs; equals z => push_cast; ring
        exact h1.symm
    intro x
    set n : ℤ := ⌊(x - c₀) / T₁⌋ with hndef
    set y : ℝ := x - n * T₁ with hydef
    have hfl := Int.floor_le ((x - c₀) / T₁)
    have hfl' := Int.lt_floor_add_one ((x - c₀) / T₁)
    have hy : y ∈ Icc c₀ (c₀ + T₁) := by
      constructor
      · have : n * T₁ ≤ x - c₀ := by
          have := mul_le_mul_of_nonneg_right hfl hT₁.le
          rwa [div_mul_cancel₀ _ hT₁.ne'] at this
        linarith
      · have : x - c₀ < (n + 1) * T₁ := by
          have := mul_lt_mul_of_pos_right hfl' hT₁
          rwa [div_mul_cancel₀ _ hT₁.ne'] at this
        linarith
    refine ⟨y, hy, ?_⟩
    have hit := eq_add_int_mul_of_periodic _ (hmemR y) n
    conv at hit => lhs; rhs; equals x => simp only [hydef]; push_cast; ring
    exact hit ▸ hgE y (hK hy)
  -- bounds of `E` on the fundamental interval
  have hKc : IsCompact (Icc c₀ (c₀ + T₁)) := isCompact_Icc
  have hKne : (Icc c₀ (c₀ + T₁)).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨ymin, hymin, hmin⟩ := hKc.exists_isMinOn hKne (hE.mono hK)
  obtain ⟨ymax, hymax, hmax⟩ := hKc.exists_isMaxOn hKne (hE.mono hK)
  set m := E ymin
  set M := E ymax
  have hm : 0 < m := hEpos ymin (hK hymin)
  have hbounds : ∀ x : ℝ, ∃ e : ℝ, m ≤ e ∧ e ≤ M ∧ g x = e := by
    intro x
    obtain ⟨y, hy, he⟩ := hreal x
    exact ⟨E y, hmin hy, hmax hy, he⟩
  have hMpos := lt_of_lt_of_le hm (hmax hymin)
  -- iterate the quasi-period along the real axis
  obtain ⟨e₀, he₀m, he₀M, he₀⟩ := hbounds c₀
  have hiter : ∀ n : ℕ, g c₀ = κ ^ n * g ((c₀ + n * T₂ : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hq' := (fun z hz =>
        toMeromorphicNFOn_add_eq hf hz T₂ κ hκ (hq z hz)) _ (hmemR (c₀ + n * T₂))
      have hpt : ((c₀ + (n : ℝ) * T₂ : ℝ) : ℂ) + (T₂ : ℂ) =
          ((c₀ + ((n + 1 : ℕ) : ℝ) * T₂ : ℝ) : ℂ) := by
        push_cast
        ring
      grind
  obtain ⟨e₁, he₁m, he₁M, he₁⟩ := hbounds (c₀ + (1 : ℕ) * T₂)
  have hκreal : κ = (e₀ / e₁ : ℝ) := by
    have h1 := hiter 1
    rw [pow_one, he₀, he₁] at h1
    push_cast
    rw [eq_div_iff (by exact_mod_cast (lt_of_lt_of_le hm he₁m).ne'), h1]
  set r : ℝ := e₀ / e₁ with hrdef
  have hpow : ∀ n : ℕ, m / M ≤ r ^ n ∧ r ^ n ≤ M / m := by
    intro n
    obtain ⟨eₙ, heₙm, heₙM, heₙ⟩ := hbounds (c₀ + n * T₂)
    have h := hiter n
    rw [he₀, heₙ, hκreal, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h
    have heₙpos := lt_of_lt_of_le hm heₙm
    rw [show r ^ n = e₀ / eₙ by rw [show e₀ = r ^ n * eₙ by exact_mod_cast h]; field_simp]
    constructor
    · rw [div_le_div_iff₀ hMpos heₙpos]; nlinarith
    · rw [div_le_div_iff₀ heₙpos hm]; nlinarith
  have hr1 : r = 1 := by
    rcases lt_trichotomy r 1 with hlt | heq | hgt
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (lt_of_lt_of_le hm he₀m) (lt_of_lt_of_le hm he₁m)).le hlt
      have hev := ht.eventually (gt_mem_nhds (div_pos hm hMpos))
      obtain ⟨n, hn⟩ := hev.exists
      exact absurd (hpow n).1 (not_le.mpr hn)
    · exact heq
    · have ht := tendsto_pow_atTop_atTop_of_one_lt hgt
      obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop (M / m))).exists
      exact absurd (hpow n).2 (not_le.mpr hn)
  rw [hκreal, hr1, Complex.ofReal_one]

/-- A codiscrete property holds on a punctured neighborhood of every point. -/
theorem eventually_nhdsNE_of_eventually_codiscrete {P : ℂ → Prop}
    (h : ∀ᶠ w in Filter.codiscrete ℂ, P w) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, P w :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.1 h z

/-- Codiscrete properties are invariant under translation. -/
theorem eventually_codiscrete_comp_add {P : ℂ → Prop}
    (h : ∀ᶠ w in Filter.codiscrete ℂ, P w) (T : ℂ) :
    ∀ᶠ w in Filter.codiscrete ℂ, P (w + T) :=
  eventually_codiscrete_iff_forall_eventually_nhdsNE.2 fun x =>
    (tendsto_add_const_nhdsNE x T).eventually (eventually_nhdsNE_of_eventually_codiscrete h _)

/-- Identity principle on a preconnected set: a punctured-germ equality of two meromorphic
functions at one point propagates to every point. -/
theorem eventuallyEq_nhdsNE_of_isPreconnected {U : Set ℂ} (hU : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    (h : f =ᶠ[𝓝[≠] x₀] g) : ∀ z ∈ U, f =ᶠ[𝓝[≠] z] g := by
  intro z hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 ((hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx₀ hz (by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with w hw
    simp [hw]))] with w hw
  simpa [sub_eq_zero] using hw

/-- Meromorphic functions agreeing at every point of a real interval are germ-equal at each of
its points. -/
theorem eventuallyEq_nhdsNE_of_eq_on_Ioo {f g : ℂ → ℂ} {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x)
    (h : ∀ y ∈ Set.Ioo a b, f y = g y) : f =ᶠ[𝓝[≠] (x : ℂ)] g := by
  rw [← hf.frequently_eq_iff_eventuallyEq hg]
  refine (Filter.frequently_map.2 ?_).filter_mono (tendsto_ofReal_nhdsNE x)
  refine Eventually.frequently ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy using h y hy

/-- The quotient of two functions obeying the same codiscrete first shift law is periodic. -/
theorem div_comp_sub_eq_of_shift {R RD D : ℂ → ℂ} {K T : ℂ} (hK : K ≠ 0)
    (hR : ∀ᶠ w in Filter.codiscrete ℂ, R (w - T) = K * R w / D w)
    (hRD : ∀ᶠ w in Filter.codiscrete ℂ, RD (w - T) = K * RD w / D w)
    (hD : ∀ᶠ w in Filter.codiscrete ℂ, D w ≠ 0) :
    ∀ᶠ w in Filter.codiscrete ℂ, R (w - T) / RD (w - T) = R w / RD w := by
  filter_upwards [hR, hRD, hD] with w h1 h2 h3
  grind

/-- The quotient of two functions obeying dual shift laws with multipliers `c₁`, `c₂` is
quasi-periodic with multiplier `c₁ / c₂`. -/
theorem div_eq_mul_div_comp_add_of_shift {R RD D : ℂ → ℂ} {c₁ c₂ T : ℂ} (hc₂ : c₂ ≠ 0)
    (hR : ∀ᶠ w in Filter.codiscrete ℂ, R w = -c₁ * R (w + T) / D w)
    (hRD : ∀ᶠ w in Filter.codiscrete ℂ, RD w = -c₂ * RD (w + T) / D w)
    (hD : ∀ᶠ w in Filter.codiscrete ℂ, D w ≠ 0) :
    ∀ᶠ w in Filter.codiscrete ℂ, R w / RD w = c₁ / c₂ * (R (w + T) / RD (w + T)) := by
  filter_upwards [hR, hRD, hD] with w h1 h2 h3
  grind

/-- `lFun` does not vanish off the integers. -/
theorem lFun_ne_zero_of_forall_ne_int {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : lFun x ≠ 0 := by
  exact div_ne_zero (by
    refine Complex.Gamma_ne_zero fun m h => hx (-(m : ℤ)) ?_
    simpa using h) (by
    refine Complex.Gamma_ne_zero fun m h => hx (1 + (m : ℤ)) ?_
    push_cast
    linear_combination -h)

/-- The complex Gamma function is meromorphic at every point. -/
theorem meromorphicAt_complexGamma (z : ℂ) : MeromorphicAt Complex.Gamma z := by
  simpa [Pi.inv_def] using (Complex.differentiable_one_div_Gamma.analyticAt z).meromorphicAt.inv

/-- The DOZZ reflection coefficient is meromorphic on the whole plane. -/
theorem meromorphicOn_reflectionDOZZ (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    MeromorphicOn (reflectionDOZZ γ μ) Set.univ := by
  intro z _
  have h2 : AnalyticAt ℂ (fun α : ℂ => 2 * (Q γ - α) / γ) z := by fun_prop
  have hG : ∀ w : ℂ → ℂ, AnalyticAt ℂ w z → MeromorphicAt (fun α => Complex.Gamma (w α)) z :=
    fun w => (meromorphicAt_complexGamma (w z)).comp_analyticAt
  exact (((analyticAt_const.cpow h2 (Complex.ofReal_mem_slitPlane.2 (dozzBase_pos hγ hγ2 hμ))).meromorphicAt.fun_neg).fun_mul ((hG _ (by fun_prop)).fun_div (hG _ (by fun_prop)))).fun_mul
    ((hG _ (by fun_prop)).fun_div (hG _ h2))

/-- The explicit ratio `R(α)/R^DOZZ(α)`, with the unit-volume moment `Rbar`. -/
def reflectionDOZZRatio (γ μ α Rbar : ℝ) : ℝ :=
  -(μ ^ reflectionExponent γ α) * reflectionExponent γ α * Rbar *
      Real.Gamma (reflectionExponent γ α) * Real.Gamma (γ * (Q γ - α) / 2) /
    (dozzBase γ μ ^ reflectionExponent γ α * Real.Gamma (-(γ * (Q γ - α) / 2)))

/-- At real charges the DOZZ coefficient is the real number given by real Gamma values. -/
theorem reflectionDOZZ_ofReal (γ μ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    reflectionDOZZ γ μ α =
      (-(dozzBase γ μ ^ reflectionExponent γ α) *
        (Real.Gamma (-(γ * (Q γ - α) / 2)) / Real.Gamma (γ * (Q γ - α) / 2)) *
        (Real.Gamma (-reflectionExponent γ α) / Real.Gamma (reflectionExponent γ α)) : ℝ) := by
  have ht : (γ * ((Q γ : ℂ) - α) / 2) = ((γ * (Q γ - α) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  unfold reflectionDOZZ
  rw [show (2 * ((Q γ : ℂ) - α) / γ) =
    (reflectionExponent γ α : ℂ) by
    simp [reflectionExponent],
    ht, ← Complex.ofReal_neg, ← Complex.ofReal_neg, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_cpow (dozzBase_pos hγ hγ2 hμ).le]
  simp

/-- On the physical charge interval the Gamma argument `γ (Q - α) / 2` lies in `(0, 1)`. -/
theorem reflectionGammaArg_mem_Ioo {γ α : ℝ} (hγ : 0 < γ) (hα : γ / 2 < α ∧ α < Q γ) :
    0 < γ * (Q γ - α) / 2 ∧ γ * (Q γ - α) / 2 < 1 := by
  have hν := sub_pos.mpr hα.2
  have hsub : Q γ - α < 2 / γ := by
    dsimp [Q]
    linarith [hα.1]
  refine ⟨by positivity, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hsub hγ
  grind

/-- `Γ(-t) < 0` for `0 < t < 1`, from the recursion `Γ(1 - t) = (-t) Γ(-t)`. -/
theorem realGamma_neg_neg_of_pos_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.Gamma (-t) < 0 := by
  have hpos : 0 < Real.Gamma (-t + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.Gamma_add_one (neg_ne_zero.mpr h0.ne')] at hpos
  exact neg_of_mul_pos_right hpos (neg_nonpos.mpr h0.le)

/-- Off the Gamma poles, `Γ(-p_α)` does not vanish for the positive reflection exponent. -/
theorem realGamma_neg_reflectionExponent_ne_zero {γ α : ℝ}
    (hp : 0 < reflectionExponent γ α) (hPole : ReflectionPoleFree γ α) :
    Real.Gamma (-reflectionExponent γ α) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m hm
  have hpm : reflectionExponent γ α = m := by linarith
  rcases m with _ | n
  · simp only [Nat.cast_zero] at hpm
    linarith
  · exact hPole n hpm

/-- On the physical interval off the Gamma poles the DOZZ coefficient does not vanish. -/
theorem reflectionDOZZ_ofReal_ne_zero (γ μ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) :
    reflectionDOZZ γ μ α ≠ 0 := by
  obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range γ α hγ hα
  obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
  rw [reflectionDOZZ_ofReal γ μ α hγ hγ2 hμ, Complex.ofReal_ne_zero]
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _).ne')
      (div_ne_zero (realGamma_neg_neg_of_pos_lt_one ht0 ht1).ne
        (Real.Gamma_pos_of_pos ht0).ne'))
    (div_ne_zero (realGamma_neg_reflectionExponent_ne_zero hp hPole)
      (Real.Gamma_pos_of_pos hp).ne')

/-- On the physical interval off the Gamma poles, the probabilistic coefficient divided by the
DOZZ coefficient is the explicit ratio. -/
theorem reflectionR_div_reflectionDOZZ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ μ α : ℝ) (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hα : γ / 2 < α ∧ α < Q γ)
    (hPole : ReflectionPoleFree γ α) :
    (reflectionR P γ μ α B Z : ℂ) / reflectionDOZZ γ μ (α : ℂ) =
      (reflectionDOZZRatio γ μ α (reflectionBarR P γ α B Z) : ℂ) := by
  obtain ⟨-, hp, -⟩ := reflectionExponent_in_subcritical_range γ α hγ hα
  obtain ⟨ht0, ht1⟩ := reflectionGammaArg_mem_Ioo hγ hα
  have hbp : dozzBase γ μ ^ reflectionExponent γ α ≠ 0 :=
    (Real.rpow_pos_of_pos (dozzBase_pos hγ hγ2 hμ) _).ne'
  have hGt := (Real.Gamma_pos_of_pos ht0).ne'
  have hGn := (realGamma_neg_neg_of_pos_lt_one ht0 ht1).ne
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  have hGnp := realGamma_neg_reflectionExponent_ne_zero hp hPole
  rw [reflectionDOZZ_ofReal γ μ α hγ hγ2 hμ, ← Complex.ofReal_div]
  congr 1
  unfold reflectionR reflectionDOZZRatio
  field_simp

/-- `Real.Gamma` composed with a map that is continuous on a set avoiding the Gamma poles is
continuous on that set. -/
theorem continuousOn_realGamma_comp {S : Set ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g S)
    (hpole : ∀ α ∈ S, ∀ m : ℕ, g α ≠ -m) :
    ContinuousOn (fun α => Real.Gamma (g α)) S := fun α hα =>
  (Real.differentiableAt_Gamma (hpole α hα)).continuousAt.comp_continuousWithinAt (hg α hα)

/-- The explicit ratio is continuous along a continuous moment on the physical interval. -/
theorem continuousOn_reflectionDOZZRatio (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioo (γ / 2) (Q γ))) :
    ContinuousOn (fun α => reflectionDOZZRatio γ μ α (f α)) (Set.Ioo (γ / 2) (Q γ)) := by
  have hb := dozzBase_pos hγ hγ2 hμ
  have hp : Continuous (reflectionExponent γ) := by
    unfold reflectionExponent
    fun_prop
  have ht : Continuous (fun α => γ * (Q γ - α) / 2) := by fun_prop
  have hrpow : ∀ c : ℝ, 0 < c → Continuous (c ^ reflectionExponent γ ·) :=
    fun c hc => continuous_const.rpow hp (fun _ => Or.inl hc.ne')
  have hmem : ∀ α ∈ Set.Ioo (γ / 2) (Q γ),
      0 < γ * (Q γ - α) / 2 ∧ γ * (Q γ - α) / 2 < 1 :=
    fun α => reflectionGammaArg_mem_Ioo hγ
  have hGp : ContinuousOn (fun α => Real.Gamma (reflectionExponent γ α))
      (Set.Ioo (γ / 2) (Q γ)) := by
    refine continuousOn_realGamma_comp hp.continuousOn fun α hα m => ?_
    have hpos := (reflectionExponent_in_subcritical_range γ α hγ hα).2.1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hGt : ContinuousOn (fun α => Real.Gamma (γ * (Q γ - α) / 2))
      (Set.Ioo (γ / 2) (Q γ)) := by
    refine continuousOn_realGamma_comp ht.continuousOn fun α hα m => ?_
    have hpos := (hmem α hα).1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  refine ContinuousOn.div ?_ ?_ ?_
  · fun_prop
  · apply ((hrpow _ hb).continuousOn).mul
    refine continuousOn_realGamma_comp ht.neg.continuousOn fun α hα m hm => ?_
    have hzero := Real.Gamma_neg_nat_eq_zero m
    rw [← hm] at hzero
    exact (realGamma_neg_neg_of_pos_lt_one (hmem α hα).1 (hmem α hα).2).ne hzero
  · intro α hα
    exact mul_ne_zero (Real.rpow_pos_of_pos hb _).ne'
      (realGamma_neg_neg_of_pos_lt_one (hmem α hα).1 (hmem α hα).2).ne

/-- The reflection exponent is injective in the charge. -/
theorem reflectionExponent_injective {γ : ℝ} (hγ : 0 < γ) :
    Function.Injective (reflectionExponent γ) := by
  intro x y h
  simp only [reflectionExponent] at h
  field_simp at h
  linarith

/-- Every real punctured neighborhood of a charge is free of reflection poles. -/
theorem reflectionPoleFree_eventually_nhdsNE {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, ReflectionPoleFree γ y := by
  have hcont : Continuous (reflectionExponent γ) := by
    unfold reflectionExponent
    fun_prop
  have hnear : ∀ᶠ y : ℝ in 𝓝[≠] x,
      |reflectionExponent γ y - reflectionExponent γ x| < 1 / 2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [((hcont.tendsto x).eventually
      (Metric.ball_mem_nhds (reflectionExponent γ x) (by norm_num : (0 : ℝ) < 1 / 2)))] with y hy
    simpa [Real.dist_eq] using hy
  by_cases hbad : ∃ y₀ : ℝ, y₀ ≠ x ∧
      |reflectionExponent γ y₀ - reflectionExponent γ x| < 1 / 2 ∧ ¬ ReflectionPoleFree γ y₀
  · obtain ⟨y₀, hy₀x, hy₀near, hy₀pole⟩ := hbad
    filter_upwards [hnear, (eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hy₀x.symm))] with y hy hyy₀
    intro n hn
    unfold ReflectionPoleFree at hy₀pole
    push Not at hy₀pole
    obtain ⟨n₀, hn₀⟩ := hy₀pole
    have hclose : |((n + 1 : ℕ) : ℝ) - ((n₀ + 1 : ℕ) : ℝ)| < 1 := by
      rw [← hn, ← hn₀]
      refine lt_of_lt_of_eq (b := 1 / 2 + 1 / 2) ?_ ?_
      · refine lt_of_le_of_lt ?_ (add_lt_add hy hy₀near)
        grind
      norm_num
    have hnn : n = n₀ := by
      have h' : |(n : ℝ) - n₀| < 1 := by
        push_cast at hclose ⊢
        simpa using hclose
      have h'' : |n - (n₀ : ℤ)| < 1 := by exact_mod_cast h'
      have : (n : ℤ) = n₀ := by
        rw [abs_lt] at h''
        omega
      exact_mod_cast this
    subst hnn
    exact hyy₀ (reflectionExponent_injective hγ (hn.trans hn₀.symm))
  · push Not at hbad
    filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyx
    exact hbad y hyx hy

/-- Off the poles, the probabilistic coefficient formula is continuous wherever the unit-volume
moment is. -/
theorem continuousAt_reflectionR_formula {γ μ α : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) {rb : ℝ → ℝ}
    (hrb : ContinuousAt rb α) :
    ContinuousAt (fun y => μ ^ reflectionExponent γ y *
      Real.Gamma (-reflectionExponent γ y) * reflectionExponent γ y * rb y) α := by
  have hp : ContinuousAt (reflectionExponent γ) α := by
    unfold reflectionExponent
    fun_prop
  have hpos := (reflectionExponent_in_subcritical_range γ α hγ hα).2.1
  have hGamma : ContinuousAt (fun y => Real.Gamma (-reflectionExponent γ y)) α := by
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma (by
      intro m hm
      have hpm : reflectionExponent γ α = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · rw [h0, Nat.cast_zero] at hpm
        linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
        exact hPole k (by grind))).continuousAt hp.neg
  have hpow :=
    (Real.continuousAt_const_rpow hμ.ne').comp hp
  fun_prop

/-- Off the poles, the DOZZ coefficient is continuous along real charges. -/
theorem continuousAt_reflectionDOZZ_ofReal {γ μ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α) :
    ContinuousAt (fun y : ℝ => reflectionDOZZ γ μ y) α := by
  rw [funext fun y => reflectionDOZZ_ofReal γ μ y hγ hγ2 hμ]
  apply Complex.continuous_ofReal.continuousAt.comp
  have hp : ContinuousAt (reflectionExponent γ) α := by
    unfold reflectionExponent
    fun_prop
  have ht : ContinuousAt (fun y => γ * (Q γ - y) / 2) α := by fun_prop
  have hpos := (reflectionExponent_in_subcritical_range γ α hγ hα).2.1
  have htα := reflectionGammaArg_mem_Ioo hγ hα
  have hbase : 0 < dozzBase γ μ := dozzBase_pos hγ hγ2 hμ
  have hG1 : ContinuousAt (fun y => Real.Gamma (-(γ * (Q γ - y) / 2))) α := by
    have hs : ∀ m : ℕ, -(γ * (Q γ - α) / 2) ≠ -m := by
      intro m hm
      have hm' : γ * (Q γ - α) / 2 = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · rw [h0, Nat.cast_zero] at hm'; linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        linarith
    have hneg : ContinuousAt (fun y => -(γ * (Q γ - y) / 2)) α := ht.neg
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hneg
  have hG2 : ContinuousAt (fun y => Real.Gamma (γ * (Q γ - y) / 2)) α := by
    have hs : ∀ m : ℕ, γ * (Q γ - α) / 2 ≠ -m := by
      intro m hm
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [htα.1]
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt ht
  have hG3 : ContinuousAt (fun y => Real.Gamma (-reflectionExponent γ y)) α := by
    have hs : ∀ m : ℕ, -reflectionExponent γ α ≠ -m := by
      intro m hm
      have hpm : reflectionExponent γ α = m := by linarith
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · rw [h0, Nat.cast_zero] at hpm; linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
        exact hPole k (by grind)
    have hneg : ContinuousAt (fun y => -reflectionExponent γ y) α := hp.neg
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hneg
  have hG4 : ContinuousAt (fun y => Real.Gamma (reflectionExponent γ y)) α := by
    have hs : ∀ m : ℕ, reflectionExponent γ α ≠ -m := by
      intro m hm
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact ContinuousAt.comp (g := Real.Gamma) (Real.differentiableAt_Gamma hs).continuousAt hp
  have hpowb : ContinuousAt (dozzBase γ μ ^ reflectionExponent γ ·) α :=
    (Real.continuousAt_const_rpow hbase.ne').comp hp
  have hne2 : Real.Gamma (γ * (Q γ - α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos htα.1).ne'
  have hne4 : Real.Gamma (reflectionExponent γ α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  fun_prop

end DOZZ.Proofs
