/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Brownian.Reflection.Entrance
public import DOZZ.Brownian.Lateral.SharpPositive
public import DOZZ.Brownian.Coupling.GridIdentification
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Lateral.ReflectionInverse

/-! # Moments of the two-sided reflection mass -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- Roots of exponential envelopes are summable. -/
theorem ennreal_tsum_exp_envelope_lt_top (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (C : ℝ≥0∞) (hC : C < ⊤) {r e : ℝ} (hr : 0 < r) (he : 0 ≤ e) :
    ∑' n : ℕ, ENNReal.ofReal (K * Real.exp (-c * (n : ℝ))) ^ (1 / r) * C ^ e < ⊤ := by
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg he hC.ne)
  have heq : ∀ n : ℕ, ENNReal.ofReal (K * Real.exp (-c * (n : ℝ))) ^ (1 / r) =
      ENNReal.ofReal (K ^ (1 / r) * Real.exp (-(c / r)) ^ n) := fun n => by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (Real.exp_pos _).le) (one_div_nonneg.2 hr.le),
      Real.mul_rpow hK (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_nat_mul]
    congr 3; ring
  simp_rw [heq]
  exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith [div_pos hc hr]))).mul_left _).tsum_ofReal_lt_top

/-- Roots of Hölder exponential envelopes are again exponential envelopes. -/
theorem exp_envelope_rpow_eq (K c r e q : ℝ) (C : ℝ≥0∞) (hr : 0 < r) (hq : 0 < q) (n : ℕ) :
    (ENNReal.ofReal (K * Real.exp (-c * (n : ℝ))) ^ (1 / r) * C ^ e) ^ (1 / q) =
      ENNReal.ofReal (K * Real.exp (-c * (n : ℝ))) ^ (1 / (r * q)) * C ^ (e / q) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2 <;> field_simp

/-- The pushed-forward envelope expectation of a path coordinate. -/
theorem lintegral_positiveBlockEnvelope_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : ℝ) (n : ℝ≥0) (X : Ω → BrownianPath) (hX : AEMeasurable X P) :
    (∫⁻ ω, positiveBlockEnvelope θ n (X ω) ∂P) = ∫⁻ p, positiveBlockEnvelope θ n p ∂P.map X :=
  (lintegral_map' (measurable_positiveBlockEnvelope θ n).aemeasurable hX).symm

/-- A lateral measure has uniformly bounded closed unit-window moments at every nonnegative
subcritical order. -/
theorem lateralGMC_Icc_unit_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (a : ℝ) :
    (∫⁻ ω, (Z ω (Icc a (a + 1))) ^ q ∂P) ≤ ∫⁻ ω, (Z ω (Ioc 0 1)) ^ q ∂P := by
  rw [lateralGMC_Icc_moment_eq_Ioc P γ Z hZ a (a + 1) q (by linarith)]
  simpa [zero_add, add_comm 1 a] using (lateralGMC_interval_moment_translation_eq P γ Z hZ 0 1 q a).le

private lemma exp_blockEnvelope_halfLine {γ ν₁ ν₂ q : ℝ} (hγ : 0 < γ) (hν₁ : 0 < ν₁) (hq0 : 0 < q)
    {L : ℝ≥0∞} (hL : L < ⊤) :
    ∃ g : ℕ → ℝ≥0∞, halfLineBlockBound q L g < ⊤ ∧
      ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν Q →
        ∀ n : ℕ, (∫⁻ p, positiveBlockEnvelope (q * γ) n p ∂Q) ≤ g n := by
  set r : ℝ := 5 / 4
  have hr1 : 1 < r := by norm_num [r]
  have hr0 : 0 < r := by norm_num [r]
  have he : 0 ≤ (r - 1) / r := by norm_num [r]
  obtain ⟨K, c, hK, hc, hKbd⟩ :=
    isNegativeConditionedBrownianLaw_exp_eval_le_exp (ν₂ := ν₂) hν₁ (mul_pos hr0 (mul_pos hq0 hγ))
  obtain ⟨C, hC, hCbd⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * (q * γ)) ν₂ (mul_nonneg (div_nonneg hr0.le (sub_pos.2 hr1).le) (mul_pos hq0 hγ).le)
  let g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (K * Real.exp (-c * (n : ℝ))) ^ (1 / r) * C ^ ((r - 1) / r)
  refine ⟨g, halfLineBlockBound_lt_top hq0 hL
      (fun _ => ennreal_tsum_exp_envelope_lt_top K c hK hc C hC hr0 he)
      (fun _ => by
        simp_rw [g, exp_envelope_rpow_eq K c r ((r - 1) / r) q C hr0 hq0]
        exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC (mul_pos hr0 hq0) (div_nonneg he hq0.le)),
    fun ν h1 h2 Q hQ n => (positiveBlockEnvelope_lintegral_le Q (q * γ) r (mul_pos hq0 hγ).le hr1 n).trans <|
      mul_le_mul' (ENNReal.rpow_le_rpow (hKbd ν h1 h2 Q hQ n) (one_div_nonneg.2 hr0.le))
        (ENNReal.rpow_le_rpow (hCbd ν h2 Q hQ n) he)⟩

/-- Half-line moments at the top order of a compact range, uniformly over a compact range of
positive drifts, for an arbitrary measure whose closed unit-window moments are bounded. -/
theorem positiveLateralMass_rpow_lintegral_le_compact_drift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₁ ν₂ q : ℝ) (hγ : 0 < γ)
    (hν₁ : 0 < ν₁) (hq0 : 0 < q) (Z : Ω → Measure ℝ) (hZm : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤)
    (L : ℝ≥0∞) (hL : L < ⊤) (hLb : ∀ n : ℕ, (∫⁻ ω, (Z ω (Ioc (n : ℝ) ((n : ℝ) + 1))) ^ q ∂P) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ X : Ω → BrownianPath,
      IsNegativeConditionedBrownianProcess P X ν → IndepFun X Z P →
        (∫⁻ ω, (positiveLateralMass γ (X ω) (Z ω)) ^ q ∂P) ≤ C := by
  obtain ⟨g, hS, henv⟩ := exp_blockEnvelope_halfLine (ν₂ := ν₂) hγ hν₁ hq0 hL
  refine ⟨halfLineBlockBound q L g, hS, fun ν h1 h2 X hX hInd =>
    positiveLateralMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 X Z hX.1 hZm hfin hInd L hLb g fun n => ?_⟩
  rw [lintegral_positiveBlockEnvelope_comp P _ _ _ hX.1]; exact henv ν h1 h2 _ hX.2 n

/-- Two-sided reflection moments of every order in `[0, q]`, uniformly over a compact range of
positive drifts, for a lateral measure with `q < 4/γ²`. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_compact
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₁ ν₂ q : ℝ) (hγ : 0 < γ)
    (hν₁ : 0 < ν₁) (hq0 : 0 < q) (hq : q < 4 / γ ^ 2)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ s : ℝ, 0 ≤ s → s ≤ q →
      ∀ B : Ω → BrownianPath × BrownianPath, IsTwoSidedConditionedBrownianProcess P B ν →
        IndepFun B Z P → (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) s ∂P) ≤ C := by
  let _ : IsProbabilityMeasure P := hZ.2.2.1
  let L : ℝ≥0∞ := ∫⁻ ω, (Z ω (Ioc 0 1)) ^ q ∂P
  have hL : L < ⊤ := lateralGMC_interval_nonnegative_moment_finite P γ Z hZ 0 1 q hq0.le hq
  obtain ⟨g, hS, henv⟩ := exp_blockEnvelope_halfLine (ν₂ := ν₂) hγ hν₁ hq0 hL
  let Ctop : ℝ≥0∞ := 3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g)
  have hCtop : Ctop < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num))
    (ENNReal.add_lt_top.2 ⟨hS, hS⟩)
  refine ⟨1 + Ctop, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCtop⟩, fun ν h1 h2 s hs0 hsq B hB hInd => ?_⟩
  have htop : (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) ≤ Ctop :=
    twoSidedReflectionMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 B Z
      (aemeasurable_of_twoSidedConditioned hB) hZ.2.2.2.1 hZ.2.2.2.2.1
      (lateralGMC_singleton_ae P γ Z hZ 0) hInd L (lateralGMC_Icc_unit_moment_le P γ q Z hZ) g
      (fun n => by rw [lintegral_positiveBlockEnvelope_comp P _ _ _ hB.1.1]; exact henv ν h1 h2 _ hB.1.2 n)
      (fun n => by rw [lintegral_positiveBlockEnvelope_comp P _ _ _ hB.2.1.1]; exact henv ν h1 h2 _ hB.2.1.2 n)
  calc _ ≤ ∫⁻ ω, 1 + ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P :=
        lintegral_mono fun ω => ennreal_rpow_le_one_add_rpow _ hs0 hsq
    _ = 1 + ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P := by
        rw [lintegral_add_left measurable_const]; simp
    _ ≤ 1 + Ctop := add_le_add le_rfl htop

/-- At a fixed positive drift, every positive moment below `4/γ²` of the two-sided
reflection mass is finite. -/
theorem twoSidedReflectionMass_rpow_lintegral_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν q : ℝ) (hγ : 0 < γ) (hν : 0 < ν)
    (hq0 : 0 < q) (hq : q < 4 / γ ^ 2)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun B Z P) :
    (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) < ⊤ := by
  obtain ⟨C, hC, hbd⟩ := twoSidedReflectionMass_rpow_lintegral_le_compact P γ ν ν q hγ hν hq0 hq Z hZ
  exact lt_of_le_of_lt (hbd ν le_rfl le_rfl q hq0.le le_rfl B hB hInd) hC

/-- One subunit moment of the two-sided reflection mass is bounded uniformly over all drifts
`ν ≤ ν₀`. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_zeroDrift
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₀ q : ℝ) (hγ : 0 < γ)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (Z : Ω → Measure ℝ) (hZm : AEMeasurable Z P)
    (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) (hZ0 : ∀ᵐ ω ∂P, Z ω {0} = 0)
    (L : ℝ≥0∞) (hL : L < ⊤) (hLb : ∀ a : ℝ, (∫⁻ ω, (Z ω (Icc a (a + 1))) ^ q ∂P) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ B : Ω → BrownianPath × BrownianPath,
      IsTwoSidedConditionedBrownianProcess P B ν → IndepFun B Z P →
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) ≤ C := by
  set r : ℝ := 5 / 4
  have hr1 : 1 < r := by norm_num [r]
  have hr0 : 0 < r := by norm_num [r]
  have he : 0 ≤ (r - 1) / r := by norm_num [r]
  set a := r * (q * γ); have ha : 0 < a := by positivity
  set K₀ := Real.sqrt (2 / Real.pi) * (2 / a ^ 3)
  set K := max 1 (2 ^ (3 / 2 : ℝ) * K₀)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKbd : ∀ ν (Q : Measure BrownianPath), IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
      (∫⁻ p, ENNReal.ofReal (Real.exp (a * p (n : ℝ≥0))) ∂Q) ≤
        ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := fun ν Q hQ n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine (isNegativeConditionedBrownianLaw_exp_eval_le_one ha.le hQ _).trans ?_
      simpa using ENNReal.one_le_ofReal.2 hK1
    · refine (isNegativeConditionedBrownianLaw_exp_eval_le ha hQ (n : ℝ≥0) (by exact_mod_cast hn)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hshift : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hn0.le, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), inv_mul_eq_div,
          div_le_iff₀ (Real.rpow_pos_of_pos hn0 _), ← Real.mul_rpow (by norm_num) hn0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) (by norm_num)
      simp only [NNReal.coe_natCast]
      calc K₀ * (n : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ (2 ^ (3 / 2 : ℝ) * K₀) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hshift (show 0 ≤ K₀ by positivity); linarith
        _ ≤ K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨C, hC, hCbd⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * (q * γ)) ν₀ (mul_nonneg (div_nonneg hr0.le (sub_pos.2 hr1).le) (mul_pos hq0 hγ).le)
  let g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) * C ^ ((r - 1) / r)
  have hS : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq0 hL (fun _ => ?_) (fun h => absurd hq1 (not_le.2 h))
    rw [show (∑' n, g n) = (∑' n : ℕ, ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r)) *
        C ^ ((r - 1) / r) from ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg he hC.ne)
    have heq : ∀ n : ℕ, ENNReal.ofReal (K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ^ (1 / r) =
        ENNReal.ofReal (K ^ (1 / r) * ((n : ℝ) + 1) ^ (-(3 / 2 * (1 / r)))) := fun n => by
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hn _)) (one_div_nonneg.2 hr0.le),
        Real.mul_rpow (by linarith) (Real.rpow_nonneg hn _), ← Real.rpow_mul hn]; ring_nf
    simp_rw [heq]
    have hsum : Summable (fun n : ℕ => K ^ (1 / r) * ((n : ℝ) + 1) ^ (-(3 / 2 * (1 / r)))) :=
      (((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num [r]))).mul_left _).congr
        fun n => by simp only [Nat.cast_add, Nat.cast_one]; rw [Real.rpow_neg (by positivity)]
    exact hsum.tsum_ofReal_lt_top
  refine ⟨3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le (by norm_num)) (ENNReal.add_lt_top.2 ⟨hS, hS⟩),
    fun ν hν B hB hInd => twoSidedReflectionMass_rpow_lintegral_le_blockBound P γ q hγ.le hq0 B Z
      (aemeasurable_of_twoSidedConditioned hB) hZm hZfin hZ0 hInd L hLb g
      (fun n => by
        rw [lintegral_positiveBlockEnvelope_comp P _ _ _ hB.1.1]
        exact (positiveBlockEnvelope_lintegral_le _ (q * γ) r (mul_pos hq0 hγ).le hr1 n).trans <|
          mul_le_mul' (ENNReal.rpow_le_rpow (hKbd ν _ hB.1.2 n) (one_div_nonneg.2 hr0.le))
            (ENNReal.rpow_le_rpow (hCbd ν hν _ hB.1.2 n) he))
      (fun n => by
        rw [lintegral_positiveBlockEnvelope_comp P _ _ _ hB.2.1.1]
        exact (positiveBlockEnvelope_lintegral_le _ (q * γ) r (mul_pos hq0 hγ).le hr1 n).trans <|
          mul_le_mul' (ENNReal.rpow_le_rpow (hKbd ν _ hB.2.1.2 n) (one_div_nonneg.2 hr0.le))
            (ENNReal.rpow_le_rpow (hCbd ν hν _ hB.2.1.2 n) he))⟩

/-- A lateral measure has closed unit-window moments of order at most one bounded by the
corresponding power of its intensity. -/
theorem lateralGMC_Icc_unit_moment_le_intensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℝ) :
    (∫⁻ ω, (Z ω (Icc a (a + 1))) ^ q ∂P) ≤ ENNReal.ofReal (2 * Real.pi) ^ q := by
  refine (lintegral_rpow_le_mean_rpow P hZ.2.2.1 _
    ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1) q hq0 hq1).trans ?_
  refine ENNReal.rpow_le_rpow ?_ hq0
  rw [lintegral_congr_ae (lateralGMC_Icc_eq_Ioc_ae P γ Z hZ a (a + 1) (by linarith)),
    hZ.2.2.2.2.2.2.2.1 a (a + 1) (by linarith)]
  simp

/-- Small-power reflection moments tend to one at the zero-drift endpoint, for any exponent
`e(ν) ↓ 0`, on the given probability space. -/
theorem twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ ν₁ : ℝ) (hγ : 0 < γ) (hν₁ : 0 < ν₁)
    (Z : Ω → Measure ℝ) (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → ν < ν₁ → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z) (hInd : ∀ ν : ℝ, 0 < ν → ν < ν₁ → IndepFun (B ν) Z P)
    (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0)
    (e : ℝ → ℝ) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (he0 : ∀ ν : ℝ, 0 < ν → 0 ≤ e ν) :
    Tendsto (fun ν : ℝ =>
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (e ν) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  let _ : IsProbabilityMeasure P := hZ.2.2.1
  obtain ⟨Ωc, _, Pc, Bc, hPc, hcoup⟩ := twoSidedConditionedBrownian_orderedCoupling_exists
  have hsnd := measurePreserving_snd (μ := Pc) (ν := P)
  have hfst := measurePreserving_fst (μ := Pc) (ν := P)
  obtain ⟨C, hC, hCbound⟩ := twoSidedReflectionMass_rpow_lintegral_le_zeroDrift (Pc.prod P) γ 0
    (1 / 2) hγ (by norm_num) (by norm_num) (fun ω : Ωc × Ω => Z ω.2)
    (hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving)
    (hsnd.quasiMeasurePreserving.ae (p := fun x => ∀ a b : ℝ, Z x (Icc a b) < ⊤) hZ.2.2.2.2.1)
    (hsnd.quasiMeasurePreserving.ae (p := fun x => Z x {0} = 0) (lateralGMC_singleton_ae P γ Z hZ 0))
    _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) fun a => by
      have hm : AEMeasurable (fun x : Ω => (Z x (Icc a (a + 1))) ^ (1 / 2 : ℝ)) P :=
        ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          ((Measure.measurable_coe measurableSet_Icc).comp_aemeasurable hZ.2.2.2.1)
      rw [← hsnd.map_eq] at hm
      rw [← lintegral_map' hm measurable_snd.aemeasurable, hsnd.map_eq]
      exact lateralGMC_Icc_unit_moment_le_intensity P γ (1 / 2) Z hZ (by norm_num) (by norm_num) a
  have hBc0 : IsTwoSidedConditionedBrownianProcess (Pc.prod P) (fun ω : Ωc × Ω => Bc 0 ω.1) 0 := by
    have h := hcoup.1 0 le_rfl
    have hlaw (X : Ωc → BrownianPath) (hX : AEMeasurable X Pc) :
        (Pc.prod P).map (fun ω : Ωc × Ω => X ω.1) = Pc.map X := by
      have h' := AEMeasurable.map_map_of_aemeasurable
        (by rw [hfst.map_eq]; exact hX) measurable_fst.aemeasurable (μ := Pc.prod P) (g := X)
      rwa [hfst.map_eq] at h'
    refine ⟨⟨h.1.1.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, by
        change IsNegativeConditionedBrownianLaw 0 ((Pc.prod P).map (fun ω : Ωc × Ω => (Bc 0 ω.1).1))
        rw [hlaw _ h.1.1]; exact h.1.2⟩,
      ⟨h.2.1.1.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, by
        change IsNegativeConditionedBrownianLaw 0 ((Pc.prod P).map (fun ω : Ωc × Ω => (Bc 0 ω.1).2))
        rw [hlaw _ h.2.1.1]; exact h.2.1.2⟩, ?_⟩
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hfs := h.1.1.nullMeasurableSet_preimage hs; have hgt := h.2.1.1.nullMeasurableSet_preimage ht
    have h1 := hfst.measure_preimage (hfs.inter hgt)
    simp only [Set.preimage_inter] at h1
    change (Pc.prod P) (Prod.fst ⁻¹' _ ∩ Prod.fst ⁻¹' _) = (Pc.prod P) (Prod.fst ⁻¹' _) * (Pc.prod P) (Prod.fst ⁻¹' _)
    rw [h1, hfst.measure_preimage hfs, hfst.measure_preimage hgt]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.1 h.2.2) s t hs ht
  have hmom := lt_of_le_of_lt (hCbound 0 le_rfl _ hBc0
    (indepFun_prod₀ (aemeasurable_of_twoSidedConditioned (hcoup.1 0 le_rfl)) hZ.2.2.2.1)) hC
  have hlim := (coupling_zeroDrift_rpow_tendsto_one Pc Bc hcoup P γ hγ Z hZ hZpos (1 / 2)
    (by norm_num) hmom e he he0).congr' <| (Ioo_mem_nhdsGT hν₁).mono fun ν hν =>
      (twoSidedReflectionMass_rpow_lintegral_eq_prod_carrier P Pc γ ν (e ν) (B ν) Z
        (Bc ν) (hB ν hν.1 hν.2) hZ (hInd ν hν.1 hν.2) (hcoup.1 ν hν.1.le)).symm
  simpa using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim

/-- `ν/γ`-moments at the zero-drift endpoint, assuming the lateral measure is almost surely
nonzero. -/
theorem lastone_brownian_smallPower_limit_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (hγ : 0 < γ) (Z : Ω → Measure ℝ)
    (B : ℝ → Ω → BrownianPath × BrownianPath)
    (hB : ∀ ν : ℝ, 0 < ν → IsTwoSidedConditionedBrownianProcess P (B ν) ν)
    (hZ : IsLateralGMCOf P γ Z)
    (hInd : ∀ ν : ℝ, 0 < ν → IndepFun (B ν) Z P) (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0) :
    Tendsto (fun ν : ℝ =>
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) Z ω) (ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1) :=
  twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero P γ 1 hγ one_pos Z B
    (fun ν hν _ => hB ν hν) hZ (fun ν hν _ => hInd ν hν) hZpos _
    (by simpa using ((by fun_prop : Continuous fun ν : ℝ => ν / γ).tendsto 0).mono_left nhdsWithin_le_nhds)
    (fun ν hν => (div_pos hν hγ).le)

/-- The full coefficient tends to `-1` at `Q`, assuming the lateral measure is almost surely
nonzero. -/
theorem reflectionR_tendsto_Q_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z)
    (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0) :
    Tendsto (fun α : ℝ => reflectionR P γ μ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
  have hν₁ : 0 < Q γ - γ / 2 := by rw [show Q γ - γ / 2 = 2 / γ by unfold Q; ring]; positivity
  have hdata : ∀ ν : ℝ, 0 < ν → ν < Q γ - γ / 2 →
      IsReflectionData P γ (Q γ - ν) (B (Q γ - ν)) Z := fun ν hν hν₁ =>
    hData (Q γ - ν) (by linarith) (by linarith)
  exact reflectionR_tendsto_Q_of_zeroDriftMoment P γ μ hγ hμ B Z <|
    twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero P γ (Q γ - γ / 2) hγ hν₁ Z
      (fun ν => B (Q γ - ν)) (fun ν hν hν₁' => by simpa using (hdata ν hν hν₁').1)
      (hdata _ (half_pos hν₁) (half_lt_self hν₁)).2.1
      (fun ν hν hν₁' => (hdata ν hν hν₁').2.2) hZpos _
      (by simpa using ((by fun_prop : Continuous fun ν : ℝ => 2 * ν / γ).tendsto 0).mono_left nhdsWithin_le_nhds)
      (fun ν hν => (div_pos (mul_pos two_pos hν) hγ).le)

/-- The initial positive unit block of the reflection mass, as written in the statement
`DOZZ.conditionedMass_zeroDrift_uniform_moments`. -/
noncomputable def initialUnitBlockMass (γ : ℝ) (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal
    (if h : 0 ≤ t ∧ t ≤ 1 then Real.exp (γ * p ⟨t, h.1⟩) else 0) ∂μ

/-- The initial block is at least the oscillation-attenuated lateral unit mass. -/
theorem initialUnitBlockMass_ge (γ : ℝ) (hγ : 0 ≤ γ) (p : BrownianPath) (μ : Measure ℝ) :
    ENNReal.ofReal (Real.exp (γ * (p 0 - brownianUnitNorm (brownianShiftPath 0 p)))) *
        μ (Icc 0 1) ≤ initialUnitBlockMass γ p μ := by
  unfold initialUnitBlockMass; rw [← lintegral_indicator_const measurableSet_Icc]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    have h : 0 ≤ t ∧ t ≤ 1 := ht
    simp only [h.1, h.2, and_self, dite_true]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ))
    let s : ℝ≥0 := ⟨t, h.1⟩
    have hn := ((brownianShiftPath 0 p).restrict (Icc 0 (1 : ℝ≥0))).norm_coe_le_norm ⟨s, ⟨bot_le, h.2⟩⟩
    change |p ((0 : ℝ≥0) + s) - p 0| ≤ brownianUnitNorm (brownianShiftPath 0 p) at hn
    rw [zero_add] at hn; linarith [(abs_le.1 hn).1]
  · rw [indicator_of_notMem ht]; exact zero_le

/-- The initial block is measurable along an a.e.-measurable path and lateral measure that is
a.s. finite on bounded intervals. -/
theorem initialUnitBlockMass_aemeasurable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (X : Ω → BrownianPath) (Z : Ω → Measure ℝ) (hX : AEMeasurable X P)
    (hZ : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    AEMeasurable (fun ω => initialUnitBlockMass γ (X ω) (Z ω)) P := by
  let f : BrownianPath × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (if 0 ≤ z.2 ∧ z.2 ≤ 1 then Real.exp (γ * z.1 (Real.toNNReal z.2)) else 0)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp <|
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
      (Real.measurable_exp.comp (measurable_const.mul
        (continuous_eval.comp (continuous_fst.prodMk
          (continuous_real_toNNReal.comp continuous_snd))).measurable))
      measurable_const
  refine ((measurable_lintegral_finiteMeasure_parameter hf).comp_aemeasurable
    (hX.prodMk ((measurable_finiteRestrictionOnSet (Icc 0 1) measurableSet_Icc).comp_aemeasurable hZ))).congr ?_
  filter_upwards [hfin] with ω hω
  change (∫⁻ s, f (X ω, s) ∂(finiteRestrictionOnSet (Icc 0 1) (Z ω) : Measure ℝ)) = _
  rw [show (finiteRestrictionOnSet (Icc 0 1) (Z ω) : Measure ℝ) = (Z ω).restrict (Icc 0 1) by
      simp [finiteRestrictionOnSet, hω 0 1],
    initialUnitBlockMass, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    simp only [f, ht.1, ht.2, and_self, ite_true, dite_true, Real.toNNReal_of_nonneg ht.1]; rfl
  · rw [indicator_of_notMem ht]; have h : ¬ (0 ≤ t ∧ t ≤ 1) := ht; simp [h]

/-- Inverse moments of the initial block, uniformly over bounded drifts, from the lateral inverse
unit moment. -/
theorem initialUnitBlockMass_inverse_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ ν₀ v : ℝ) (hγ : 0 < γ) (hv : 0 < v) (Z : Ω → Measure ℝ) (hZm : AEMeasurable Z P)
    (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ X : Ω → BrownianPath,
      IsNegativeConditionedBrownianProcess P X ν → IndepFun X Z P →
        (∫⁻ ω, ENNReal.rpow (initialUnitBlockMass γ (X ω) (Z ω)) (-v) ∂P) ≤
          C * ∫⁻ ω, (Z ω (Icc 0 1)) ^ (-v) ∂P := by
  obtain ⟨C, hC, hCbound⟩ :=
    isNegativeConditionedBrownianLaw_unitIncrement_exp_le (v * γ) ν₀ (mul_pos hv hγ).le
  refine ⟨C, hC, fun ν hν X hX hInd => ?_⟩
  let f : BrownianPath → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (v * γ * brownianUnitNorm (brownianShiftPath 0 p)))
  let g : Measure ℝ → ℝ≥0∞ := fun μ => (μ (Icc 0 1)) ^ (-v)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_brownianUnitNorm.comp
      (continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id))).measurable))
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp (Measure.measurable_coe measurableSet_Icc)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hX.1) (hg.comp_aemeasurable hZm) (hInd.comp hf hg)
  have hfX : (∫⁻ ω, f (X ω) ∂P) ≤ C := by rw [← lintegral_map' hf.aemeasurable hX.1]; exact hCbound ν hν _ hX.2 0
  calc (∫⁻ ω, ENNReal.rpow (initialUnitBlockMass γ (X ω) (Z ω)) (-v) ∂P)
      ≤ ∫⁻ ω, f (X ω) * g (Z ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_of_ae_map hX.1 hX.2.2.2.1, hZfin] with ω h0 hω
        have hlow := initialUnitBlockMass_ge γ hγ.le (X ω) (Z ω)
        rw [h0, zero_sub] at hlow
        have h := ennreal_rpow_antitone_nonpos _ _ (-v) hlow (by linarith)
        rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hω 0 1).ne, ennreal_exp_rpow,
          show γ * -brownianUnitNorm (brownianShiftPath 0 (X ω)) * -v =
            v * γ * brownianUnitNorm (brownianShiftPath 0 (X ω)) by ring] at h
        exact h
    _ = (∫⁻ ω, f (X ω) ∂P) * (∫⁻ ω, g (Z ω) ∂P) := hprod
    _ ≤ C * ∫⁻ ω, (Z ω (Icc 0 1)) ^ (-v) ∂P := mul_le_mul_left hfX _

end DOZZ.Proofs

end
