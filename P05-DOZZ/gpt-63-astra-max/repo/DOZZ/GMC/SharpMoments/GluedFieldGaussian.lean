/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteGaussianTilt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! # Paley–Zygmund for nonnegative extended random variables

A lower bound on the mean and an upper bound on the `p`-th moment of a nonnegative extended random
variable `Z` give a quantitative lower bound on the probability that `Z` exceeds `θ` times the
mean bound. The proof splits `Z` at the level `θ m` and applies Hölder's inequality to the part of
`Z` above the level. -/

/-- Pointwise splitting at a level `c`: `Z ≤ c + Z · 1_{c < Z}`. -/
theorem paleyZygmund_le_add_indicator {Ω : Type*} (Z : Ω → ℝ≥0∞) (c : ℝ≥0∞) (ω : Ω) :
    Z ω ≤ c + {ω | c < Z ω}.indicator Z ω := by
  by_cases h : c < Z ω
  · simp [h]
  · simpa [h] using not_lt.1 h

/-- Hölder's inequality for the part of `Z` above a level. -/
theorem paleyZygmund_holder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEMeasurable Z P) {p q : ℝ} (hpq : p.HolderConjugate q) (c : ℝ≥0∞) :
    ∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P ≤
      (∫⁻ ω, Z ω ^ p ∂P) ^ (1 / p) * P {ω | c < Z ω} ^ (1 / q) := by
  /- The strict superlevel set of an a.e. measurable function is null measurable. -/
  have hAm : NullMeasurableSet {ω | c < Z ω} P := nullMeasurableSet_lt aemeasurable_const hZ
  have hg : AEMeasurable ({ω | c < Z ω}.indicator fun _ => (1 : ℝ≥0∞)) P :=
    aemeasurable_const.indicator₀ hAm
  have hmul : {ω | c < Z ω}.indicator Z = Z * {ω | c < Z ω}.indicator fun _ => 1 := by
    funext ω
    by_cases h : c < Z ω <;> simp [h]
  have hpow : ∀ ω, {ω | c < Z ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ^ q =
      {ω | c < Z ω}.indicator (fun _ => 1) ω := by
    intro ω
    by_cases h : c < Z ω
    · simp [h]
    · simp [h, hpq.symm.pos]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hZ hg
  simp_rw [hpow, lintegral_indicator_fun_one₀ hAm] at hHolder
  rwa [hmul]

/-- From `m ≤ θ m + X` conclude `(1 - θ) m ≤ X` in `ℝ≥0∞`. -/
theorem paleyZygmund_sub_le {θ m : ℝ} (hθ1 : θ < 1) (hθ0 : 0 ≤ θ) (hm : 0 < m) {X : ℝ≥0∞}
    (h : ENNReal.ofReal m ≤ ENNReal.ofReal (θ * m) + X) :
    ENNReal.ofReal ((1 - θ) * m) ≤ X := by
  rw [show ENNReal.ofReal m =
      ENNReal.ofReal (θ * m) + ENNReal.ofReal ((1 - θ) * m) by
    rw [← ENNReal.ofReal_add (mul_nonneg hθ0 hm.le) (mul_nonneg (sub_nonneg.2 hθ1.le) hm.le)]
    congr 1
    ring] at h
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h

/-- Raise the Hölder-type bound `a ≤ K^(1/p) y^(1/q)` to the conjugate power `q = p / (p - 1)`. -/
theorem paleyZygmund_rpow_step {p a K : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hK : 0 ≤ K) {y : ℝ≥0∞}
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal K ^ (1 / p) * y ^ (1 / (p / (p - 1)))) :
    ENNReal.ofReal (a ^ (p / (p - 1))) ≤ ENNReal.ofReal (K ^ (1 / (p - 1))) * y := by
  have hp1 := sub_pos.2 hp
  have hq := div_pos (lt_trans zero_lt_one hp) hp1
  have h1 := ENNReal.rpow_le_rpow h hq.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h1
  conv at h1 => rhs; lhs; rhs; equals 1 / (p - 1) => field_simp
  conv at h1 => rhs; rhs; rhs; equals 1 => field_simp
  rw [ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hK (one_div_nonneg.2 hp1.le),
    ENNReal.ofReal_rpow_of_nonneg ha hq.le] at h1
  exact h1

/-- Paley–Zygmund with a `p`-th moment: a lower bound `m` on the mean and an upper bound `K` on the
`p`-th moment give a quantitative lower bound on the probability of exceeding `θ m`. -/
theorem paley_zygmund_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ≥0∞) (hZ : AEMeasurable Z P) (p θ m K : ℝ) (hp : 1 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hm : 0 < m) (hK : 0 < K)
    (hmZ : ENNReal.ofReal m ≤ ∫⁻ ω, Z ω ∂P)
    (hKZ : ∫⁻ ω, Z ω ^ p ∂P ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (((1 - θ) * m) ^ (p / (p - 1)) / K ^ (1 / (p - 1))) ≤
      P {ω | ENNReal.ofReal (θ * m) < Z ω} := by
  have h6 := paleyZygmund_rpow_step hp (mul_nonneg (sub_nonneg.2 hθ1.le) hm.le) hK.le (by
    /- The mean of `Z` is at most the splitting level plus the integral of the part above it. -/
    have paleyZygmund_lintegral_le_add (c : ℝ≥0∞) :
        ∫⁻ ω, Z ω ∂P ≤ c + ∫⁻ ω, {ω | c < Z ω}.indicator Z ω ∂P := by
      refine le_of_le_of_eq (lintegral_mono (paleyZygmund_le_add_indicator Z c)) ?_
      simp
    refine (paleyZygmund_sub_le hθ1 hθ0 hm (hmZ.trans (paleyZygmund_lintegral_le_add (ENNReal.ofReal (θ * m))))).trans ((paleyZygmund_holder P Z hZ ((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl) _).trans ?_)
    exact mul_le_mul_left (ENNReal.rpow_le_rpow hKZ (one_div_nonneg.2 (lt_trans zero_lt_one hp).le)) _)
  exact ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hK _) ▸ ENNReal.div_le_of_le_mul' h6

/-! # Splitting Gaussian averages of antitone functions

For an antitone function `f` with values in `[0, 1]`, a Gaussian average of `f (y + γ w)` is at
most the Gaussian lower-tail probability `P {γ w < -u}` plus `f (y - u)`: off the tail event the
shift `γ w` is at least `-u`, and antitonicity compares `f (y + γ w)` with `f (y - u)`. Applying
this twice, together with the elementary bound `(s + t)^2 ≤ (1 + 1/ε) s^2 + (1 + ε) t^2`, controls
two nested Gaussian averages of `f`. -/

/-! ### Elementary and integrability lemmas -/

/-- A measurable function with values in `[0, 1]` is integrable for a finite measure. -/
theorem gaussianSplit_integrable_of_bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h1 y)

/-- The Gaussian lower-tail event `{w | γ w < -u}` is measurable. -/
theorem gaussianSplit_measurableSet_tail (γ u : ℝ) : MeasurableSet {w : ℝ | γ * w < -u} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-! ### The inner average -/

/-- The integrand of the inner Gaussian average is integrable. -/
theorem gaussianSplit_integrable_shift (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (γ : ℝ) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun w => f (y + γ * w)) (gaussianReal 0 v) :=
  gaussianSplit_integrable_of_bounds (hf.measurable.comp (by fun_prop)) (fun _ => hf0 _)
    (fun _ => hf1 _)

/-- The inner Gaussian average is nonnegative. -/
theorem gaussianSplit_inner_nonneg (f : ℝ → ℝ) (hf0 : ∀ y, 0 ≤ f y) (γ : ℝ) (v : ℝ≥0)
    (y : ℝ) : 0 ≤ ∫ w, f (y + γ * w) ∂gaussianReal 0 v :=
  integral_nonneg fun _ => hf0 _

/-- The inner Gaussian average is at most one. -/
theorem gaussianSplit_inner_le_one (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (γ : ℝ) (v : ℝ≥0) (y : ℝ) :
    ∫ w, f (y + γ * w) ∂gaussianReal 0 v ≤ 1 := by
  refine le_of_le_of_eq (integral_mono (gaussianSplit_integrable_shift f hf hf0 hf1 γ v y) (integrable_const _)
    fun _ => hf1 _) ?_
  simp

/-- The inner Gaussian average is antitone in the base point. -/
theorem gaussianSplit_inner_antitone (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (γ : ℝ) (v : ℝ≥0) :
    Antitone fun y => ∫ w, f (y + γ * w) ∂gaussianReal 0 v := by
  intro y₁ y₂ h
  exact integral_mono (gaussianSplit_integrable_shift f hf hf0 hf1 γ v y₂)
    (gaussianSplit_integrable_shift f hf hf0 hf1 γ v y₁) fun w => hf (by linarith)

/-- The inner Gaussian average is at most the lower-tail probability plus `f (y - u)`. -/
theorem gaussianSplit_inner_le (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, f y ≤ 1) (γ : ℝ) (v : ℝ≥0) (u y : ℝ) :
    ∫ w, f (y + γ * w) ∂gaussianReal 0 v ≤
      (gaussianReal 0 v {w | γ * w < -u}).toReal + f (y - u) := by
  have hB := gaussianSplit_measurableSet_tail γ u
  have hind : Integrable ({w : ℝ | γ * w < -u}.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v) :=
    (integrable_const 1).indicator hB
  refine le_of_le_of_eq (b := ∫ w, ({w : ℝ | γ * w < -u}.indicator 1 w + f (y - u)) ∂gaussianReal 0 v) ?_ ?_
  · have gaussianSplit_pointwise (γ u y w : ℝ) :
        f (y + γ * w) ≤ {w : ℝ | γ * w < -u}.indicator 1 w + f (y - u) := by
      by_cases hw : γ * w < -u
      · have hmem : w ∈ {w : ℝ | γ * w < -u} := hw
        rw [Set.indicator_of_mem hmem]
        have h1 := hf1 (y + γ * w)
        have h2 := hf0 (y - u)
        simp only [Pi.one_apply]
        linarith
      · have hnot : w ∉ {w : ℝ | γ * w < -u} := hw
        rw [Set.indicator_of_notMem hnot]
        simpa using hf (by linarith)
    exact integral_mono (gaussianSplit_integrable_shift f hf hf0 hf1 γ v y)
      (hind.add (integrable_const _)) (gaussianSplit_pointwise γ u y)
  simp [integral_add hind (integrable_const _), integral_indicator_one hB, integral_const,
    Measure.real]

/-! ### The outer average -/

/-- Abstract pointwise bound for the square of an antitone `[0, 1]`-valued function `ψ` that
satisfies `ψ (c - u) ≤ P + F`: on the tail event `{γ ξ < -u}` use `ψ ≤ 1`, and off it compare
`ψ (c + γ ξ)` with `ψ (c - u)`. -/
theorem gaussianSplit_sq_pointwise (ψ : ℝ → ℝ) (hψa : Antitone ψ) (hψ0 : ∀ y, 0 ≤ ψ y)
    (hψ1 : ∀ y, ψ y ≤ 1) (γ c u ε P F : ℝ) (hε : 0 < ε) (hψ : ψ (c - u) ≤ P + F) (ξ : ℝ) :
    ψ (c + γ * ξ) ^ 2 ≤
      {ξ : ℝ | γ * ξ < -u}.indicator 1 ξ + ((1 + ε) * F ^ 2 + (1 + 1 / ε) * P ^ 2) := by
  have hnn : 0 ≤ (1 + ε) * F ^ 2 + (1 + 1 / ε) * P ^ 2 := by positivity
  by_cases hξ : γ * ξ < -u
  · have hmem : ξ ∈ {ξ : ℝ | γ * ξ < -u} := hξ
    rw [Set.indicator_of_mem hmem]
    have hsq : ψ (c + γ * ξ) ^ 2 ≤ 1 := pow_le_one₀ (hψ0 _) (hψ1 _)
    simp only [Pi.one_apply]
    linarith
  · have gaussianSplit_sq_add_le : (P + F) ^ 2 ≤ (1 + 1 / ε) * P ^ 2 + (1 + ε) * F ^ 2 := by
      have h : 0 ≤ (P - ε * F) ^ 2 / ε := by positivity
      have h' : (1 + 1 / ε) * P ^ 2 + (1 + ε) * F ^ 2 - (P + F) ^ 2 = (P - ε * F) ^ 2 / ε := by
        field_simp
        ring
      linarith
    have hnot : ξ ∉ {ξ : ℝ | γ * ξ < -u} := hξ
    rw [Set.indicator_of_notMem hnot, zero_add]
    refine le_trans (pow_le_pow_left₀ (hψ0 _) ((hψa (by linarith)).trans hψ) 2) ?_
    refine le_of_le_of_eq (gaussianSplit_sq_add_le) ?_
    ring

/-- Two nested Gaussian averages of an antitone function bounded by one: away from Gaussian
lower-tail events of size `u` in each average, the shifts are at least `-u`. -/
theorem gaussianSplit_two_branch
    (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (γ : ℝ) (v₁ v₂ : ℝ≥0) (x a u ε : ℝ) (hε : 0 < ε) :
    (∫ ξ, (∫ w, f (x + a + γ * ξ + γ * w) ∂gaussianReal 0 v₂) ^ 2 ∂gaussianReal 0 v₁) ≤
      (gaussianReal 0 v₁ {ξ | γ * ξ < -u}).toReal +
        (1 + ε) * f (x + a - 2 * u) ^ 2 +
        (1 + 1 / ε) * ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal) ^ 2 := by
  have hB := gaussianSplit_measurableSet_tail γ u
  have hmeas :=
    ((gaussianSplit_inner_antitone f hf hf0 hf1 γ v₂).measurable.comp
      (by fun_prop : Measurable fun ξ : ℝ => x + a + γ * ξ)).pow_const 2
  have hind : Integrable ({ξ : ℝ | γ * ξ < -u}.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v₁) :=
    (integrable_const 1).indicator hB
  refine le_of_le_of_eq (b := ∫ ξ, ({ξ : ℝ | γ * ξ < -u}.indicator 1 ξ +
    ((1 + ε) * f (x + a - 2 * u) ^ 2 +
      (1 + 1 / ε) * (gaussianReal 0 v₂ {w | γ * w < -u}).toReal ^ 2)) ∂gaussianReal 0 v₁) ?_ ?_
  · have gaussianSplit_outer_pointwise (ξ : ℝ) :
        (∫ w, f (x + a + γ * ξ + γ * w) ∂gaussianReal 0 v₂) ^ 2 ≤
          {ξ : ℝ | γ * ξ < -u}.indicator 1 ξ +
            ((1 + ε) * f (x + a - 2 * u) ^ 2 +
              (1 + 1 / ε) * (gaussianReal 0 v₂ {w | γ * w < -u}).toReal ^ 2) := gaussianSplit_sq_pointwise _
      (gaussianSplit_inner_antitone f hf hf0 hf1 γ v₂)
      (gaussianSplit_inner_nonneg f hf0 γ v₂) (gaussianSplit_inner_le_one f hf hf0 hf1 γ v₂)
      γ (x + a) u ε _ _ hε (by
        have h := gaussianSplit_inner_le f hf hf0 hf1 γ v₂ u (x + a - u)
        have h2 : x + a - u - u = x + a - 2 * u := by ring
        rwa [h2] at h) ξ
    exact integral_mono (gaussianSplit_integrable_of_bounds hmeas (fun _ => sq_nonneg _) fun ξ =>
      pow_le_one₀ (gaussianSplit_inner_nonneg f hf0 γ v₂ _)
        (gaussianSplit_inner_le_one f hf hf0 hf1 γ v₂ _)) (hind.add (integrable_const _))
      (gaussianSplit_outer_pointwise)
  trans (gaussianReal 0 v₁ {ξ | γ * ξ < -u}).toReal +
    ((1 + ε) * f (x + a - 2 * u) ^ 2 +
      (1 + 1 / ε) * (gaussianReal 0 v₂ {w | γ * w < -u}).toReal ^ 2)
  · simp [integral_add hind (integrable_const _), integral_indicator_one hB, integral_const,
      Measure.real]
  ring

/-! # Quadratic small-deviation recursions

Two pure real-analysis lemmas about antitone nonnegative functions `G` satisfying a quadratic
recursion `G x ≤ error x + B * G (κ * x - c₀) ^ 2`. If the error vanishes and `G` is eventually
small enough, then `G` tends to zero. If the error is Gaussian and the contraction ratio `κ`
exceeds one half, then `G` decays like a stretched exponential `exp (-d * x ^ β)` with `β > 1`. -/

/-- If an antitone nonnegative function satisfies a quadratic recursion with vanishing error and
is eventually below `L` with `L * B < 1`, then it tends to zero. -/
theorem quadRec_tendsto_zero
    (G a : ℝ → ℝ) (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x)
    (κ c₀ B x₀ L : ℝ) (hκ : 0 < κ) (hB : 0 < B) (hL : L * B < 1)
    (ha : Tendsto a atTop (𝓝 0))
    (hrec : ∀ x, x₀ ≤ x → G x ≤ a x + B * G (κ * x - c₀) ^ 2)
    (hsmall : ∀ᶠ x in atTop, G x ≤ L) :
    Tendsto G atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range G) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hG0 x⟩
  have htend := tendsto_atTop_ciInf hG hbdd
  set g : ℝ := ⨅ x, G x
  have hcomp := htend.comp (by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c₀) (tendsto_id.const_mul_atTop hκ))
  have hineq :=
    le_of_tendsto_of_tendsto htend (ha.add ((hcomp.pow 2).const_mul B)) (eventually_atTop.2 ⟨x₀, hrec⟩)
  have hBg : B * g < 1 := by
    have : B * g ≤ B * L := mul_le_mul_of_nonneg_left (by
      obtain ⟨x, hx⟩ := hsmall.exists
      exact (ciInf_le hbdd x).trans hx) hB.le
    linarith
  have hg_nonpos : g ≤ 0 := by
    by_contra hpos
    have := mul_pos (not_le.1 hpos) (sub_pos.2 hBg)
    linarith
  rw [le_antisymm hg_nonpos (le_ciInf hG0)] at htend
  exact htend

/-- A contraction ratio above one half allows an exponent `β ∈ (1, 2)` with `2 k ^ β > 1`. -/
theorem quadRec_exists_beta (k : ℝ) (hk : 1 / 2 < k) :
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧ 1 < 2 * k ^ β := by
  have hk0 : 0 < k := lt_trans (by norm_num) hk
  have hcont : ContinuousAt (fun β : ℝ => 2 * k ^ β) 1 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hk0.ne')
  have h1 : ∀ᶠ β in 𝓝 (1 : ℝ), 1 < 2 * k ^ β := by
    refine hcont.eventually (lt_mem_nhds ?_)
    simp only [Real.rpow_one]
    linarith
  have h2 : ∀ᶠ β in 𝓝 (1 : ℝ), β < 2 := eventually_lt_nhds (by norm_num)
  have h3 : ∀ᶠ β in 𝓝[>] (1 : ℝ), (1 < 2 * k ^ β ∧ β < 2) ∧ 1 < β :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ3⟩ := h3.exists
  grind

/-- Replacing the shifted argument `κ x - c₀` by `k x` for a smaller ratio `k < κ`. -/
theorem quadRec_shift_recursion
    (G : ℝ → ℝ) (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x)
    (A B c κ k c₀ x₀ : ℝ) (hB : 0 ≤ B) (hkκ : k < κ)
    (hrec : ∀ x, x₀ ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (κ * x - c₀) ^ 2) :
    ∀ x, max x₀ (|c₀| / (κ - k)) ≤ x →
      G x ≤ A * Real.exp (-c * x ^ 2) + B * G (k * x) ^ 2 := by
  intro x hx
  have hc₀ : c₀ ≤ (κ - k) * x := by
    have h1 := (div_le_iff₀ (sub_pos.2 hkκ)).1 ((le_max_right _ _).trans hx)
    have h2 := le_abs_self c₀
    linarith
  have hle : k * x ≤ κ * x - c₀ := by linarith
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 _) (hG hle) 2) hB
  have h4 := hrec x ((le_max_left _ _).trans hx)
  linarith

/-- The Gaussian error term is at most half of the target bound once `d ≤ c / 2` and the scale
`Z` is large. -/
theorem quadRec_gaussian_step (A c d β Z x : ℝ) (hA : 0 ≤ A) (hd : 0 ≤ d) (hβ : β ≤ 2)
    (hdc : d ≤ c / 2) (hZ : 1 ≤ Z) (hZx : Z ≤ x)
    (hAZ : A * Real.exp (-(c / 2) * Z ^ 2) ≤ 1 / 2) :
    A * Real.exp (-c * x ^ 2) ≤ 1 / 2 * Real.exp (-d * x ^ β) := by
  have hZ0 := zero_le_one.trans hZ
  have h1 : x ^ β ≤ x ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (hZ.trans hZx) hβ
    rwa [Real.rpow_two] at this
  have h2 :=
    (mul_le_mul_of_nonneg_left h1 hd).trans (mul_le_mul_of_nonneg_right hdc (sq_nonneg x))
  have h3' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ0 hZx 2) (hd.trans hdc)
  trans A * (Real.exp (-(c / 2) * Z ^ 2) * Real.exp (-d * x ^ β))
  · exact mul_le_mul_of_nonneg_left (by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      linarith) hA
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hAZ (Real.exp_nonneg _))
  ring

/-- A Gaussian tail estimate for large scales. -/
theorem quadRec_gaussian_tail (A c Z : ℝ) (hc : 0 < c) (hZ : 1 ≤ Z) (hAZ : 4 * A / c ≤ Z) :
    A * Real.exp (-(c / 2) * Z ^ 2) ≤ 1 / 2 := by
  have h1 := (div_le_iff₀ hc).1 hAZ
  have h2 : Z ≤ Z ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : c / 2 * Z ^ 2 ≤ Real.exp (c / 2 * Z ^ 2) := by
    have := Real.add_one_le_exp (c / 2 * Z ^ 2)
    linarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- The inductive core: if the bound `G x ≤ exp (-d * x ^ β)` holds on `[Y, Z]` with `Y = k * Z`,
and the error terms are absorbed beyond `Z`, then it propagates to all `x ≥ Y`. -/
theorem quadRec_core
    (G : ℝ → ℝ) (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x)
    (A B c k β d h ℓ Y Z : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (hβ : 0 ≤ β) (hd : 0 < d)
    (hh : 0 < h) (hkβ : 2 * k ^ β = 1 + h) (hB : B * Real.exp (-ℓ) ≤ 1 / 2) (hB0 : 0 ≤ B)
    (hY : 0 < Y) (hYZ : k * Z = Y)
    (hrec : ∀ x, Y ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (k * x) ^ 2)
    (hGY : G Y ≤ Real.exp (-d * Z ^ β)) (hℓ : ℓ ≤ h * d * Z ^ β)
    (hgauss : ∀ x, Z ≤ x → A * Real.exp (-c * x ^ 2) ≤ 1 / 2 * Real.exp (-d * x ^ β)) :
    ∀ x, Y ≤ x → G x ≤ Real.exp (-d * x ^ β) := by
  have hZ0 : 0 < Z := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hk0.le (not_lt.1 hneg)
    linarith
  have hbase : ∀ x, Y ≤ x → x ≤ Z → G x ≤ Real.exp (-d * x ^ β) := by
    intro x hYx hxZ
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hY.le.trans hYx) hxZ hβ) hd.le
    refine le_trans (hG hYx) ?_
    exact le_trans hGY (Real.exp_le_exp.2 (by linarith))
  have hstep : ∀ x, Z ≤ x → G (k * x) ≤ Real.exp (-d * (k * x) ^ β) →
      G x ≤ Real.exp (-d * x ^ β) := by
    intro x hZx hGkx
    have hYx := (hYZ.symm ▸ mul_le_of_le_one_left hZ0.le hk1.le).trans hZx
    have h2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 _) hGkx 2) hB0
    /- Squaring the bound at the contracted point `k x` leaves at most half of the target bound at
`x`, once `x` is beyond the scale `Z`. -/
    have h3 : B * Real.exp (-d * (k * x) ^ β) ^ 2 ≤ 1 / 2 * Real.exp (-d * x ^ β) := by
      trans B * (Real.exp (-d * x ^ β) * Real.exp (-ℓ))
      · conv_lhs => arg 2; equals Real.exp (-d * x ^ β) * Real.exp (-(h * d * x ^ β)) =>
          rw [Real.mul_rpow hk0.le (hZ0.le.trans hZx), pow_two, ← Real.exp_add, ← Real.exp_add]
          congr 1
          linear_combination (-d * x ^ β) * hkβ
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
          apply Real.exp_le_exp.2
          have : h * d * Z ^ β ≤ h * d * x ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZ0.le hZx hβ) (mul_nonneg hh.le hd.le)
          linarith) (Real.exp_nonneg _)) hB0
      refine le_of_eq_of_le (b := (B * Real.exp (-ℓ)) * Real.exp (-d * x ^ β)) ?_ ?_
      · ring
      exact mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)
    have h4 := hgauss x hZx
    have h5 := hrec x hYx
    linarith
  have key : ∀ n : ℕ, ∀ x, Y ≤ x → x ≤ Z * k⁻¹ ^ n → G x ≤ Real.exp (-d * x ^ β) := by
    intro n
    induction n with
    | zero =>
      intro x hYx hxZ
      exact hbase x hYx (by simpa using hxZ)
    | succ n ih =>
      intro x hYx hxZ
      by_cases hZx : x ≤ Z
      · exact hbase x hYx hZx
      · refine hstep x (not_le.1 hZx).le (ih (k * x) ?_ ?_)
        · bound
        · refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hxZ hk0.le) ?_
          rw [pow_succ]
          field_simp
  intro x hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / Z) ((one_lt_inv₀ hk0).2 hk1)
  refine key n x hx ?_
  have := (div_lt_iff₀ hZ0).1 hn
  linarith

/-- A quadratic recursion with a Gaussian error term and contraction ratio above one half
upgrades decay to zero into stretched-exponential decay. -/
theorem quadRec_stretched_exp
    (G : ℝ → ℝ) (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x)
    (hlim : Tendsto G atTop (𝓝 0))
    (κ c₀ A B c x₀ : ℝ) (hκ : 1 / 2 < κ) (hκ1 : κ < 1) (hA : 0 ≤ A) (hB : 0 < B)
    (hc : 0 < c)
    (hrec : ∀ x, x₀ ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (κ * x - c₀) ^ 2) :
    ∃ C d β : ℝ, 0 < d ∧ 1 < β ∧ ∀ x, 0 ≤ x → G x ≤ C * Real.exp (-d * x ^ β) := by
  -- an intermediate contraction ratio `k` with `1 / 2 < k < κ`
  obtain ⟨k, hk_lo, hk_hi⟩ : ∃ k : ℝ, 1 / 2 < k ∧ k < κ :=
    ⟨(κ + 1 / 2) / 2, by linarith, by linarith⟩
  have hk1 : k < 1 := lt_trans hk_hi hκ1
  have hk0 : 0 < k := lt_trans (by norm_num) hk_lo
  -- the exponent `β` and the gap `h = 2 k ^ β - 1`
  obtain ⟨β, hβ1, hβ2, hβk⟩ := quadRec_exists_beta k hk_lo
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = 2 * k ^ β - 1 := ⟨_, rfl⟩
  have hh : 0 < h := by linarith
  have hkβ : 2 * k ^ β = 1 + h := by rw [hh_def]; ring
  -- the constant `ℓ ≥ 1` with `B * exp (-ℓ) ≤ 1 / 2`
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℝ, ℓ = max 1 (2 * B) := ⟨_, rfl⟩
  have hℓ1 := hℓ_def ▸ le_max_left _ _
  have hℓ2B := hℓ_def ▸ le_max_right _ _
  have hB' : B * Real.exp (-ℓ) ≤ 1 / 2 := by
    have h1 := Real.add_one_le_exp ℓ
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos ℓ)]
    linarith
  -- the starting point `Y`
  have hev : ∀ᶠ Y in atTop,
      (max x₀ (|c₀| / (κ - k)) ≤ Y ∧ 1 ≤ Y ∧ 2 * ℓ / (c * h) ≤ Y ∧ 4 * A / c ≤ Y) ∧
        G Y < Real.exp (-(ℓ / h)) := by
    refine Eventually.and ?_ (hlim.eventually (eventually_lt_nhds (Real.exp_pos _)))
    exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨Y, ⟨hY1, hY2, hY3, hY4⟩, hGY⟩ := hev.exists
  obtain ⟨Z, hYZ⟩ : ∃ Z : ℝ, k * Z = Y := ⟨Y / k, by field_simp⟩
  have hZ0 : 0 < Z := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hk0.le (not_lt.1 hneg)
    linarith
  have hYZ' := hYZ.symm ▸ mul_le_of_le_one_left hZ0.le hk1.le
  have hZ1 := hY2.trans hYZ'
  have hZβ0 := Real.rpow_pos_of_pos hZ0 β
  -- the rate `d`
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = ℓ / (h * Z ^ β) := ⟨_, rfl⟩
  have hd := hd_def ▸ div_pos (lt_of_lt_of_le one_pos hℓ1) (mul_pos hh hZβ0)
  have hdZ : d * Z ^ β = ℓ / h := by
    rw [hd_def]
    field_simp
  have hℓ' : ℓ ≤ h * d * Z ^ β := by
    have : h * d * Z ^ β = ℓ := by
      rw [mul_assoc, hdZ]
      field_simp
    exact this.ge
  have hdc : d ≤ c / 2 := by
    have h2ℓ := (div_le_iff₀ (mul_pos hc hh)).1 hY3
    have h3 :=
      mul_le_mul_of_nonneg_right (hYZ'.trans (Real.self_le_rpow_of_one_le hZ1 hβ1.le)) (mul_pos hc hh).le
    rw [hd_def, div_le_iff₀ (mul_pos hh hZβ0)]
    linarith
  have hGY' : G Y ≤ Real.exp (-d * Z ^ β) := by
    have : -d * Z ^ β = -(ℓ / h) := by rw [neg_mul, hdZ]
    exact this ▸ hGY.le
  have hcore := quadRec_core G hG hG0 A B c k β d h ℓ Y Z hk0 hk1 (by linarith) hd hh hkβ hB'
    hB.le (lt_of_lt_of_le one_pos hY2) hYZ (fun x hx => quadRec_shift_recursion G hG hG0 A B c κ k c₀ x₀ hB.le hk_hi hrec x (hY1.trans hx)) hGY' hℓ' (fun x hx =>
      quadRec_gaussian_step A c d β Z x hA hd.le hβ2.le hdc hZ1 hx
        (quadRec_gaussian_tail A c Z hc hZ1 (hY4.trans hYZ')))
  -- the constant `C`
  refine ⟨max 1 (G 0 * Real.exp (d * Y ^ β)), d, β, hd, hβ1, ?_⟩
  intro x hx
  by_cases hxY : Y ≤ x
  · refine le_trans (hcore x hxY) ?_
    refine le_of_eq_of_le (one_mul _).symm ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · have h1 : x ^ β ≤ Y ^ β := Real.rpow_le_rpow hx (not_le.1 hxY).le (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    have h3 : Real.exp (-d * Y ^ β) ≤ Real.exp (-d * x ^ β) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : G 0 * Real.exp (d * Y ^ β) ≤ max 1 (G 0 * Real.exp (d * Y ^ β)) :=
      le_max_right _ _
    refine le_trans (hG hx) ?_
    refine le_of_eq_of_le ?_ (mul_le_mul h4 h3 (Real.exp_nonneg _)
      ((mul_nonneg (hG0 0) (Real.exp_nonneg _)).trans h4))
    have : d * Y ^ β + -d * Y ^ β = 0 := by ring
    rw [mul_assoc, ← Real.exp_add, this, Real.exp_zero, mul_one]

/-! # Negative moments from stretched-exponential small-ball tails

If the small-ball probabilities satisfy `P {m ≤ e^{-x}} ≤ C exp (-d x^β)` for every `x ≥ 0` with
`d > 0` and `β > 1`, then every negative moment `∫ m^(-q) dP` is finite, with a bound depending
only on `C, d, β, q`. The proof is a discrete layer cake: `m^(-q)` is dominated by `1` plus the sum
over `n` of `e^{q (n+1)}` times the indicator of `{m ≤ e^{-n}}`, and the resulting series
`∑ e^{q (n+1)} exp (-d n^β)` converges because `β > 1`. -/

/-! ### The pointwise layer-cake bound -/

/-- The `n`-th layer of the discrete layer cake: the weight `e^{q (n+1)}` on the level set
`{w ≤ e^{-n}}`. -/
def stretchedTail_layer (q : ℝ) (n : ℕ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  {w : ℝ≥0∞ | w ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))}.indicator
    (fun _ => ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1)))) v

/-- On its level set a layer equals its weight. -/
theorem stretchedTail_layer_of_le (q : ℝ) (n : ℕ) {v : ℝ≥0∞}
    (hv : v ≤ ENNReal.ofReal (Real.exp (-n))) :
    stretchedTail_layer q n v = ENNReal.ofReal (Real.exp (q * (n + 1))) :=
  Set.indicator_of_mem (s := {w : ℝ≥0∞ | w ≤ ENNReal.ofReal (Real.exp (-n))}) hv _

/-- A real number `r ∈ (0, 1]` lies in some level `r ≤ e^{-n}` with `r^(-q) ≤ e^{q (n+1)}`. -/
theorem stretchedTail_exists_level (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ n : ℕ, r ≤ Real.exp (-n) ∧ r ^ (-q) ≤ Real.exp (q * (n + 1)) := by
  refine ⟨⌊-Real.log r⌋₊, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ (Real.exp_le_exp.2 (neg_le_neg (Nat.floor_le (by
      have : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
      linarith))))
    rw [neg_neg, Real.exp_log hr]
  · have h2 : -Real.log r < (⌊-Real.log r⌋₊) + 1 := Nat.lt_floor_add_one _
    refine le_of_eq_of_le (b := Real.exp (-Real.log r * q)) ?_ ?_
    · rw [Real.rpow_def_of_pos hr]; congr 1; ring
    apply Real.exp_le_exp.2
    rw [mul_comm q]
    gcongr

/-- Pointwise layer-cake bound: `v ^ (-q)` is at most `1` plus the weighted indicators of the
levels `{w ≤ e^{-n}}`. -/
theorem stretchedTail_rpow_neg_le (q : ℝ) (hq : 0 < q) (v : ℝ≥0∞) :
    v ^ (-q) ≤ 1 + ∑' n : ℕ, stretchedTail_layer q n v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have hsum : ∑' n : ℕ, stretchedTail_layer q n 0 = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
      refine ENNReal.tsum_le_tsum fun n => ?_
      exact stretchedTail_layer_of_le q n zero_le ▸ (by
          simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))
    simp [hsum, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hq)]
  rcases eq_or_ne v ⊤ with rfl | hvt
  · exact ENNReal.top_rpow_of_neg (neg_lt_zero.2 hq) ▸ zero_le
  · by_cases hv1 : 1 ≤ v
    · exact (ENNReal.rpow_le_one_of_one_le_of_neg hv1 (neg_lt_zero.2 hq)).trans le_self_add
    · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r = v :=
        ⟨v.toReal, ENNReal.toReal_pos hv0 hvt, ENNReal.ofReal_toReal hvt⟩
      obtain ⟨n, hn1, hn2⟩ := stretchedTail_exists_level q hq r hr (ENNReal.ofReal_lt_one.1 (not_le.1 hv1)).le
      rw [ENNReal.ofReal_rpow_of_pos hr]
      refine le_trans (ENNReal.ofReal_le_ofReal hn2) ?_
      refine le_of_eq_of_le (stretchedTail_layer_of_le q n (ENNReal.ofReal_le_ofReal hn1)).symm ?_
      exact le_trans (ENNReal.le_tsum (f := (stretchedTail_layer q · (ENNReal.ofReal r))) n) le_add_self

/-! ### Integration of the layer cake -/

/-- The integral of the `n`-th layer composed with `m` is its weight times the small-ball
probability `P {m ≤ e^{-n}}`. -/
theorem stretchedTail_lintegral_layer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : Ω → ℝ≥0∞) (hm : AEMeasurable m P) (q : ℝ) (n : ℕ) :
    ∫⁻ ω, stretchedTail_layer q n (m ω) ∂P =
      ENNReal.ofReal (Real.exp (q * (n + 1))) *
        P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-n))} := by
  have hs : NullMeasurableSet {ω | m ω ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))} P :=
    hm.nullMeasurable measurableSet_Iic
  rw [← lintegral_indicator_const₀ hs]
  rfl

/-- The negative moment is at most `1` plus the weighted small-ball probabilities. -/
theorem stretchedTail_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : Ω → ℝ≥0∞) (hm : AEMeasurable m P) (q : ℝ) (hq : 0 < q) :
    ∫⁻ ω, m ω ^ (-q) ∂P ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (q * (n + 1))) *
      P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-n))} := by
  /- Each layer composed with an almost everywhere measurable `m` is almost everywhere
measurable. -/
  have stretchedTail_aemeasurable_layer (n : ℕ) :
      AEMeasurable (fun ω => stretchedTail_layer q n (m ω)) P := (measurable_const.indicator measurableSet_Iic).comp_aemeasurable hm
  refine le_of_le_of_eq (lintegral_mono fun ω => stretchedTail_rpow_neg_le q hq _) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (stretchedTail_aemeasurable_layer)]
  simp_rw [stretchedTail_lintegral_layer P m hm q]

/-! ### Summability of the stretched-exponential series -/

/-- The `n`-th term of the dominating series: `e^{q (n+1)} * (max C 0 * exp (-d n^β))`. -/
def stretchedTail_term (C d β q : ℝ) (n : ℕ) : ℝ :=
  Real.exp (q * ((n : ℝ) + 1)) * (max C 0 * Real.exp (-d * (n : ℝ) ^ β))

/-- The terms of the dominating series are nonnegative. -/
theorem stretchedTail_term_nonneg (C d β q : ℝ) (n : ℕ) : 0 ≤ stretchedTail_term C d β q n :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)

/-- Since `β > 1`, the exponent `q (n+1) - d n^β` is eventually at most `-n`. -/
theorem stretchedTail_eventually_exponent_le (d β q : ℝ) (hd : 0 < d) (hβ : 1 < β) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, q * (n + 1) + -d * n ^ β ≤ -n := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hβ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop ((2 * q + 1) / d), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1'
  have h1 : 2 * q + 1 ≤ d * (n : ℝ) ^ (β - 1) := by
    rw [div_le_iff₀ hd] at hn
    linarith
  have h2 : (2 * q + 1) * n ≤ d * (n : ℝ) ^ β := by
    conv_rhs => arg 2; equals (n : ℝ) ^ (β - 1) * n =>
      have h := Real.rpow_add_one hn0.ne' (β - 1)
      rwa [sub_add_cancel] at h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hn0.le
  have h3 := le_mul_of_one_le_right hq.le hn1'
  linarith

/-! ### The main bound -/

/-- The tail hypothesis at level `n` bounds the `n`-th weighted probability by the `n`-th term of
the dominating series. -/
theorem stretchedTail_term_le (C d β q : ℝ) (n : ℕ) {p : ℝ≥0∞}
    (hp : p ≤ ENNReal.ofReal (C * Real.exp (-d * n ^ β))) :
    ENNReal.ofReal (Real.exp (q * (n + 1))) * p ≤
      ENNReal.ofReal (stretchedTail_term C d β q n) := by
  refine le_trans (mul_le_mul_right hp _) ?_
  rw [(ENNReal.ofReal_mul (Real.exp_pos _).le).symm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  bound

/-- A stretched-exponential bound on small-ball probabilities gives every negative moment, with a
bound depending only on the tail constants and the order. -/
theorem lintegral_rpow_neg_le_of_stretched_tail
    (C d β q : ℝ) (hd : 0 < d) (hβ : 1 < β) (hq : 0 < q) :
    ∃ K : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (m : Ω → ℝ≥0∞), AEMeasurable m P →
      (∀ x : ℝ, 0 ≤ x → P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-x))} ≤
        ENNReal.ofReal (C * Real.exp (-d * x ^ β))) →
      ∫⁻ ω, m ω ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  /- The dominating series is summable; this is where `β > 1` enters. -/
  have stretchedTail_summable : Summable (stretchedTail_term C d β q) := by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun n => max C 0 * Real.exp (-n)) (Real.summable_exp_neg_nat.mul_left _) ?_
    filter_upwards [stretchedTail_eventually_exponent_le d β q hd hβ hq] with n hn
    rw [Real.norm_of_nonneg (stretchedTail_term_nonneg C d β q n)]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hn) (le_max_right _ _))
    rw [stretchedTail_term, Real.exp_add]
    ring
  refine ⟨1 + ∑' n : ℕ, stretchedTail_term C d β q n, ?_⟩
  intro Ω _ P _ m hm htail
  refine le_trans (stretchedTail_lintegral_le P m hm q hq) ?_
  rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg (stretchedTail_term_nonneg C d β q)),
    ENNReal.ofReal_tsum_of_nonneg (stretchedTail_term_nonneg C d β q) (stretchedTail_summable),
    ENNReal.ofReal_one]
  exact add_le_add_right (ENNReal.tsum_le_tsum fun n =>
    stretchedTail_term_le C d β q n (htail _ (Nat.cast_nonneg n))) _

/-! # Laplace transforms of independent sums on a triple product

On `Ω × Ω × ℝ` with the product law `P ⊗ (P ⊗ N)`, the Laplace transform of `m₁ q.1 + m₂ q.2.1`
at a level depending on the scalar coordinate `q.2.2` is the `N`-average of the product of the two
Laplace transforms. This is the independence step of the two-branch inequality. -/

theorem laplaceProduct_integrand_bound (s m : ℝ) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    ‖Real.exp (-s * m)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Independence on a triple product factors the Laplace transform of a sum. -/
theorem integral_prod_prod_exp_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Measure ℝ) [IsProbabilityMeasure N]
    (m₁ m₂ : Ω → ℝ) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hm₁0 : ∀ ω, 0 ≤ m₁ ω) (hm₂0 : ∀ ω, 0 ≤ m₂ ω)
    (s : ℝ → ℝ) (hs : Measurable s) (hs0 : ∀ ξ, 0 ≤ s ξ) :
    ∫ q, Real.exp (-s q.2.2 * m₁ q.1) * Real.exp (-s q.2.2 * m₂ q.2.1) ∂P.prod (P.prod N) =
      ∫ ξ, (∫ ω, Real.exp (-s ξ * m₁ ω) ∂P) * (∫ ω, Real.exp (-s ξ * m₂ ω) ∂P) ∂N := by
  -- integrability of the bounded measurable integrands on the products
  have hf₂ : Measurable (fun p : Ω × ℝ => Real.exp (-s p.2 * m₂ p.1)) := by
    fun_prop
  have hb₁ : ∀ p : Ω × ℝ, ‖Real.exp (-s p.2 * m₁ p.1)‖ ≤ 1 :=
    fun p => laplaceProduct_integrand_bound _ _ (hs0 _) (hm₁0 _)
  have hb₂ : ∀ p : Ω × ℝ, ‖Real.exp (-s p.2 * m₂ p.1)‖ ≤ 1 :=
    fun p => laplaceProduct_integrand_bound _ _ (hs0 _) (hm₂0 _)
  -- first Fubini step over `q.1`
  rw [integral_prod _ (by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
    · fun_prop
    · simpa using le_of_le_of_eq (mul_le_mul (hb₁ (q.1, q.2.2)) (hb₂ _) (norm_nonneg _) zero_le_one) (one_mul 1))]
  -- inner Fubini step over `(q.2.1, q.2.2)`, swapping to integrate `q.2.1` first
  have hinner : ∀ ω₁ : Ω, (∫ p : Ω × ℝ, Real.exp (-s p.2 * m₁ ω₁) * Real.exp (-s p.2 * m₂ p.1)
      ∂P.prod N) = ∫ ξ, Real.exp (-s ξ * m₁ ω₁) * ∫ ω, Real.exp (-s ξ * m₂ ω) ∂P ∂N := by
    intro ω₁
    rw [integral_prod_symm _ (by
      refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
      · fun_prop
      · simpa using le_of_le_of_eq (mul_le_mul (hb₁ (ω₁, p.2)) (hb₂ p) (norm_nonneg _) zero_le_one) (one_mul 1))]
    apply integral_congr_ae
    filter_upwards [] with ξ
    exact integral_const_mul _ _
  simp_rw [hinner]
  -- swap the remaining two integrals
  have hH : Integrable (fun p : Ω × ℝ =>
      Real.exp (-s p.2 * m₁ p.1) * ∫ ω, Real.exp (-s p.2 * m₂ ω) ∂P) (P.prod N) := by
    have hL : Measurable (fun ξ => ∫ ω, Real.exp (-s ξ * m₂ ω) ∂P) := by
      have := hf₂.stronglyMeasurable.integral_prod_left' (μ := P)
      exact this.measurable
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine (Measurable.mul ?_ (hL.comp measurable_snd)).aestronglyMeasurable
      fun_prop
    · rw [norm_mul]
      have hint : ‖∫ ω, Real.exp (-s p.2 * m₂ ω) ∂P‖ ≤ 1 := by
        refine le_of_le_of_eq (norm_integral_le_of_norm_le (integrable_const 1)
          (Filter.Eventually.of_forall fun ω => hb₂ (ω, p.2))) ?_
        simp
      bound
  rw [integral_integral_swap hH]
  apply integral_congr_ae
  filter_upwards [] with ξ
  exact integral_mul_const _ _

/-! # Independent copies of a Gaussian field glued along a set

The comparison field for the two-branch small-deviation step uses two independent copies of a
Gaussian field, one on a measurable set `A` and one on its complement, together with an
independent common Gaussian scalar. Its covariance is the original covariance inside each piece,
zero across the pieces, plus the variance of the scalar; its Wick mass factors as the scalar
exponential times the sum of the two independent piece masses. -/

/-- Coordinatewise rescaling preserves centered joint Gaussianity. -/
theorem isCenteredJointlyGaussian_coord_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z) (b : ι → ℝ) :
    IsCenteredJointlyGaussian P (fun ω i => b i * Z ω i) := by
  refine ⟨hZ.1, fun i => (hZ.2.1 i).const_mul (b i), fun a => ?_⟩
  have heq : (fun ω => ∑ i, a i * (b i * Z ω i)) = fun ω => ∑ i, (a i * b i) * Z ω i := by
    funext ω
    exact Finset.sum_congr rfl (fun i _ => by ring)
  exact heq ▸ hZ.2.2 (fun i => a i * b i)

/-- Independent centered jointly Gaussian families on two factors add to a centered jointly
Gaussian family on the product. -/
theorem isCenteredJointlyGaussian_prod_add {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype ι] (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (Z₁ : Ω₁ → ι → ℝ) (Z₂ : Ω₂ → ι → ℝ)
    (h₁ : IsCenteredJointlyGaussian P₁ Z₁) (h₂ : IsCenteredJointlyGaussian P₂ Z₂) :
    IsCenteredJointlyGaussian (P₁.prod P₂) (fun q i => Z₁ q.1 i + Z₂ q.2 i) := by
  have := h₁.1
  have := h₂.1
  refine ⟨inferInstance, fun i => ?_, fun a => ?_⟩
  · exact ((h₁.2.1 i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
      ((h₂.2.1 i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  · obtain ⟨hm₁, v₁, hv₁⟩ := h₁.2.2 a
    obtain ⟨hm₂, v₂, hv₂⟩ := h₂.2.2 a
    let U : Ω₁ → ℝ := fun ω => ∑ i, a i * Z₁ ω i
    let V : Ω₂ → ℝ := fun ω => ∑ i, a i * Z₂ ω i
    rw [show (fun q : Ω₁ × Ω₂ => ∑ i, a i * (Z₁ q.1 i + Z₂ q.2 i)) =
      fun q => U q.1 + V q.2 by
      funext q
      simp only [U, V, mul_add, Finset.sum_add_distrib]]
    refine ⟨(hm₁.comp_fst P₂).add (hm₂.comp_snd P₁), ⟨v₁ + v₂, ?_⟩⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hm₁.aemeasurable hm₂.aemeasurable) ((⟨hm₁.aemeasurable, hv₁⟩ : HasLaw U (gaussianReal 0 v₁) P₁).comp
      (measurePreserving_fst (μ := P₁) (ν := P₂)).hasLaw) ((⟨hm₂.aemeasurable, hv₂⟩ : HasLaw V (gaussianReal 0 v₂) P₂).comp
      (measurePreserving_snd (μ := P₁) (ν := P₂)).hasLaw)
    rw [zero_add] at h
    exact h

/-- The mixed second moment of independent sums of square-integrable variables on a product is
the sum of the factor mixed second moments, as soon as the first-factor variables are centered. -/
theorem gaussianCovariance_prod_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (U₁ V₁ : Ω₁ → ℝ) (U₂ V₂ : Ω₂ → ℝ)
    (hU₁ : MemLp U₁ 2 P₁) (hV₁ : MemLp V₁ 2 P₁) (hU₂ : MemLp U₂ 2 P₂) (hV₂ : MemLp V₂ 2 P₂)
    (hU₁0 : ∫ ω, U₁ ω ∂P₁ = 0) (hV₁0 : ∫ ω, V₁ ω ∂P₁ = 0) :
    gaussianCovariance (P₁.prod P₂) (fun q => U₁ q.1 + U₂ q.2) (fun q => V₁ q.1 + V₂ q.2) =
      gaussianCovariance P₁ U₁ V₁ + gaussianCovariance P₂ U₂ V₂ := by
  unfold gaussianCovariance
  have i11 :=
    ((hU₁.integrable_mul hV₁).comp_fst P₂)
  have i22 :=
    ((hU₂.integrable_mul hV₂).comp_snd P₁)
  have i12 :=
    (hU₁.integrable one_le_two).mul_prod (hV₂.integrable one_le_two)
  have i21 : Integrable (fun q : Ω₁ × Ω₂ => U₂ q.2 * V₁ q.1) (P₁.prod P₂) := by
    have h := (hV₁.integrable one_le_two).mul_prod (hU₂.integrable one_le_two)
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    exact mul_comm _ _
  conv_lhs => rhs; equals fun q => (U₁ q.1 * V₁ q.1 + U₂ q.2 * V₂ q.2) + (U₁ q.1 * V₂ q.2 + U₂ q.2 * V₁ q.1) =>
    funext q
    ring
  rw [integral_add (f := fun q : Ω₁ × Ω₂ => U₁ q.1 * V₁ q.1 + U₂ q.2 * V₂ q.2)
    (g := fun q : Ω₁ × Ω₂ => U₁ q.1 * V₂ q.2 + U₂ q.2 * V₁ q.1) (i11.add i22) (i12.add i21), integral_add (f := fun q : Ω₁ × Ω₂ => U₁ q.1 * V₁ q.1)
    (g := fun q : Ω₁ × Ω₂ => U₂ q.2 * V₂ q.2) i11 i22, integral_add
    i12 i21,
    integral_fun_fst (fun ω => U₁ ω * V₁ ω), integral_fun_snd (fun ω => U₂ ω * V₂ ω),
    integral_prod_mul U₁ V₂]
  have h21 : (∫ q : Ω₁ × Ω₂, U₂ q.2 * V₁ q.1 ∂P₁.prod P₂) = 0 := by
    have h := integral_prod_mul (μ := P₁) (ν := P₂) V₁ U₂
    rw [hV₁0, zero_mul] at h
    rw [← h]
    congr 1
    funext q
    exact mul_comm _ _
  simp [h21, hU₁0, zero_mul]

/-! # The glued comparison field

The comparison field of the two-branch small-deviation step is built from two independent copies of
a centered Gaussian field `Φ`, one used on a measurable set `A` and one on its complement, together
with an independent centered Gaussian scalar of variance `C`. It is again a centered Gaussian field,
its covariance is the original covariance inside each piece plus `C` and exactly `C` across the two
pieces, and its Wick mass is the scalar exponential times the sum of the two independent piece
masses. -/

/-- Two independent copies of `Φ`, one on `A` and one off `A`, plus an independent common scalar. -/
def gluedField {Ω S : Type*} (Φ : Ω → S → ℝ) (A : Set S)
    (q : Ω × Ω × ℝ) (x : S) : ℝ :=
  A.indicator (Φ q.1) x + Aᶜ.indicator (Φ q.2.1) x + q.2.2

/-- A centered Gaussian scalar of arbitrary variance times fixed coefficients is a centered jointly
Gaussian family. -/
theorem gluedField_scalar_mul {ι : Type*} [Fintype ι] (C : ℝ≥0) (c : ι → ℝ) :
    IsCenteredJointlyGaussian (gaussianReal 0 C) (fun z i => c i * z) := by
  refine ⟨inferInstance, fun i => (measurable_id.const_mul (c i)).aemeasurable, fun a => ?_⟩
  rw [show (fun z : ℝ => ∑ i, a i * (c i * z)) = fun z => (∑ i, a i * c i) * z by
    funext z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)]
  refine ⟨(memLp_id_gaussianReal 2).const_mul _,
    ⟨.mk ((∑ i, a i * c i) ^ 2) (sq_nonneg _) * C, ?_⟩⟩
  have h := gaussianReal_map_const_mul (μ := 0) (v := C) (∑ i, a i * c i)
  grind

/-- The second moment of a centered real Gaussian is its variance parameter. -/
theorem gluedField_gaussianReal_second_moment (C : ℝ≥0) :
    ∫ z, z * z ∂(gaussianReal 0 C) = C := by
  have h := variance_of_integral_eq_zero (X := fun z : ℝ => z) (μ := gaussianReal 0 C)
    measurable_id.aemeasurable (by simp)
  rw [variance_fun_id_gaussianReal] at h
  grind

/-- A coordinate of the field restricted to the set `B` is square-integrable. -/
theorem gluedField_memLp_indicator {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {Φ : Ω → S → ℝ} (hΦ : IsCenteredGaussianField P Φ) (B : Set S) (x : S) :
    MemLp (fun ω => B.indicator (Φ ω) x) 2 P := by
  by_cases hx : x ∈ B
  · simpa [Set.indicator_of_mem hx] using (by simpa using ((hΦ.2 1 (fun _ => x)).2.2 (fun _ => 1)).1)
  · simp [Set.indicator_of_notMem hx]

/-- A coordinate of the field restricted to the set `B` has mean zero. -/
theorem gluedField_integral_indicator {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {Φ : Ω → S → ℝ} (hΦ : IsCenteredGaussianField P Φ) (B : Set S) (x : S) :
    ∫ ω, B.indicator (Φ ω) x ∂P = 0 := by
  by_cases hx : x ∈ B
  · simpa [Set.indicator_of_mem hx] using (by
      obtain ⟨_, _, hmean, _⟩ :=
        coordinate_mean_variance P _ (hΦ.2 1 (fun _ => x)) 0
      exact hmean)
  · simp [Set.indicator_of_notMem hx, integral_zero]

/-- A set indicator is multiplication by the indicator of the constant `1`. -/
theorem gluedField_indicator_eq_mul {S : Type*} (B : Set S) (f : S → ℝ) (x : S) :
    B.indicator f x = B.indicator (fun _ => 1) x * f x := by
  by_cases hx : x ∈ B <;> simp [hx]

/-- Reassociation of the three summands of the glued field. -/
theorem gluedField_eq_add {Ω S : Type*} (Φ : Ω → S → ℝ) (A : Set S) (q : Ω × Ω × ℝ) (x : S) :
    gluedField Φ A q x = A.indicator (Φ q.1) x + (Aᶜ.indicator (Φ q.2.1) x + q.2.2) :=
  add_assoc _ _ _

/-- The mixed second moment of the glued field splits into the two piece moments and the scalar
variance. -/
theorem gluedField_covariance_eq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (C : ℝ≥0) (x y : S) :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂(P.prod (P.prod (gaussianReal 0 C))) =
      (∫ ω, A.indicator (Φ ω) x * A.indicator (Φ ω) y ∂P) +
        ((∫ ω, Aᶜ.indicator (Φ ω) x * Aᶜ.indicator (Φ ω) y ∂P) + C) := by
  have hP := (hΦ.2 0 Fin.elim0).1
  have hmemR : ∀ t : S, MemLp (fun r : Ω × ℝ => Aᶜ.indicator (Φ r.1) t + r.2) 2
      (P.prod (gaussianReal 0 C)) := fun t =>
    ((gluedField_memLp_indicator hΦ Aᶜ t).comp_fst _).add ((memLp_id_gaussianReal 2).comp_snd P)
  have inner := gaussianCovariance_prod_add P (gaussianReal 0 C)
    (fun ω => Aᶜ.indicator (Φ ω) x) (fun ω => Aᶜ.indicator (Φ ω) y) (fun z => z) (fun z => z)
    (gluedField_memLp_indicator hΦ Aᶜ x) (gluedField_memLp_indicator hΦ Aᶜ y)
    (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
    (gluedField_integral_indicator hΦ Aᶜ x) (gluedField_integral_indicator hΦ Aᶜ y)
  have outer := gaussianCovariance_prod_add P (P.prod (gaussianReal 0 C))
    (fun ω => A.indicator (Φ ω) x) (fun ω => A.indicator (Φ ω) y)
    (fun r => Aᶜ.indicator (Φ r.1) x + r.2) (fun r => Aᶜ.indicator (Φ r.1) y + r.2)
    (gluedField_memLp_indicator hΦ A x) (gluedField_memLp_indicator hΦ A y) (hmemR x) (hmemR y)
    (gluedField_integral_indicator hΦ A x) (gluedField_integral_indicator hΦ A y)
  simp only [gluedField_eq_add]
  refine outer.trans ?_
  rw [inner]
  unfold gaussianCovariance
  rw [gluedField_gaussianReal_second_moment C]

/-- Inside `A`, the glued covariance is the original covariance plus the scalar variance. -/
theorem gluedField_covariance_of_mem_of_mem {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (C : ℝ≥0) {x y : S} (hx : x ∈ A) (hy : y ∈ A) :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂(P.prod (P.prod (gaussianReal 0 C))) =
      (∫ ω, Φ ω x * Φ ω y ∂P) + C := by
  have hx' : x ∉ Aᶜ := (· hx)
  simp [gluedField_covariance_eq P Φ hΦ A C x y, Set.indicator_of_mem hx,
    Set.indicator_of_mem hy, Set.indicator_of_notMem hx', zero_mul, integral_zero, zero_add]

/-- Outside `A`, the glued covariance is the original covariance plus the scalar variance. -/
theorem gluedField_covariance_of_notMem_of_notMem {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (C : ℝ≥0) {x y : S} (hx : x ∉ A) (hy : y ∉ A) :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂(P.prod (P.prod (gaussianReal 0 C))) =
      (∫ ω, Φ ω x * Φ ω y ∂P) + C := by
  have hx' : x ∈ Aᶜ := hx
  have hy' : y ∈ Aᶜ := hy
  simp [gluedField_covariance_eq P Φ hΦ A C x y, Set.indicator_of_mem hx',
    Set.indicator_of_mem hy', Set.indicator_of_notMem hx, zero_mul, integral_zero, zero_add]

/-- Across the two pieces, the glued covariance is exactly the scalar variance. -/
theorem gluedField_covariance_of_mem_of_notMem {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (C : ℝ≥0) {x y : S} (hx : x ∈ A) (hy : y ∉ A) :
    ∫ q, gluedField Φ A q x * gluedField Φ A q y ∂(P.prod (P.prod (gaussianReal 0 C))) = C := by
  have hx' : x ∉ Aᶜ := (· hx)
  simp [gluedField_covariance_eq P Φ hΦ A C x y, Set.indicator_of_notMem hy,
    Set.indicator_of_notMem hx', mul_zero, zero_mul, integral_zero, zero_add]

/-- The glued field is a centered Gaussian field on the product of two independent copies of the
sample space and an independent Gaussian scalar. -/
theorem gluedField_isCenteredGaussianField {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (hA : MeasurableSet A) (C : ℝ≥0) :
    IsCenteredGaussianField (P.prod (P.prod (gaussianReal 0 C))) (gluedField Φ A) := by
  /- The glued field is jointly measurable in the sample point and the spatial variable. -/
  have gluedField_measurable : Measurable (fun p : (Ω × Ω × ℝ) × S => gluedField Φ A p.1 p.2) := by
    exact (((hΦ.1.comp (by fun_prop : Measurable fun p : (Ω × Ω × ℝ) × S => (p.1.1, p.2))).indicator (measurable_snd hA)).add ((hΦ.1.comp (by fun_prop : Measurable fun p : (Ω × Ω × ℝ) × S => (p.1.2.1, p.2))).indicator (measurable_snd hA.compl))).add (by fun_prop)
  refine ⟨gluedField_measurable, fun n x => ?_⟩
  have heq : (fun q i => gluedField Φ A q (x i)) =
      fun q i => A.indicator (fun _ => (1 : ℝ)) (x i) * Φ q.1 (x i) +
        (Aᶜ.indicator (fun _ => (1 : ℝ)) (x i) * Φ q.2.1 (x i) + 1 * q.2.2) := by
    funext q i
    rw [gluedField_eq_add, gluedField_indicator_eq_mul, gluedField_indicator_eq_mul Aᶜ, one_mul]
  exact heq ▸ isCenteredJointlyGaussian_prod_add P _ _ _ (isCenteredJointlyGaussian_coord_mul P _ (hΦ.2 n x)
    (fun i => A.indicator (fun _ => (1 : ℝ)) (x i)))
    (isCenteredJointlyGaussian_prod_add P _ _ _ (isCenteredJointlyGaussian_coord_mul P _ (hΦ.2 n x)
      (fun i => Aᶜ.indicator (fun _ => (1 : ℝ)) (x i))) (gluedField_scalar_mul (ι := Fin n) C (fun _ => 1)))

/-- The exponential of a sum splits off one factor from a weighted Wick density. -/
theorem gluedField_wick_factor (t : ℝ≥0∞) (a b : ℝ) :
    t * ENNReal.ofReal (Real.exp (b + a)) =
      ENNReal.ofReal (Real.exp a) * (t * ENNReal.ofReal (Real.exp b)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ring

/-- Where the glued field equals a copy of `Φ` plus the scalar, its Wick density is the scalar
exponential times the Wick density of that copy. -/
theorem gluedField_wick_integrand {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (C : ℝ≥0) (h : S → ℝ≥0) (γ : ℝ) (q : Ω × Ω × ℝ) (ω : Ω) (x : S)
    (hg : gluedField Φ A q x = Φ ω x + q.2.2) :
    (h x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * gluedField Φ A q x - γ ^ 2 / 2 *
        ∫ q', gluedField Φ A q' x ^ 2 ∂(P.prod (P.prod (gaussianReal 0 C))))) =
      ENNReal.ofReal (Real.exp (γ * q.2.2 - γ ^ 2 / 2 * C)) *
        (h x * ENNReal.ofReal
          (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))) := by
  rw [hg]
  conv_lhs => rhs; rhs; rhs; rhs; rhs; equals (∫ ω, Φ ω x ^ 2 ∂P) + C =>
    by_cases hx : x ∈ A
    · simpa [pow_two] using gluedField_covariance_of_mem_of_mem P Φ hΦ A C hx hx
    · simpa [pow_two] using gluedField_covariance_of_notMem_of_notMem P Φ hΦ A C hx hx
  conv_lhs => rhs; rhs; rhs; equals (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P) + (γ * q.2.2 - γ ^ 2 / 2 * C) =>
    ring
  rw [gluedField_wick_factor]

/-- The Wick mass of the glued field is the scalar exponential times the sum of the two
independent piece masses. -/
theorem gluedField_fieldChaosMass {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (hA : MeasurableSet A) (C : ℝ≥0) (ν : Measure S) (h : S → ℝ≥0) (γ : ℝ)
    (q : Ω × Ω × ℝ) :
    fieldChaosMass (P.prod (P.prod (gaussianReal 0 C))) (gluedField Φ A) ν h γ q =
      ENNReal.ofReal (Real.exp (γ * q.2.2 - γ ^ 2 / 2 * C)) *
        (fieldChaosMass P Φ (ν.restrict A) h γ q.1 +
          fieldChaosMass P Φ (ν.restrict Aᶜ) h γ q.2.1) := by
  have hc : ENNReal.ofReal (Real.exp (γ * q.2.2 - γ ^ 2 / 2 * C)) ≠ ∞ := ENNReal.ofReal_ne_top
  unfold fieldChaosMass
  refine (lintegral_add_compl _ hA).symm.trans ?_
  rw [mul_add, ← lintegral_const_mul' _ _ hc, ← lintegral_const_mul' _ _ hc]
  congr 1
  · refine setLIntegral_congr_fun hA fun x hx => ?_
    refine gluedField_wick_integrand P Φ hΦ A C h γ q _ x ?_
    rw [gluedField, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (show x ∉ Aᶜ from (· hx)), add_zero]
  · refine setLIntegral_congr_fun hA.compl fun x hx => ?_
    refine gluedField_wick_integrand P Φ hΦ A C h γ q _ x ?_
    rw [gluedField, Set.indicator_of_notMem (show x ∉ A from hx), Set.indicator_of_mem hx,
      zero_add]

end DOZZ.Proofs
