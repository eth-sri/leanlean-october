/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Splitting Gaussian averages of antitone functions -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Two nested Gaussian averages of an antitone function bounded by one: away from Gaussian
lower-tail events of size `u` in each average, the shifts are at least `-u`. -/
theorem gaussianSplit_two_branch
    (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (γ : ℝ) (v₁ v₂ : ℝ≥0) (x a u ε : ℝ) (hε : 0 < ε) :
    (∫ ξ, (∫ w, f (x + a + γ * ξ + γ * w) ∂gaussianReal 0 v₂) ^ 2 ∂gaussianReal 0 v₁) ≤
      (gaussianReal 0 v₁ {ξ | γ * ξ < -u}).toReal +
        (1 + ε) * f (x + a - 2 * u) ^ 2 +
        (1 + 1 / ε) * ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal) ^ 2 := by
  have hint_bd {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y) (h1 : ∀ y, g y ≤ 1) :
      Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h1 y)
  have hB : MeasurableSet {w : ℝ | γ * w < -u} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hint_in (y : ℝ) : Integrable (fun w => f (y + γ * w)) (gaussianReal 0 v₂) :=
    hint_bd (hf.measurable.comp (by fun_prop)) (fun _ => hf0 _) (fun _ => hf1 _)
  let ψ (y : ℝ) : ℝ := ∫ w, f (y + γ * w) ∂gaussianReal 0 v₂
  have hψ0 (y : ℝ) : 0 ≤ ψ y := integral_nonneg fun _ => hf0 _
  have hψ1 (y : ℝ) : ψ y ≤ 1 := (integral_mono (hint_in y) (integrable_const 1) fun _ => hf1 _).trans_eq (by simp)
  have hψa : Antitone ψ := fun _ _ h => integral_mono (hint_in _) (hint_in _) fun _ => hf (by linarith)
  have hψ_ub : ψ (x + a - u) ≤ (gaussianReal 0 v₂ {w | γ * w < -u}).toReal + f (x + a - 2 * u) := by
    have hind : Integrable ({w : ℝ | γ * w < -u}.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v₂) := (integrable_const 1).indicator hB
    calc ψ (x + a - u)
        ≤ ∫ w, ({w : ℝ | γ * w < -u}.indicator 1 w + f (x + a - 2 * u)) ∂gaussianReal 0 v₂ :=
          integral_mono (hint_in _) (hind.add (integrable_const _)) fun w => by
            by_cases hw : γ * w < -u
            · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ite_true, Pi.one_apply]; linarith [hf1 (x + a - u + γ * w), hf0 (x + a - 2 * u)]
            · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ite_false, zero_add]; exact hf (by linarith [not_lt.1 hw])
      _ = _ := by rw [integral_add hind (integrable_const _), integral_indicator_one hB, integral_const]; simp [Measure.real]
  have hint_out : Integrable (fun ξ => ψ (x + a + γ * ξ) ^ 2) (gaussianReal 0 v₁) :=
    hint_bd ((hψa.measurable.comp (by fun_prop)).pow_const 2) (fun _ => sq_nonneg _) fun ξ => pow_le_one₀ (hψ0 _) (hψ1 _)
  have hind₁ : Integrable ({ξ : ℝ | γ * ξ < -u}.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v₁) := (integrable_const 1).indicator hB
  calc ∫ ξ, ψ (x + a + γ * ξ) ^ 2 ∂gaussianReal 0 v₁
      ≤ ∫ ξ, ({ξ : ℝ | γ * ξ < -u}.indicator 1 ξ +
          ((1 + ε) * f (x + a - 2 * u) ^ 2 + (1 + 1 / ε) * ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal) ^ 2)) ∂gaussianReal 0 v₁ :=
        integral_mono hint_out (hind₁.add (integrable_const _)) fun ξ => by
          by_cases hξ : γ * ξ < -u
          · simp only [Set.indicator, Set.mem_ofPred_eq, hξ, ite_true, Pi.one_apply]
            have : 0 ≤ (1 + ε) * f (x + a - 2 * u) ^ 2 + (1 + 1 / ε) * ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal) ^ 2 := by positivity
            linarith [pow_le_one₀ (n := 2) (hψ0 (x + a + γ * ξ)) (hψ1 (x + a + γ * ξ))]
          · simp only [Set.indicator, Set.mem_ofPred_eq, hξ, ite_false, zero_add]
            have hle : ψ (x + a + γ * ξ) ^ 2 ≤ ((gaussianReal 0 v₂ {w | γ * w < -u}).toReal + f (x + a - 2 * u)) ^ 2 :=
              pow_le_pow_left₀ (hψ0 _) ((hψa (by linarith [not_lt.1 hξ])).trans hψ_ub) 2
            have hsq : ∀ s t : ℝ, (s + t) ^ 2 ≤ (1 + 1 / ε) * s ^ 2 + (1 + ε) * t ^ 2 := fun s t => by
              have : 0 ≤ (s - ε * t) ^ 2 / ε := by positivity
              have : (1 + 1 / ε) * s ^ 2 + (1 + ε) * t ^ 2 - (s + t) ^ 2 = (s - ε * t) ^ 2 / ε := by grind
              linarith
            linarith [hsq (gaussianReal 0 v₂ {w | γ * w < -u}).toReal (f (x + a - 2 * u))]
    _ = _ := by
        rw [integral_add hind₁ (integrable_const _), integral_indicator_one hB, integral_const]
        simp [Measure.real]; ring

end DOZZ.Proofs
