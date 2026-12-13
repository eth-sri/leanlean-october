/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.PoleSubtracted.CutoffIdentity

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The Cauchy estimate of the cutoff family** (`estF1`): uniformly for `Re z` in a compact
subinterval of `(-2η - δ, 1/γ)`,
`|F_{n+1}(z) - F_n(z)| ≤ e^{(n+1) (Im z)²/2} |1 - z/γ| C e^{-κ n}`. -/
theorem exists_cutoff_cauchy_bound (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) {η δ : ℝ}
    (hW : TwoPoleWindow γ η δ) {a₁ a₂ : ℝ} (ha₁ : -2 * η - δ < a₁) (ha₂ : a₂ < 1 / γ) :
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧ ∀ z : ℂ, z.re ∈ Icc a₁ a₂ → ∀ n : ℕ,
      ‖poleSubtractedCutoff P Xc M γ η (n + 1) z -
          poleSubtractedCutoff P Xc M γ η n z‖ ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * z.im ^ 2 / 2) * ‖1 - z / γ‖ * (C * Real.exp (-κ * n)) := by
  obtain ⟨C, κ, hC, hκ, hbound⟩ := exists_lintegral_cutoffIncrement_le P X hX γ hγ hγ2 M hM hW ha₁ ha₂
  refine ⟨C, κ, hC, hκ, fun z hz n => ?_⟩
  have hzH := lt_of_lt_of_le ha₁ hz.1
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  let a := z.re
  let inc : Measure ℂ → ℝ≥0∞ := fun μ => ENNReal.ofReal (((cutoffTiltedMass γ η 0 (n + 1) μ).toReal -
    (cutoffTiltedMass γ η 0 n μ).toReal) * ((cutoffTiltedMass γ η 0 (n + 1) μ).toReal ^ (-a / γ) +
    (cutoffTiltedMass γ η 0 n μ).toReal ^ (-a / γ)))
  have hincm : Measurable inc := ENNReal.measurable_ofReal.comp
    ((((measurable_cutoffTiltedMass γ η 0 (n + 1)).ennreal_toReal).sub (measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal).mul
      (((measurable_cutoffTiltedMass γ η 0 (n + 1)).ennreal_toReal.pow_const _).add
        ((measurable_cutoffTiltedMass γ η 0 n).ennreal_toReal.pow_const _)))
  let g : Ω → ℝ := fun ω => Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) *
    ((baseMassReal M γ η (n + 1) ω - baseMassReal M γ η n ω) *
      (baseMassReal M γ η (n + 1) ω ^ (-a / γ) + baseMassReal M γ η n ω ^ (-a / γ)))
  have hgnn : 0 ≤ᵐ[P] g := hgood.mono fun ω hω => by
    have hB := hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n)
    have hB' := hB.trans_le (hω.baseMassReal_le_succ hγ n)
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 (hω.baseMassReal_le_succ hγ n)) (by positivity))
  have hgm : AEStronglyMeasurable g P := by
    have hB := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η n
    have hB' := aemeasurable_baseMassReal P X hX γ hγ hγ2 M hM η (n + 1)
    exact ((Real.measurable_exp.comp_aemeasurable (((measurable_circleAverage_origin hXc (n + 1)).aemeasurable.const_mul a).sub
      aemeasurable_const)).mul ((hB'.sub hB).mul ((hB'.pow_const _).add (hB.pow_const _)))).aestronglyMeasurable
  have hlin : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal (C * Real.exp (-κ * n)) := by
    have hfac : ∀ ω, ENNReal.ofReal (g ω) = ENNReal.ofReal (Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) -
        ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2)) * inc (M ω) := fun ω => by
      simp only [g, inc, ← baseMassReal_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hfac]
    rw [lintegral_circleTilt P X hX γ hγ hγ2 M hM Xc hXc a (n + 1) _ hincm]
    refine (lintegral_congr_ae (hgood.mono fun ω hω => ?_)).trans_le (hbound a hz n)
    rw [show inc ((M ω).withDensity (circleTiltDensity γ a (n + 1))) = _ from rfl]
    simp only [inc, cutoffTiltedMass_withDensity γ η a (le_refl (n + 1)), cutoffTiltedMass_withDensity γ η a (Nat.le_succ n)]
    exact ofReal_sub_mul_rpow_add_rpow (hω.1.trans_le (localMass_le_cutoffTiltedMass γ η a n (M ω)))
      (monotone_cutoffTiltedMass γ η a (M ω) (Nat.le_succ n)) (hω.cutoffTiltedMass_lt_top hγ a (n + 1)).ne _
  have hgi : Integrable g P := ⟨hgm, (hasFiniteIntegral_iff_ofReal hgnn).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hgle : ∫ ω, g ω ∂P ≤ C * Real.exp (-κ * n) := by
    rw [integral_eq_lintegral_of_nonneg_ae hgnn hgm]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  rw [poleSubtractedCutoff_eq_cutoffFamily, poleSubtractedCutoff_eq_cutoffFamily,
    ← cutoffFamily_succ_eqOn P X hX γ hγ hγ2 M hM Xc hXc hW n hzH]
  have hi1 := (differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW (le_refl (n + 1))).2 z hzH
  have hi2 := (differentiableOn_cutoffFamily P X hX γ hγ hγ2 M hM Xc hXc hW (Nat.le_succ n)).2 z hzH
  unfold cutoffFamily
  rw [← integral_sub hi1 hi2]
  have hpt : ∀ᵐ ω ∂P, ‖cutoffIntegrand Xc M γ η (n + 1) (n + 1) z ω - cutoffIntegrand Xc M γ η (n + 1) n z ω‖ ≤
      Real.exp (((n + 1 : ℕ) : ℝ) * z.im ^ 2 / 2) * ‖1 - z / γ‖ * g ω := hgood.mono fun ω hω => by
    have hpow := norm_ofReal_cpow_sub_ofReal_cpow_le (hω.localMassReal_pos.trans_le (hω.localMassReal_le hγ n))
      (hω.baseMassReal_le_succ hγ n) (1 - z / γ)
    rw [re_one_sub_div, show 1 - z.re / γ - 1 = -a / γ by dsimp [a]; ring] at hpow
    have hsub : cutoffIntegrand Xc M γ η (n + 1) (n + 1) z ω - cutoffIntegrand Xc M γ η (n + 1) n z ω =
        Complex.exp (z * (Xc ω 0 ((n + 1 : ℕ) : ℝ) : ℂ) - (((n + 1 : ℕ) : ℝ) : ℂ) * z ^ 2 / 2) *
          ((baseMassReal M γ η (n + 1) ω : ℂ) ^ (1 - z / γ) - (baseMassReal M γ η n ω : ℂ) ^ (1 - z / γ)) := by
      unfold cutoffIntegrand; ring
    have hexp : ‖Complex.exp (z * (Xc ω 0 ((n + 1 : ℕ) : ℝ) : ℂ) - (((n + 1 : ℕ) : ℝ) : ℂ) * z ^ 2 / 2)‖ =
        Real.exp (((n + 1 : ℕ) : ℝ) * z.im ^ 2 / 2) * Real.exp (a * Xc ω 0 ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * a ^ 2 / 2) := by
      rw [Complex.norm_exp, re_cutoffExponent, ← Real.exp_add]; congr 1; dsimp [a]; ring
    rw [hsub, norm_mul, hexp]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by dsimp [g]; ring)
  calc ‖∫ ω, (cutoffIntegrand Xc M γ η (n + 1) (n + 1) z ω - cutoffIntegrand Xc M γ η (n + 1) n z ω) ∂P‖
      ≤ ∫ ω, Real.exp (((n + 1 : ℕ) : ℝ) * z.im ^ 2 / 2) * ‖1 - z / γ‖ * g ω ∂P :=
        norm_integral_le_of_norm_le (hgi.const_mul _) hpt
    _ = Real.exp (((n + 1 : ℕ) : ℝ) * z.im ^ 2 / 2) * ‖1 - z / γ‖ * ∫ ω, g ω ∂P := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hgle (by positivity)

end DOZZ.Proofs

end
