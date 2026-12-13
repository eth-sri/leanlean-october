/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Diagonal.Assembly
public import DOZZ.FourPoint.Reflected.SourceInnerAsymptotic

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # Reflected fusion from the inner-limit conclusion

The conditional reduction takes the literal inner-limit conclusion as an explicitly supplied
input.
-/

/-- The real part of a complex reflected remainder has the signed little-o limit. -/
theorem reflected_real_part_remainder (κ : ℝ) (r : ℂ → ℂ)
    (hr : IsComplexLittleOAtZero κ r) :
    Tendsto (fun z => (r z).re / ‖z‖ ^ κ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : (fun z => ‖(r z).re / ‖z‖ ^ κ‖) =
      fun z => |(r z).re| / ‖z‖ ^ κ := by
    funext z
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact he ▸ squeeze_zero (fun z => div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (fun z => div_le_div_of_nonneg_right (Complex.abs_re_le_norm _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hr

/-! # Reflected formula from the fusion and classification conclusions

The coefficient is identified on the positive real ray using the existing Gauss endpoint
lemmas.
-/

/-- The diagonal conclusion and the reflected fusion coefficient give the full
formula on the cut plane, with precisely the same reflection witness. -/
theorem gammaHalf_reflected_formula_of_fusion_and_classification {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hnear : ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ γ * (Q γ - α₁) < ξ ∧
      γ * (Q γ - α₁) < (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2))
    (hfusion :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let κ := γ * (Q γ - α₁)
        ∃ r : ℂ → ℝ,
          (∀ z, fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                  (‖z‖ ^ κ : ℝ) + r z) ∧
            Tendsto (fun z => r z / ‖z‖ ^ κ)
              (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0))
    (hclassification :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - (γ / 2)) α₂ α₃ *
          (‖gaussFMinus H a b c z‖ ^ 2 +
            gaussCoefficientRatio a b c *
              ‖gaussFPlus H a b c z‖ ^ 2)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
        let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
        let c := gaussParameterC γ (γ / 2) α₁
        ∀ z ∈ gaussCutPlane,
          fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
                ‖gaussFMinus H a b c z‖ ^ 2 +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                  ‖gaussFPlus H a b c z‖ ^ 2 := by
  obtain ⟨B, Z, hZ, hB, r, hr, hlim⟩ := hfusion
  obtain ⟨ξ, _, hξ₂, hslack, _⟩ := hnear
  let κ := γ * (Q γ - α₁)
  let D := reflectionR P γ μ α₁ (B α₁) Z *
    structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃
  let C₀ := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃
  change (∀ z, fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z = C₀ + D * ‖z‖ ^ κ + r z) at hr
  change Tendsto (fun z => r z / ‖z‖ ^ κ)
    _ _ at hlim
  have hcast : Tendsto (fun t : ℝ => (t : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {z : ℂ | z ≠ 0}) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Complex.ofReal_ne_zero] using ne_of_gt ht
  have hrl : Tendsto (fun t : ℝ => r t / t ^ κ)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply (hlim.comp hcast).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hray : Tendsto (fun t : ℝ =>
      (fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ (t : ℂ) - C₀) / t ^ κ)
      (nhdsWithin 0 (Ioi 0)) (nhds D) := by
    have ht := hrl.const_add D
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hr (t : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hn : t ^ κ ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp
    ring
  dsimp only at hclassification ⊢
  obtain ⟨hA, hAB, hBC, hC, _, _, _, _⟩ := DOZZ.gauss_physical_parameter_range
    γ _ α₁ α₂ α₃ hγ hγ₂ (Or.inl rfl) hs hα₁ hα₂ hα₃
  have he : 2 * (1 - gaussParameterC γ (γ / 2) α₁) = κ := by
    unfold gaussParameterC
    ring
  have hid := dual_diagonal_coefficient_identification hH
    (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
    (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
    (gaussParameterC γ (γ / 2) α₁) C₀
    (gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
      (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁)) D
    (hA.trans (hAB.trans hBC)) hC (he ▸ (hslack.trans hξ₂)) (fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃)
    (by simpa [neg_div] using hclassification) (by simpa [he] using hray)
  refine ⟨B, Z, hZ, hB, ?_⟩
  intro z hz
  grind

/-! # The reflected formula directly from the inner-limit and classification conclusions

The inner-limit and BPZ classification conclusions are the only inputs taken as hypotheses.
The outer estimate and every deterministic coefficient-identification step are proved.
-/

/-- The full reflected formula reduces directly to the inner-limit conclusion and
the diagonal-classification conclusion in the same physical frame. -/
theorem gammaHalf_reflected_formula_of_inner_limit {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hreflect : Q γ - α₁ < γ / 2)
    (hξ : 0 < ξ) (hξ₂ : ξ < 1) (hslack : γ * (Q γ - α₁) < ξ)
    (hfreeze : γ * (Q γ - α₁) <
      (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hinner :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
        let κ := γ * (Q γ - α₁)
        ∃ r : ℂ → ℂ,
          (∀ z,
            (((gammaHalfMoment P M γ α₁ α₂ α₃ p z -
                gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ) : ℝ) : ℂ) =
              ((((1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ *
                  reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ : ℝ) : ℂ) *
                ((‖z‖ ^ κ : ℝ) : ℂ)) + r z)) ∧
            IsComplexLittleOAtZero κ r)
    (hclassification :
    let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
    let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
    let c := gaussParameterC γ (γ / 2) α₁
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - (γ / 2)) α₂ α₃ *
          (‖gaussFMinus H a b c z‖ ^ 2 +
            gaussCoefficientRatio a b c *
              ‖gaussFPlus H a b c z‖ ^ 2)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
        let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
        let c := gaussParameterC γ (γ / 2) α₁
        ∀ z ∈ gaussCutPlane,
          fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
                ‖gaussFMinus H a b c z‖ ^ 2 +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                  ‖gaussFPlus H a b c z‖ ^ 2 := by
  /- Adding the outer remainder `DOZZ.gammaHalf_reflected_outer_littleO` to the exact inner
conclusion gives the full reflected fusion statement, with the same supplied-space reflection
witness. -/
  have gammaHalf_reflected_fusion_asymptotic_of_inner_limit :
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
        ∃ Z : Ω → Measure ℝ,
          IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ α₁ (B α₁) Z ∧
          let κ := γ * (Q γ - α₁)
          ∃ r : ℂ → ℝ,
            (∀ z, fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ *
                    (‖z‖ ^ κ : ℝ) + r z) ∧
              Tendsto (fun z => r z / ‖z‖ ^ κ)
                (nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}) (nhds 0) := by
    obtain ⟨B, Z, hZ, hB, rI, hI, hrI⟩ := hinner
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    let κ := γ * (Q γ - α₁)
    let N := 2 * μ ^ (-p) / γ * Real.Gamma p
    let D := reflectionR P γ μ α₁ (B α₁) Z *
      structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃
    let C₀ := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃
    let r : ℂ → ℝ := fun z => fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z - C₀ - D * ‖z‖ ^ κ
    have hT (z : ℂ) : fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        N * gammaHalfMoment P M γ α₁ α₂ α₃ p z := by
      simpa only [neg_div] using fourPointT_eq_gammaHalfMoment P M γ μ α₁ α₂ α₃ z
    have hzero : N * gammaHalfMoment P M γ α₁ α₂ α₃ p 0 = C₀ := by
      rw [← hT 0]
      simpa only [neg_div] using DOZZ.fourPointT_zero_eq_structureConstant P X M γ μ (γ / 2) α₁ α₂ α₃
        hγ hγ₂ hμ (by linarith) hα₂ hα₃ (by linarith) hX hM
    have hr (z : ℂ) : r z = N *
        (gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ -
          gammaHalfMoment P M γ α₁ α₂ α₃ p 0 + (rI z).re) := by
      have hh := congrArg Complex.re (hI z)
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hh
      simp [r, hT, ← hzero]
      linear_combination N * hh + (‖z‖ ^ κ) * (reflected_prefactor_cancel γ μ p
        (reflectionR P γ μ α₁ (B α₁) Z)
        (structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃) hγ hμ (div_pos (by linarith) hγ))
    refine ⟨B, Z, hZ, hB, r, ?_, ?_⟩
    · intro z
      ring
    · have ht := (((isComplexLittleOAtZero_ofReal_iff κ _).mp (DOZZ.gammaHalf_reflected_outer_littleO P X M γ α₁ α₂ α₃ ξ
        hγ hγ₂ hξ hξ₂ hα₂ hα₃ hs hα₁ hreflect hslack hfreeze hX hM)).add (reflected_real_part_remainder κ rI hrI)).const_mul N
      simp only [add_zero, mul_zero] at ht
      apply ht.congr'
      filter_upwards [] with z
      rw [hr z]
      ring
  exact gammaHalf_reflected_formula_of_fusion_and_classification hH
    P M X γ μ α₁ α₂ α₃ hγ hγ₂ hα₁ hα₂ hα₃ hs
    ⟨ξ, hξ, hξ₂, hslack, hfreeze⟩ (gammaHalf_reflected_fusion_asymptotic_of_inner_limit) hclassification

/-! The reflected formula follows from the inner limit `DOZZ.gammaHalf_reflected_inner_limit` and
the physical diagonal classification `DOZZ.degenerateFourPoint_diagonal_classification`. -/

end DOZZ.Proofs
