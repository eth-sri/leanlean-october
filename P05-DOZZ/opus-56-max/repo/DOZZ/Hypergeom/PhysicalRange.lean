module

public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Set
open scoped Topology

namespace DOZZ.Proofs

/-- The strict four-point Seiberg range gives the ordered, nonresonant physical Gauss parameters.
-/
theorem gauss_physical_parameter_range {γ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (hχ : χ = γ / 2 ∨ χ = 2 / γ) (hsum : 2 * Q γ + χ < α₁ + α₂ + α₃) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    0 < gaussParameterA γ χ α₁ α₂ α₃ ∧
      gaussParameterA γ χ α₁ α₂ α₃ < gaussParameterB γ χ α₁ α₂ α₃ ∧
      gaussParameterB γ χ α₁ α₂ α₃ < gaussParameterC γ χ α₁ ∧
      gaussParameterC γ χ α₁ < 1 ∧
      0 < gaussParameterC γ χ α₁ - gaussParameterA γ χ α₁ α₂ α₃ -
        gaussParameterB γ χ α₁ α₂ α₃ ∧
      gaussParameterC γ χ α₁ - gaussParameterA γ χ α₁ α₂ α₃ -
        gaussParameterB γ χ α₁ α₂ α₃ < 1 ∧
      0 < gaussK₁ (gaussParameterA γ χ α₁ α₂ α₃)
        (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) ∧
      0 < gaussK₂ (gaussParameterA γ χ α₁ α₂ α₃)
        (gaussParameterB γ χ α₁ α₂ α₃) (gaussParameterC γ χ α₁) := by
  let A := gaussParameterA γ χ α₁ α₂ α₃
  let B := gaussParameterB γ χ α₁ α₂ α₃
  let C := gaussParameterC γ χ α₁
  have hχQ : χ * Q γ = χ ^ 2 + 1 := by
    grind [Q]
  have hAform : A = χ / 2 * (α₁ + α₂ + α₃ - Q γ - 2 * χ) - 1 / 2 := by
    grind [gaussParameterA]
  have hA : 0 < A := by
    nlinarith
  have hBA : B - A = χ * (Q γ - α₃) := by
    grind [gaussParameterB]
  have hAB : A < B := by
    nlinarith
  have hδeq : C - A - B = χ * (Q γ - α₂) := by
    grind [gaussParameterC]
  have hδpos : 0 < C - A - B := by
    nlinarith
  have hδlt : C - A - B < 1 := by
    nlinarith
  have hC1 : C < 1 := by
    nlinarith
  have hBC : B < C := by linarith
  have hCpos : 0 < C := by linarith
  have hCApos : 0 < C - A := by linarith
  refine ⟨hA, hAB, hBC, hC1, hδpos, hδlt, ?_, ?_⟩
  · unfold gaussK₁
    have hgB := Real.Gamma_pos_of_pos (lt_trans hA hAB)
    positivity
  · unfold gaussK₂
    have hg2C := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - C)
    have hg1A := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - A)
    have hg1B := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - B)
    have hgA1 := Real.Gamma_pos_of_pos (by linarith : 0 < A - C + 1)
    have hgB1 := Real.Gamma_pos_of_pos (by linarith : 0 < B - C + 1)
    positivity

end DOZZ.Proofs
