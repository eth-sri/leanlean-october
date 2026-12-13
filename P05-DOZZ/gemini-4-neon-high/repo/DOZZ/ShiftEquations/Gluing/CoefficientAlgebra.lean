/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.ShiftCoeffA
public import DOZZ.Statements.Hypergeom.GaussCoefficientRatio
public import DOZZ.Statements.Hypergeom.GaussParameterA
public import DOZZ.Statements.Hypergeom.GaussParameterB
public import DOZZ.Statements.Hypergeom.GaussParameterC
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace DOZZ.Proofs

/-- The instance `χ = γ/2` of `gaussCoefficientRatio_mul_eq_shiftCoeffA`. -/
theorem gaussCoefficientRatio_mul_eq_shiftCoeffA_half {γ z α₂ α₃ : ℝ} (hγ : 0 < γ)
    (hc : gaussParameterC γ (γ / 2) z ≠ 1) :
    (gaussCoefficientRatio (gaussParameterA γ (γ / 2) z α₂ α₃)
        (gaussParameterB γ (γ / 2) z α₂ α₃) (gaussParameterC γ (γ / 2) z) : ℂ) *
      (lFun (-((γ / 2 : ℝ) : ℂ) ^ 2) * lFun (((γ / 2 : ℝ) : ℂ) * z) *
        lFun (2 + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * z)) =
      shiftCoeffA γ ((γ / 2 : ℝ) : ℂ) z α₂ α₃ := by
  let χ : ℝ := γ / 2
  have hχ : χ ≠ 0 := by positivity
  have hQ : Q γ = χ + 1 / χ := by unfold Q; dsimp [χ]; field_simp [hγ.ne']; ring
  let l (x : ℝ) : ℝ := Real.Gamma x / Real.Gamma (1 - x)
  have hlC : ∀ {x : ℂ} {r : ℝ}, x = (r : ℂ) → lFun x = (l r : ℂ) := fun h => by
    subst h; unfold lFun; dsimp [l]
    rw [show (1 : ℂ) - (_ : ℂ) = ((1 - _ : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  let a := gaussParameterA γ χ z α₂ α₃
  let b := gaussParameterB γ χ z α₂ α₃
  let c := gaussParameterC γ χ z
  have hc' : c ≠ 1 := hc
  have hkey : -(Real.Gamma c / Real.Gamma (2 - c)) ^ 2 * l (2 - c) = l c := by
    have h1 : Real.Gamma c = (c - 1) * Real.Gamma (c - 1) := by
      have := Real.Gamma_add_one (sub_ne_zero.mpr hc'); rwa [sub_add_cancel] at this
    have h2 : Real.Gamma (2 - c) = (1 - c) * Real.Gamma (1 - c) := by
      have := Real.Gamma_add_one (sub_ne_zero.mpr hc'.symm); rwa [show 1 - c + 1 = 2 - c by ring] at this
    dsimp only [l]; rw [show 1 - (2 - c) = c - 1 by ring, h1, h2]
    generalize Real.Gamma (c - 1) = g; generalize Real.Gamma (1 - c) = h
    by_cases hg : g = 0; · simp [hg]
    by_cases hh : h = 0; · simp [hh]
    have hc1 := sub_ne_zero.mpr hc'; have hc2 := sub_ne_zero.mpr hc'.symm
    field_simp; ring
  have hreal : gaussCoefficientRatio a b c * (l (-χ ^ 2) * l (χ * z) * l (2 - c)) =
      l (-χ ^ 2) * l (χ * z) * l c * l (a - c + 1) / (l a * l b * l (c - b)) := by
    rw [← hkey]; dsimp only [gaussCoefficientRatio, l]
    rw [show 1 - (a - c + 1) = c - a by ring, show 1 - (c - b) = b - c + 1 by ring]
    generalize l (2 - c) = T
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hp_c : c = χ * z - χ ^ 2 := by dsimp [c, gaussParameterC]; rw [hQ]; field_simp; ring
  have hp_a : a = χ / 2 * ((z + α₂ + α₃) - χ - 2 * Q γ) := by dsimp [a, gaussParameterA]; rw [hQ]; field_simp; ring
  have hp_b : b = χ / 2 * ((z + α₂ + α₃) - 2 * α₃ - χ) := by dsimp [b, gaussParameterB]; rw [hQ]; field_simp; ring
  have hp_ac : a - c + 1 = χ / 2 * ((z + α₂ + α₃) - 2 * z - χ) := by
    dsimp [a, c, gaussParameterA, gaussParameterC]; rw [hQ]; field_simp; ring
  have hp_cb : c - b = χ / 2 * ((z + α₂ + α₃) - 2 * α₂ - χ) := by
    dsimp [b, c, gaussParameterB, gaussParameterC]; rw [hQ]; field_simp; ring
  unfold shiftCoeffA
  rw [hlC (r := -χ ^ 2) (by dsimp [χ]; push_cast; ring), hlC (r := χ * z) (by dsimp [χ]; push_cast; ring),
    hlC (r := 2 - c) (by rw [hp_c]; dsimp [χ]; push_cast; ring), hlC (r := c) (by rw [hp_c]; dsimp [χ]; push_cast; ring),
    hlC (r := a - c + 1) (by rw [hp_ac]; dsimp [χ]; push_cast; ring), hlC (r := a) (by rw [hp_a]; dsimp [χ]; push_cast; ring),
    hlC (r := b) (by rw [hp_b]; dsimp [χ]; push_cast; ring), hlC (r := c - b) (by rw [hp_cb]; dsimp [χ]; push_cast; ring)]
  exact_mod_cast hreal

end DOZZ.Proofs

end
