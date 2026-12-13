/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
public import CCDN.Plane.LeadingPositionHeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Plane.HomogeneousLeadingCoefficient

/-! Positioning a scaled homogeneous model and its height-ratio saving. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

theorem exists_scaled_model_position (f : MvPolynomial (Fin 2) ℤ)
    (hf0 : f ≠ 0) (hd : 0 < f.totalDegree) {h : ℤ} (hh : 1 ≤ h) :
    ∃ (a : Fin 2 → ℤ) (H : ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ f.totalDegree) ∧
      1 ≤ H ∧ (h : ℝ) ^ f.totalDegree ≤ H ∧ CoefficientHeightLE f H ∧
      Real.log |((MonomialOrder.lex.leadingCoeff
        (homogeneousTranslation ℤ a (scaledHomogenize f.totalDegree h f)) : ℤ) : ℝ)| ≤ Real.log H ∧
      Real.log H ≤ Real.log |((MonomialOrder.lex.leadingCoeff
        (homogeneousTranslation ℤ a (scaledHomogenize f.totalDegree h f)) : ℤ) : ℝ)| +
        14 * (f.totalDegree : ℝ) ^ 2 := by
  let g := scaledHomogenize f.totalDegree h f
  obtain ⟨a, ha, hne, hcoeff⟩ := exists_bounded_leading_coefficient_translation g
    (scaledHomogenize_homogeneous _ _ le_rfl) (scaledHomogenize_ne_zero _ (by omega) hf0)
  let L := |((MonomialOrder.lex.leadingCoeff (homogeneousTranslation ℤ a g) : ℤ) : ℝ)|
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast Int.one_le_abs hne
  have hP := leadingPositionHeightFactor_one_le f.totalDegree
  have hinterp : ((f.totalDegree : ℝ) + 1) ^ (2 * (f.totalDegree + 1)) ≤ leadingPositionHeightFactor f.totalDegree := by
    have hd0 : (0 : ℝ) ≤ f.totalDegree := Nat.cast_nonneg _
    have hp := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ f.totalDegree + 1) (show 2 * (f.totalDegree + 1) ≤ 4 * (f.totalDegree + 1) by omega)
    have h₁ : 1 ≤ ((f.totalDegree : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h₂ : 1 ≤ (2 * (f.totalDegree : ℝ) + 1) ^ f.totalDegree := one_le_pow₀ (by linarith)
    unfold leadingPositionHeightFactor
    nlinarith [show 0 ≤ ((f.totalDegree : ℝ) + 1) ^ (4 * (f.totalDegree + 1)) by positivity,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((f.totalDegree : ℝ) + 1) ^ (4 * (f.totalDegree + 1)) by positivity)]
  have hc : CoefficientHeightLE g (leadingPositionHeightFactor f.totalDegree * L) := fun m =>
    (hcoeff m).trans (mul_le_mul_of_nonneg_right hinterp (by linarith))
  obtain ⟨m, _, hm⟩ := exists_scaledHomogenize_top_coefficient f hf0 hh
  exact ⟨a, leadingPositionHeightFactor f.totalDegree * L, ha, one_le_mul_of_one_le_of_one_le hP hL,
    hm.trans (hc _), fun m => (scaledHomogenize_integer_coefficient_lower _ hh f m).trans (hc _),
    Real.log_le_log (by linarith) (by nlinarith),
    by rw [Real.log_mul (by linarith) (by linarith)]; linarith [leadingPositionHeightFactor_log_le hd]⟩

theorem scaled_positioned_height_ratio_le {d : ℕ} (hd : 0 < d) {h H L : ℝ}
    (hh : 1 ≤ h) (hH : h ^ d ≤ H) (hL : 0 < L)
    (hposition : Real.log H ≤ Real.log L + 14 * (d : ℝ) ^ 2) :
    (1 + Real.log H / (d : ℝ) ^ 2) / L ^ (1 / (d : ℝ) ^ 2) ≤
      Real.exp 14 * ((1 + Real.log h / d) / h ^ (1 / (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hh0 : 0 < h := by linarith
  have hY : 1 ≤ h ^ d := one_le_pow₀ hh
  have hds : 0 < (d : ℝ) ^ 2 := by positivity
  let u := Real.log (h ^ d) / (d : ℝ) ^ 2
  let v := Real.log H / (d : ℝ) ^ 2
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hY) hds.le
  have huv : u ≤ v := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hH) hds.le
  have hmono : (1 + v) / Real.exp v ≤ (1 + u) / Real.exp u := by
    have he : 1 + (v - u) ≤ Real.exp (v - u) := by simpa only [add_comm] using Real.add_one_le_exp (v - u)
    have h1 : 1 + v ≤ (1 + u) * Real.exp (v - u) := by
      nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + u by linarith), mul_nonneg hu (sub_nonneg.mpr huv)]
    refine (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr ?_
    have hp := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at hp
  have hpos : v ≤ Real.log L / (d : ℝ) ^ 2 + 14 := (div_le_iff₀ hds).mpr (by field_simp; nlinarith only [hposition])
  have hexp : Real.exp v ≤ Real.exp 14 * Real.exp (Real.log L / (d : ℝ) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hstep : (1 + v) / Real.exp (Real.log L / (d : ℝ) ^ 2) ≤ Real.exp 14 * ((1 + v) / Real.exp v) := by
    refine (div_le_iff₀ (Real.exp_pos _)).mpr ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + v by linarith)])
  have hfin := hstep.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos 14).le)
  have hp : Real.exp u = h ^ (1 / (d : ℝ)) := by
    rw [Real.rpow_def_of_pos hh0]; dsimp [u]; rw [Real.log_pow]; congr 1; field_simp
  have he : u = Real.log h / d := by dsimp [u]; rw [Real.log_pow]; field_simp
  rw [Real.rpow_def_of_pos hL, mul_one_div, ← hp, ← he]
  exact hfin

end
end CCDN
