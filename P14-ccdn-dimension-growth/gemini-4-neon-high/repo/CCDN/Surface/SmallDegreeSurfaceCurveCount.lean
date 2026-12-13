/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Statements
import CCDN.Analysis.SmallDegreeSurfaceNumerics
import CCDN.Curve.AffineCurveCount
import CCDN.Surface.NonlinearCount

@[expose] public section
namespace CCDN
noncomputable section

theorem logarithmic_degree_curve_union_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset (Ideal (CoordinatePolynomial 3)))
        (δ : Ideal (CoordinatePolynomial 3) → ℕ) (d : ℕ), 5 ≤ d →
      ∀ A D B : ℝ, 0 ≤ A → 0 ≤ D → 1 ≤ B →
      (∀ P ∈ S, P.IsPrime ∧ 2 ≤ δ P ∧ HasAffineCurveDegree P (δ P)) →
      (∀ P ∈ S, (δ P : ℝ) ≤ D * (Real.log B + 1)) →
      (∑ P ∈ S, (δ P : ℝ)) ≤
        A * B ^ (1 / Real.sqrt (d : ℝ)) * (Real.log B + 1) ^ k →
      (count (⋃ P ∈ S, idealZeroLocus P) B : ℝ) ≤ C * A * D ^ 2 * (D + 1) * B := by
  obtain ⟨K, hK, hcount⟩ := affine_curve_count 3 (by omega)
  let C₀ := (k + 3).factorial / (1 / 20 : ℝ) ^ (k + 3) * Real.exp (1 / 20)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨K * C₀, mul_pos hK hC₀, fun S δ d hd A D B hA hD hB hcurve hcap hbudget => ?_⟩
  have hB0 : 0 < B := by linarith
  have hlog := Real.log_nonneg hB
  have hsum : ∑ P ∈ S, curveBound (δ P) B ≤ C₀ * A * D ^ 2 * (D + 1) * B := calc
    _ ≤ ∑ P ∈ S, (δ P : ℝ) * D ^ 2 * (D + 1) * B ^ (1 / 2 : ℝ) * (Real.log B + 1) ^ 3 :=
        Finset.sum_le_sum fun P hP => by
          have hδ2 : (2 : ℝ) ≤ δ P := by exact_mod_cast (hcurve P hP).2.1
          have hcapP := hcap P hP
          have hpow : B ^ (1 / (δ P : ℝ)) ≤ B ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB (one_div_le_one_div_of_le (by norm_num) hδ2)
          have hcube : (δ P : ℝ) ^ 3 ≤ (δ P : ℝ) * (D * (Real.log B + 1)) ^ 2 := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcapP 2
            nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (δ P))]
          unfold curveBound
          calc _ ≤ ((δ P : ℝ) * (D * (Real.log B + 1)) ^ 2) * B ^ (1 / 2 : ℝ) *
                  ((D + 1) * (Real.log B + 1)) := by gcongr; nlinarith
            _ = _ := by ring
    _ = (∑ P ∈ S, (δ P : ℝ)) * D ^ 2 * (D + 1) * B ^ (1 / 2 : ℝ) * (Real.log B + 1) ^ 3 := by
        simp only [Finset.sum_mul]
    _ ≤ (A * B ^ (1 / Real.sqrt (d : ℝ)) * (Real.log B + 1) ^ k) * D ^ 2 * (D + 1) *
        B ^ (1 / 2 : ℝ) * (Real.log B + 1) ^ 3 := by gcongr
    _ = (A * D ^ 2 * (D + 1)) * (B ^ (1 / Real.sqrt (d : ℝ) + 1 / 2) * (Real.log B + 1) ^ (k + 3)) := by
        rw [Real.rpow_add hB0, pow_add]; ring
    _ ≤ (A * D ^ 2 * (D + 1)) * (C₀ * B) :=
        mul_le_mul_of_nonneg_left (surface_nonlinear_polylog_weight hd (k + 3) hB) (by positivity)
    _ = _ := by ring
  calc _ ≤ ∑ P ∈ S, (count (idealZeroLocus P) B : ℝ) := by
        exact_mod_cast count_biUnion_finset_le S idealZeroLocus B
    _ ≤ ∑ P ∈ S, K * curveBound (δ P) B := Finset.sum_le_sum fun P hP => by
        obtain ⟨hp, hδ, hdeg⟩ := hcurve P hP; exact hcount P hp (δ P) (by omega) hdeg B hB
    _ = K * ∑ P ∈ S, curveBound (δ P) B := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (C₀ * A * D ^ 2 * (D + 1) * B) := by gcongr
    _ = _ := by ring

end
end CCDN
