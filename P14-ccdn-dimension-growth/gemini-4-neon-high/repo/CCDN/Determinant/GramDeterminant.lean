/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.MonomialEvaluationMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

namespace CCDN

open Matrix

theorem prod_row_factors_dvd_det {R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R)
    (d : Fin s → R) (h : ∀ i j, d i ∣ A i j) : (∏ i, d i) ∣ A.det := by
  classical
  choose Q hQ using h
  rw [show A = Matrix.of fun i j => d i * Q i j from Matrix.ext hQ]
  exact ⟨(Matrix.of Q).det, Matrix.det_mul_column d (Matrix.of Q)⟩

theorem evaluation_gram_det_le {n N s M : ℕ}
    (mon : Fin N → (Fin n →₀ ℕ)) (points : Fin s → (Fin n → ℤ))
    {B : ℝ} (hB : 1 ≤ B) (hpoints : ∀ i, InBox (points i) B)
    (hdeg : ∀ j, (mon j).degree ≤ M) :
    let A := (evaluationMatrix mon points).map ((↑) : ℤ → ℝ)
    |(A * Aᵀ).det| ≤ (s.factorial : ℝ) * ((N : ℝ) * (B ^ M) ^ 2) ^ s := by
  dsimp only
  let A := (evaluationMatrix mon points).map ((↑) : ℤ → ℝ)
  have hA (i j) : |A i j| ≤ B ^ M := abs_monomial_value_le (mon j) (points i) hB (hpoints i) (hdeg j)
  have hentry (i j) : |(A * Aᵀ) i j| ≤ (N : ℝ) * (B ^ M) ^ 2 := by
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
    calc |∑ k, A i k * A j k| ≤ ∑ k, |A i k * A j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, (B ^ M) ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, pow_two]; exact mul_le_mul (hA i k) (hA j k) (abs_nonneg _) (by positivity)
      _ = (N : ℝ) * (B ^ M) ^ 2 := by simp
  simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hentry

end CCDN
