/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace CCDN

open Matrix

/-- If row `i` is divisible by `d i`, the product of the row factors divides the determinant. -/
theorem prod_row_factors_dvd_det {R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R)
    (d : Fin s → R) (h : ∀ i j, d i ∣ A i j) : (∏ i, d i) ∣ A.det := by
  choose Q hQ using h
  have hA : A = Matrix.of (fun i j => d i * Q i j) := by
    ext i j
    exact hQ i j
  rw [hA]
  exact ⟨(Matrix.of Q).det, Matrix.det_mul_column d (Matrix.of Q)⟩

end CCDN
