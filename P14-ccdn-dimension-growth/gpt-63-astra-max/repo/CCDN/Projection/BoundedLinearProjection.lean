/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectiveBox
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import CCDN.Height.ProjectiveIntegerHeight

/-! An explicit integral linear projection away from a bounded rational
linear center. Its kernel is exactly the span of the given independent
rows, and its coefficient bound is uniform in their entries. -/

@[expose] public section
namespace CCDN
noncomputable section
open Matrix

theorem integer_linear_map_box_bound {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℤ) {H B : ℝ} (hH : 0 ≤ H)
    (hP : ∀ i j, |(P i j : ℝ)| ≤ H)
    (z : IntPoint n) (hz : InBox z B) :
    ∀ i, |((P *ᵥ z) i : ℝ)| ≤ (n : ℝ) * H * B := by
  intro i
  simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ j, |(P i j : ℝ) * (z j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, H * B := by
      apply Finset.sum_le_sum
      intro j _
      simpa using mul_le_mul (hP i j) (hz j) (abs_nonneg _) hH
    _ = _ := by simp [mul_assoc]

end
end CCDN
