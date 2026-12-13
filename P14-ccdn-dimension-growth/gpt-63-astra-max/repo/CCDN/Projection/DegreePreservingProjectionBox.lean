/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import CCDN.Projection.BoundedBirationalHypersurfaceProjection
import CCDN.Projection.BoundedLinearProjection

/-! Height control for the degree-preserving projection. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix

/-- The box scaling factor `(n + 1) * ((n + 1) * (d + 1)) ^ (2 * n)` for the linear projection in
`n` variables and degree `d`. -/
def projectionBoxFactor (n d : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((((n : ℝ) + 1) * ((d : ℝ) + 1)) ^ 2) ^ n

/-- The box scaling factor of the linear projection is at least one. -/
lemma projectionBoxFactor_one_le (n d : ℕ) : 1 ≤ projectionBoxFactor n d := by
  unfold projectionBoxFactor
  exact one_le_mul_of_one_le_of_one_le (by simp)
    (one_le_pow₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by simp))))

lemma degreeProjection_box {m n d : ℕ} {P : Matrix (Fin m) (Fin n) ℤ}
    (hP : ∀ i j, |P i j| ≤ integerBirationalProjectionHeight n d)
    {B : ℝ} (hB : 0 ≤ B) {z : IntPoint n} (hz : InBox z B) :
    InBox (P *ᵥ z) (projectionBoxFactor n d * B) := by
  have hH : integerBirationalProjectionHeight n d ≤ (((n+1)*(d+1))^2)^n := le_rfl
  intro i
  apply (integer_linear_map_box_bound P (Nat.cast_nonneg (integerBirationalProjectionHeight n d))
    (by exact_mod_cast hP) z hz i).trans
  unfold projectionBoxFactor
  gcongr
  · linarith
  · exact_mod_cast hH

lemma rationalPoint_degreeProjection {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (z : IntPoint n) :
    rationalPoint (P *ᵥ z) = fun i => eval (rationalPoint z) (integerLinearForm (P i)) := by
  funext i
  simp [rationalPoint, Matrix.mulVec, dotProduct, integerLinearForm]

end
end CCDN
