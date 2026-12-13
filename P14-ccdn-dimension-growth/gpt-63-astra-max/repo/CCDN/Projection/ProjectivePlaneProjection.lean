/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveAffineChart
import CCDN.Height.ProjectiveIntegerHeight

/-! Height of the projective plane image on the affine chart. -/

@[expose] public section
namespace CCDN
open Matrix MvPolynomial

/-- For an integer vector `z` with `z 0 ≠ 0`, the projective point `[1 : z 1 / z 0 : …]` is the
point with homogeneous coordinates `z`. -/
lemma affineProjectivePoint_eq_integer {n : ℕ} (z : IntPoint (n + 1)) (hz0 : z 0 ≠ 0) :
    affineProjectivePoint (fun j => (z j.succ : ℚ) / (z 0 : ℚ)) =
      Projectivization.mk ℚ (rationalPoint z)
        (rationalPoint_ne_zero (fun h => hz0 (congrFun h 0))) := by
  have h0 : (z 0 : ℚ) ≠ 0 := by exact_mod_cast hz0
  apply (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr
  refine ⟨(z 0 : ℚ)⁻¹, ?_⟩
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [rationalPoint, h0]
  · simp [rationalPoint, div_eq_mul_inv, mul_comm]

end CCDN
