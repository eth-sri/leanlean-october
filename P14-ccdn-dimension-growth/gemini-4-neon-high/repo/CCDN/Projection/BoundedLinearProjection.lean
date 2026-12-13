/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectiveBox
import CCDN.Height.ProjectiveIntegerHeight

/-! Height estimate for the projective linear image of a rational projective point. -/

@[expose] public section
namespace CCDN
noncomputable section
open Matrix

theorem projective_linear_map_height {m n : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    {H : ℝ} (hH : 0 ≤ H) (hP : ∀ i j, |(P i j : ℝ)| ≤ H)
    (x : ProjectivePoint n)
    (himage : (P.map (Int.castRingHom ℚ)) *ᵥ x.rep ≠ 0) :
    (Projectivization.mk ℚ ((P.map (Int.castRingHom ℚ)) *ᵥ x.rep) himage).mulHeight ≤
      (n + 1 : ℕ) * H * x.mulHeight := by
  let z := primitiveProjectiveRep x
  let w := P *ᵥ z
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp ((primitiveProjectiveRep_mk x).trans x.mk_rep.symm)
  have hw : rationalPoint w = (c : ℚ) • ((P.map (Int.castRingHom ℚ)) *ᵥ x.rep) := by
    have hr : rationalPoint w = (P.map (Int.castRingHom ℚ)) *ᵥ rationalPoint z :=
      funext fun i => by simp [w, rationalPoint, Matrix.mulVec, dotProduct]
    rw [hr]; change (P.map (Int.castRingHom ℚ)) *ᵥ rationalPoint (primitiveProjectiveRep x) = _
    rw [← hc, Matrix.mulVec_smul]; rfl
  have hw0 : w ≠ 0 := fun hz => himage <| (smul_eq_zero.mp (by rw [← hw, hz]; rfl)).resolve_left c.ne_zero
  have hproj : Projectivization.mk ℚ (rationalPoint w) (rationalPoint_ne_zero hw0) =
      Projectivization.mk ℚ ((P.map (Int.castRingHom ℚ)) *ᵥ x.rep) himage :=
    (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨c, hw.symm⟩
  rw [← hproj]
  refine projective_integer_height_le w hw0 fun i => ?_
  simp only [w, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ => H * x.mulHeight) fun j _ => by
      rw [abs_mul]; exact mul_le_mul (hP i j) (primitiveProjectiveRep_bound x j) (abs_nonneg _) hH).trans_eq
      (by simp [mul_assoc])

end
end CCDN
