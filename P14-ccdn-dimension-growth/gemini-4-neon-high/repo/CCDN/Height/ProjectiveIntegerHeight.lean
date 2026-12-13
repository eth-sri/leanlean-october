/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveAffineChart

/-! Upper bounds on projective height from non-primitive integer representatives. -/

@[expose] public section
namespace CCDN
noncomputable section

theorem primitiveProjectiveRep_chart {n : ℕ} (x : ProjectivePoint n) (hx : x.rep 0 ≠ 0) :
    primitiveProjectiveRep x 0 ≠ 0 ∧
      projectiveAffineCoordinates x =
        fun j => (primitiveProjectiveRep x j.succ : ℚ) / (primitiveProjectiveRep x 0 : ℚ) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp ((primitiveProjectiveRep_mk x).trans x.mk_rep.symm)
  have hcoord (j : Fin (n + 1)) : (c : ℚ) * x.rep j = (primitiveProjectiveRep x j : ℚ) := congrFun hc j
  have h0 : (primitiveProjectiveRep x 0 : ℚ) ≠ 0 := hcoord 0 ▸ mul_ne_zero c.ne_zero hx
  exact ⟨by exact_mod_cast h0, funext fun j => by
    change x.rep j.succ / x.rep 0 = _; rw [← hcoord j.succ, ← hcoord 0, mul_div_mul_left _ _ c.ne_zero]⟩

theorem projective_integer_height_le {n : ℕ} (z : IntPoint (n + 1)) (hz : z ≠ 0)
    {B : ℝ} (hbox : InBox z B) :
    (Projectivization.mk ℚ (rationalPoint z) (rationalPoint_ne_zero hz)).mulHeight ≤ B := by
  classical
  obtain ⟨v, hv, hprim⟩ := Finset.extract_gcd z Finset.univ_nonempty
  have he (j : Fin (n + 1)) : z j = Finset.univ.gcd z * v j := hv j (Finset.mem_univ j)
  have hg0 : Finset.univ.gcd z ≠ 0 := fun h => hz (funext fun j => by simp [he j, h])
  have hv0 : v ≠ 0 := fun h => hz (funext fun j => by simp [he j, h])
  have hg1 : (1 : ℝ) ≤ |((Finset.univ.gcd z : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
  have hvbox : InBox v B := fun j => by
    have hh := hbox j; rw [he j, Int.cast_mul, abs_mul] at hh; nlinarith [abs_nonneg (v j : ℝ)]
  have hproj : Projectivization.mk ℚ (rationalPoint z) (rationalPoint_ne_zero hz) =
      Projectivization.mk ℚ (rationalPoint v) (rationalPoint_ne_zero hv0) :=
    (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨((Finset.univ.gcd z : ℤ) : ℚ), funext fun j => by
      change ((Finset.univ.gcd z : ℤ) : ℚ) * (v j : ℚ) = (z j : ℚ); rw [he j, Int.cast_mul]⟩
  rw [hproj, projective_height_primitive v hv0 hprim]
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => |v j|
  rw [le_antisymm (ciSup_le hj) (le_ciSup (Finite.bddAbove_range fun k => |v k|) j), Int.cast_abs]
  exact hvbox j

end
end CCDN
