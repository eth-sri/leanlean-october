/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectiveBox

/-! Primitive integral representatives of rational projective points. -/

@[expose] public section
namespace CCDN
noncomputable section

theorem exists_primitive_projective_rep {n : ℕ} (x : ProjectivePoint n) :
    ∃ (z : IntPoint (n + 1)) (hz : z ≠ 0), Finset.univ.gcd z = 1 ∧
      Projectivization.mk ℚ (rationalPoint z) (rationalPoint_ne_zero hz) = x := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x.rep
  choose u hu using hb
  have hb0 : (b.1 : ℚ) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have huQ (i : Fin (n + 1)) : (u i : ℚ) = (b.1 : ℚ) * x.rep i := by
    simpa only [Algebra.smul_def, algebraMap_int_eq, Int.coe_castRingHom] using hu i
  have hu0 : u ≠ 0 := fun h => x.rep_nonzero <| funext fun i => by
    have hi := huQ i; simp only [h, Pi.zero_apply, Int.cast_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hb0
  obtain ⟨z, hz, hprim⟩ := Finset.extract_gcd u Finset.univ_nonempty
  have hzg (i : Fin (n + 1)) : u i = Finset.univ.gcd u * z i := hz i (Finset.mem_univ i)
  have hg0 : Finset.univ.gcd u ≠ 0 := fun h => hu0 (funext fun i => by simp [hzg i, h])
  have hz0 : z ≠ 0 := fun h => hu0 (funext fun i => by simp [hzg i, h])
  have hgQ : ((Finset.univ.gcd u : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  have he : rationalPoint z = ((b.1 : ℚ) / (Finset.univ.gcd u : ℤ)) • x.rep := funext fun i => by
    have hi := huQ i; rw [hzg i, Int.cast_mul] at hi
    exact mul_left_cancel₀ hgQ (by
      change ((Finset.univ.gcd u : ℤ) : ℚ) * (z i : ℚ) = _
      rw [hi]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp)
  exact ⟨z, hz0, hprim, ((Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨_, he.symm⟩).trans x.mk_rep⟩

def primitiveProjectiveRep {n : ℕ} (x : ProjectivePoint n) : IntPoint (n + 1) :=
  (exists_primitive_projective_rep x).choose

lemma primitiveProjectiveRep_ne_zero {n : ℕ} (x : ProjectivePoint n) :
    primitiveProjectiveRep x ≠ 0 := (exists_primitive_projective_rep x).choose_spec.choose

lemma primitiveProjectiveRep_gcd {n : ℕ} (x : ProjectivePoint n) :
    Finset.univ.gcd (primitiveProjectiveRep x) = 1 := (exists_primitive_projective_rep x).choose_spec.choose_spec.1

lemma primitiveProjectiveRep_mk {n : ℕ} (x : ProjectivePoint n) :
    Projectivization.mk ℚ (rationalPoint (primitiveProjectiveRep x))
      (rationalPoint_ne_zero (primitiveProjectiveRep_ne_zero x)) = x :=
  (exists_primitive_projective_rep x).choose_spec.choose_spec.2

theorem primitiveProjectiveRep_injective {n : ℕ} :
    Function.Injective (primitiveProjectiveRep (n := n)) := fun x y h => by
  rw [← primitiveProjectiveRep_mk x, ← primitiveProjectiveRep_mk y]
  congr 1; exact congrArg rationalPoint h

theorem primitiveProjectiveRep_bound {n : ℕ} (x : ProjectivePoint n) (i : Fin (n + 1)) :
    |(primitiveProjectiveRep x i : ℝ)| ≤ x.mulHeight := by
  have h := projective_height_primitive _ (primitiveProjectiveRep_ne_zero x) (primitiveProjectiveRep_gcd x)
  rw [primitiveProjectiveRep_mk] at h
  rw [h, ← Int.cast_abs]
  exact_mod_cast le_ciSup (Finite.bddAbove_range fun j => |primitiveProjectiveRep x j|) i

end
end CCDN
