/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
public import CCDN.Height.ProjectiveZeroLocus

/-! Affine coordinates on the standard open subset of projective space,
with injectivity and compatibility with homogeneous equations. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

/-- The vector `(1, a₁, …, aₙ)` is nonzero. -/
lemma affineCoordinateVector_ne_zero {n : ℕ} (a : Fin n → K) :
    (Fin.cons 1 a : Fin (n + 1) → K) ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp at hh

/-- The point `[1 : a]` of projective space on the standard chart. -/
def affineProjectivePoint {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    Projectivization K (Fin (n + 1) → K) :=
  Projectivization.mk K (Fin.cons 1 a) (affineCoordinateVector_ne_zero a)

/-- The map `a ↦ [1 : a]` from affine space to projective space is injective. -/
theorem affineProjectivePoint_injective {K : Type*} [Field K] (n : ℕ) :
    Function.Injective (@affineProjectivePoint K _ n) := by
  intro a b he
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp he
  have hc1 : (c : K) = 1 := by
    have h := congrFun hc 0
    change (c : K) * 1 = 1 at h
    simpa using h
  simp_all

end
end CCDN
