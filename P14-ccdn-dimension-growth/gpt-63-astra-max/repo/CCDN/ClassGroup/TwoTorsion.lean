/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The algebraic starting point of the class-group application.
Classes killed by two have nonzero integral representatives whose
squares are principal. A principal square determines its ideal uniquely;
thus generators chosen for distinct classes are distinct. The norm assertion
uses the absolute value: a signed field norm need not be positive. -/

@[expose] public section
namespace CCDN
noncomputable section
open scoped NumberField nonZeroDivisors Real

section Dedekind
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma integralIdeal_pow_injective {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (fun I : Ideal R => I ^ m) := by
  intro I J h
  change I ^ m = J ^ m at h
  apply le_antisymm <;> apply Ideal.le_of_dvd <;>
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hm).mp <;> rw [h]

end Dedekind

variable (K : Type*) [Field K] [NumberField K]

/-- The subgroup of the ideal class group killed by two. -/
def classGroupTwoTorsion : Subgroup (ClassGroup (𝓞 K)) :=
  (powMonoidHom 2).ker

/-- The order `h₂(K)` of the two-torsion subgroup of the class group of `K`, the quantity bounded
in CCDN Theorem 6. -/
def classGroupTwoTorsionCard : ℕ := Nat.card (classGroupTwoTorsion K)

/-- If `I ^ 2 = (β)`, then the absolute norm `|N(β)|` equals `N(I) ^ 2`. -/
lemma generator_absolute_norm_of_ideal_square (I : Ideal (𝓞 K)) {β : 𝓞 K}
    (hI : I ^ 2 = Ideal.span {β}) :
    (Algebra.norm ℤ β).natAbs = Ideal.absNorm I ^ 2 := by
  rw [← Ideal.absNorm_span_singleton, ← hI, map_pow]

end
end CCDN
