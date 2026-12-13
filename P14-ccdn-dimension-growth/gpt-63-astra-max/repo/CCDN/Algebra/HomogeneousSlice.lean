/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
import CCDN.ForMathlib.MvPolynomial

/-! Restriction to a nonzero constant homogenizing coordinate. Proper affine
sections follow from homogeneous nonmultiples also on x₀=h, not just x₀=1. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- Restriction of a polynomial in `n + 1` variables to the slice `x₀ = h`: the ring homomorphism
sending `X 0` to `C h` and `X i.succ` to `X i`. -/
def homogeneousSlice {R : Type*} [CommRing R] (n : ℕ) (h : R) :
    MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
  eval₂Hom C (Fin.cons (C h) X)

/-- The restriction of the monomial `monomial m c` to the slice `x₀ = h` is the monomial with
exponent `chartExponent m` and coefficient `c * h ^ m 0`. -/
lemma homogeneousSlice_monomial {R : Type*} [CommRing R] {n : ℕ}
    (h : R) (m : Fin (n + 1) →₀ ℕ) (c : R) :
    homogeneousSlice n h (monomial m c) = monomial (chartExponent m) (c * h ^ m 0) := by
  change eval₂ C (Fin.cons (C h) X) (monomial m c) = _
  rw [eval₂_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, map_mul, map_pow, chartExponent_apply]
  ring

end
end CCDN
