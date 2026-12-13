/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
import CCDN.Algebra.HomogeneousChartIrreducible
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Irreducibility and coefficient maps of scaled homogeneous models in
arbitrary dimension, including reduction modulo primes. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- Scaled homogenization commutes with mapping the coefficients along a ring homomorphism
`φ`, the scaling factor `h` being replaced by `φ h`. -/
lemma scaledHomogenize_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (d : ℕ) (h : R) (f : MvPolynomial (Fin n) R) :
    map φ (scaledHomogenize d h f) = scaledHomogenize d (φ h) (map φ f) := by
  simp [scaledHomogenize, map_sum, map_monomial, map_mul, map_pow, coeff_map]
  symm
  apply Finset.sum_subset (support_map_subset _ _)
  intro m _ hm
  have hz : φ (f.coeff m) = 0 := notMem_support_iff.mp hm
  simp_all

/-- Homogenization preserves irreducibility over a field. -/
theorem scaledHomogenize_irreducible {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (hir : Irreducible f) :
    Irreducible (scaledHomogenize f.totalDegree 1 f) := by
  refine irreducible_of_affineChart_irreducible _ ?_ (by rwa [affineChart_scaledHomogenize_one])
  rw [affineChart_scaledHomogenize_one, (scaledHomogenize_homogeneous 1 f le_rfl).totalDegree
    (scaledHomogenize_ne_zero _ one_ne_zero hir.ne_zero)]

end
end CCDN
