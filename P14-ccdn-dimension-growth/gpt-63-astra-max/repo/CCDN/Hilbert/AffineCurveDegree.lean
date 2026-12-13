/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection

/-!
# The affine Hilbert degree of a curve

An affine algebraic set is represented by an ideal in `ℚ[x₁,…,xₙ]`. For an integral curve,
its degree is the slope of the eventually linear affine Hilbert function: the dimension
of polynomials of total degree at most `M` in its coordinate ring is `d*M + c` for large `M`.
-/

@[expose] public section

namespace CCDN

/-- The polynomial ring `ℚ[x₁, …, xₙ]` in which affine algebraic sets are cut out. -/
abbrev CoordinatePolynomial (n : ℕ) := MvPolynomial (Fin n) ℚ

/-- The affine Hilbert function: the dimension of the polynomials of total degree at
most `M` in the coordinate ring. -/
noncomputable def affineHilbertFunction {n : ℕ} (I : Ideal (CoordinatePolynomial n))
    (M : ℕ) : ℕ := Module.finrank ℚ (filteredCoordinateSpace I M)

/-- Degree via the eventual affine Hilbert polynomial. This condition is mathematical
data about the coordinate ring, and contains no point-counting estimate. -/
def HasAffineCurveDegree {n : ℕ} (I : Ideal (CoordinatePolynomial n)) (d : ℕ) : Prop :=
  ∃ N : ℕ, ∃ c : ℤ, ∀ M : ℕ, N ≤ M →
    (affineHilbertFunction I M : ℤ) = (d : ℤ) * M + c

end CCDN
