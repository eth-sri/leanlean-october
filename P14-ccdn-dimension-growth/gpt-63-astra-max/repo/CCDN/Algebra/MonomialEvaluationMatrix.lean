/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Evaluation matrices and auxiliary polynomials

A coefficient vector in the kernel of the monomial evaluation matrix produces a polynomial
vanishing at every specified point. Injectivity of the list of monomials ensures that a
nonzero vector produces a nonzero polynomial.
-/

@[expose] public section

namespace CCDN

open Matrix

/-- The integer polynomial `∑ j, v j * X ^ mon j` with coefficient vector `v` on the list of
monomials `mon`. -/
noncomputable def polynomialOfCoefficients {n N : ℕ} (mon : Fin N → (Fin n →₀ ℕ))
    (v : Fin N → ℤ) : MvPolynomial (Fin n) ℤ :=
  ∑ j, MvPolynomial.monomial (mon j) (v j)

/-- For an injective list of monomials `mon`, the coefficient of `mon j` in
`polynomialOfCoefficients mon v` is `v j`. -/
theorem coefficient_polynomialOfCoefficients {n N : ℕ} (mon : Fin N → (Fin n →₀ ℕ))
    (hmon : Function.Injective mon) (v : Fin N → ℤ) (j : Fin N) :
    (polynomialOfCoefficients mon v).coeff (mon j) = v j := by
  simp [polynomialOfCoefficients, hmon.eq_iff]

/-- The monomial evaluation matrix, whose entry in row `i` and column `j` is the value of the
monomial `mon j` at the integer point `points i`. -/
noncomputable def evaluationMatrix {n N s : ℕ} (mon : Fin N → (Fin n →₀ ℕ))
    (points : Fin s → (Fin n → ℤ)) : Matrix (Fin s) (Fin N) ℤ :=
  fun i j => (mon j).prod fun k e => points i k ^ e

/-- The value of `polynomialOfCoefficients mon v` at `points i` is the `i`-th entry of the
product of the monomial evaluation matrix with `v`. -/
theorem eval_polynomialOfCoefficients {n N s : ℕ} (mon : Fin N → (Fin n →₀ ℕ))
    (points : Fin s → (Fin n → ℤ)) (v : Fin N → ℤ) (i : Fin s) :
    MvPolynomial.eval (points i) (polynomialOfCoefficients mon v) =
      (evaluationMatrix mon points *ᵥ v) i := by
  simp [polynomialOfCoefficients, evaluationMatrix, Matrix.mulVec, dotProduct,
    MvPolynomial.eval_monomial, mul_comm]

end CCDN
