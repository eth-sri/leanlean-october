/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import CCDN.Noether.BivariateTotalDegree

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix

/-- The closed-form operator is linear in the equation: scaling the equation by `a` scales the
operator by `a`. -/
lemma closedFormOperator_smul_equation {R : Type*} [CommRing R]
    (a : R) (f : R[X][X]) (u : R[X][X] × R[X][X]) :
    closedFormOperator (a • f) u = a • closedFormOperator f u := by
  change _ * (a • f) - _ * (bivariateCoefficientDerivative R) (a • f) -
    _ * (a • f) + _ * (a • f).derivative = a • (_ - _ - _ + _)
  rw [(bivariateCoefficientDerivative R).map_smul, derivative_smul]
  simp [smul_sub]

/-- Scaling the equation by `a` scales its closed-form coefficient matrix by `a`. -/
lemma closedFormCoefficientMatrix_smul {R : Type*} [CommRing R]
    (a : R) (d : ℕ) (f : R[X][X]) :
    closedFormCoefficientMatrix d (a • f) = a • closedFormCoefficientMatrix d f := by
  ext i j
  change (bivariateCoefficients R (closedFormOperator (a • f)
    (closedFormPair R d (Pi.single j 1)))) i =
    a * (bivariateCoefficients R (closedFormOperator f
      (closedFormPair R d (Pi.single j 1)))) i
  rw [closedFormOperator_smul_equation, (bivariateCoefficients R).map_smul]
  rfl

/-- Scalar multiplication of a bivariate polynomial by `a` is multiplication by the constant
polynomial `a`. -/
lemma bivariate_smul_eq_constant_mul {R : Type*} [CommRing R] (a : R) (f : R[X][X]) :
    a • f = C (C a) * f := by simp [Algebra.smul_def]

end
end CCDN
