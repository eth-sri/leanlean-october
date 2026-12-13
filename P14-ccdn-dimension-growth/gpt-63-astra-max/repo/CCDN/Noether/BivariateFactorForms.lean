/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateClosedForms

/-! Explicit closed forms from polynomial factors, including repeated factors.
These supply reducibility obstructions for the differential matrix. -/

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

/-- The inner and outer derivatives of a bivariate polynomial commute. -/
lemma derivative_bivariateCoefficientDerivative {F : Type*} [Field F] (p : F[X][X]) :
    ((bivariateCoefficientDerivative F) p).derivative =
      (bivariateCoefficientDerivative F) p.derivative := by
  ext n
  simp [coeff_derivative, derivative_mul, mul_comm]

/-- The logarithmic differential of a factor gives a closed form for the
whole product after clearing its denominator. -/
theorem bivariate_factor_closed_form {F : Type*} [Field F] (g h : F[X][X]) :
    (bivariateCoefficientDerivative F) (h * g.derivative) * (g * h) -
      (h * g.derivative) * (bivariateCoefficientDerivative F) (g * h) =
    (h * (bivariateCoefficientDerivative F) g).derivative * (g * h) -
      (h * (bivariateCoefficientDerivative F) g) * (g * h).derivative := by
  simp [Derivation.leibniz, smul_eq_mul, derivative_mul,
    derivative_bivariateCoefficientDerivative]
  ring

/-- A repeated factor gives the closed form dg/g², after clearing f=g²h. -/
theorem bivariate_square_factor_closed_form {F : Type*} [Field F] (g h : F[X][X]) :
    (bivariateCoefficientDerivative F) (h * g.derivative) * (g ^ 2 * h) -
      (h * g.derivative) * (bivariateCoefficientDerivative F) (g ^ 2 * h) =
    (h * (bivariateCoefficientDerivative F) g).derivative * (g ^ 2 * h) -
      (h * (bivariateCoefficientDerivative F) g) * (g ^ 2 * h).derivative := by
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, derivative_mul,
    derivative_bivariateCoefficientDerivative]
  ring

end
end CCDN
