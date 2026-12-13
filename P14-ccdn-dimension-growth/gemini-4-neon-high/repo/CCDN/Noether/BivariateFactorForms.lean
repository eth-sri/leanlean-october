/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateClosedForms

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

lemma derivative_bivariateCoefficientDerivative {F : Type*} [Field F] (p : F[X][X]) :
    ((bivariateCoefficientDerivative F) p).derivative = (bivariateCoefficientDerivative F) p.derivative := by
  ext n; simp [coeff_derivative, derivative_mul, mul_comm]

theorem bivariate_factor_closed_form {F : Type*} [Field F] (g h : F[X][X]) :
    (bivariateCoefficientDerivative F) (h * g.derivative) * (g * h) -
      (h * g.derivative) * (bivariateCoefficientDerivative F) (g * h) =
    (h * (bivariateCoefficientDerivative F) g).derivative * (g * h) -
      (h * (bivariateCoefficientDerivative F) g) * (g * h).derivative := by
  simp only [Derivation.leibniz, smul_eq_mul, derivative_mul, derivative_bivariateCoefficientDerivative]; ring

theorem factor_numerator_not_scalar_gradient
    {R : Type*} [CommRing R] [IsDomain R] (g h : R[X])
    (hg : 0 < g.degree) (hgh : IsCoprime g h) (hgg : IsCoprime g g.derivative)
    (hh : h.derivative ≠ 0) (a : R) : h * g.derivative ≠ C a * (g * h).derivative := by
  intro he
  have hcdiv : g ∣ C (1 - a) := (hgh.mul_right hgg).dvd_of_dvd_mul_right ⟨C a * h.derivative, by
    simp only [derivative_mul, map_sub, map_one] at he ⊢; linear_combination he⟩
  have hc : C (1 - a) = (0 : R[X]) := by
    by_contra hn; exact not_le_of_gt (degree_C_le.trans_lt hg) (degree_le_of_dvd hcdiv hn)
  have ha : a = 1 := (sub_eq_zero.mp (Polynomial.C_injective (by simpa using hc))).symm
  rw [ha, C_1, one_mul, derivative_mul] at he
  exact mul_ne_zero (show g ≠ 0 by intro h0; simp [h0] at hg) hh (show g * h.derivative = 0 by linear_combination -he)

theorem bivariate_power_factor_closed_form {F : Type*} [Field F] (g h : F[X][X]) (k : ℕ) :
    (bivariateCoefficientDerivative F) (g ^ k * h * g.derivative) * (g ^ (k + 2) * h) -
      (g ^ k * h * g.derivative) * (bivariateCoefficientDerivative F) (g ^ (k + 2) * h) =
    (g ^ k * h * (bivariateCoefficientDerivative F) g).derivative * (g ^ (k + 2) * h) -
      (g ^ k * h * (bivariateCoefficientDerivative F) g) * (g ^ (k + 2) * h).derivative := by
  rw [show g ^ (k + 2) * h = g ^ 2 * (g ^ k * h) by rw [pow_add]; ring]
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, derivative_mul, derivative_bivariateCoefficientDerivative]; ring

theorem power_factor_numerator_not_scalar_gradient
    {R : Type*} [CommRing R] [IsDomain R] (g h : R[X]) (k : ℕ)
    (hg : 0 < g.degree) (hgh : IsCoprime g h) (hgg : IsCoprime g g.derivative) (a : R) :
    g ^ k * h * g.derivative ≠ C a * (g ^ (k + 2) * h).derivative := by
  intro he
  rw [show (g ^ (k + 2) * h).derivative =
      g ^ k * (g * (C ((k + 2 : ℕ) : R) * g.derivative * h + g * h.derivative)) by
    rw [derivative_mul, derivative_pow]
    simp only [show k + 2 - 1 = k + 1 by omega, pow_add, pow_one, pow_two]; ring] at he
  have he' : h * g.derivative = C a * (g * (C ((k + 2 : ℕ) : R) * g.derivative * h + g * h.derivative)) :=
    mul_left_cancel₀ (pow_ne_zero k (show g ≠ 0 by intro h0; simp [h0] at hg)) (by linear_combination he)
  have hz := degree_eq_zero_of_isUnit ((hgh.mul_right hgg).isUnit_of_dvd (he' ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
  rw [hz] at hg; exact lt_irrefl _ hg

end
end CCDN
