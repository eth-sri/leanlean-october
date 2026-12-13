/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateCoefficientMatrix
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix

def BivariateCoefficientBound (f : ℤ[X][X]) (H : ℝ) : Prop :=
  ∀ i j, |(((f.coeff i).coeff j : ℤ) : ℝ)| ≤ H

lemma coeff_monomial_mul_at {R : Type*} [CommRing R] (f : R[X]) (a : R) (n k : ℕ) :
    (monomial n a * f).coeff k = if n ≤ k then a * f.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp_all

lemma bivariateCoefficientBound_monomial_mul
    {f : ℤ[X][X]} {H : ℝ} (hH : 0 ≤ H) (hf : BivariateCoefficientBound f H)
    (a : ℤ) (m n : ℕ) :
    BivariateCoefficientBound (monomial m (monomial n a) * f) (|(a : ℝ)| * H) := fun i j => by
  rw [coeff_monomial_mul_at]; split_ifs
  · rw [coeff_monomial_mul_at]; split_ifs
    · simp only [Int.cast_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)
    · simpa using mul_nonneg (abs_nonneg (a : ℝ)) hH
  · simpa using mul_nonneg (abs_nonneg (a : ℝ)) hH

lemma bivariateCoefficientBound_mono {f : ℤ[X][X]} {H K : ℝ}
    (hf : BivariateCoefficientBound f H) (h : H ≤ K) :
    BivariateCoefficientBound f K := fun i j => (hf i j).trans h

lemma closedFormPair_single_inl {R : Type*} [CommRing R] (d : ℕ) (i : BivariateGrid d) :
    closedFormPair R d (Pi.single (.inl i) 1) = (monomial i.1.val (monomial i.2.val 1), 0) := by
  classical
  exact Prod.ext (by simp [closedFormPair, bivariateGridPolynomial, Pi.single_apply, apply_ite])
    (by simp [closedFormPair, bivariateGridPolynomial, Pi.single_apply])

lemma closedFormPair_single_inr {R : Type*} [CommRing R] (d : ℕ) (i : BivariateGrid d) :
    closedFormPair R d (Pi.single (.inr i) 1) = (0, monomial i.1.val (monomial i.2.val 1)) := by
  classical
  exact Prod.ext (by simp [closedFormPair, bivariateGridPolynomial, Pi.single_apply])
    (by simp [closedFormPair, bivariateGridPolynomial, Pi.single_apply, apply_ite])

theorem closedForm_integer_minor_bound
    (d r : ℕ) (f : ℤ[X][X]) (H : ℝ) (hH : 0 ≤ H)
    (hf : BivariateCoefficientBound f H) (houter : f.natDegree ≤ d)
    (hinner : ∀ i, (f.coeff i).natDegree ≤ d)
    (a : Fin r → ℕ × ℕ) (c : Fin r → ClosedFormColumns d) :
    |((((closedFormCoefficientMatrix d f).submatrix a c).det : ℤ) : ℝ)| ≤
      (r.factorial : ℝ) * (2 * d * H) ^ r := by
  have hDH := mul_nonneg (Nat.cast_nonneg d) hH
  have hsub {p q : ℤ[X][X]} {A B : ℝ} (hp : BivariateCoefficientBound p A) (hq : BivariateCoefficientBound q B) :
      BivariateCoefficientBound (p - q) (A + B) := fun i j => by
    simp only [coeff_sub, Int.cast_sub]; exact (abs_sub _ _).trans (add_le_add (hp i j) (hq i j))
  have hdi : BivariateCoefficientBound ((bivariateCoefficientDerivative ℤ) f) (d * H) := fun i j => by
    rw [coeff_bivariateCoefficientDerivative, coeff_derivative]
    by_cases hj : j + 1 ≤ d
    · simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ j + 1 by positivity)]
      rw [← Nat.cast_add_one, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hf i (j + 1)) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hH)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hinner i) (by omega))]; simpa using hDH
  have hdo : BivariateCoefficientBound f.derivative (d * H) := fun i j => by
    rw [coeff_derivative]
    by_cases hi : i + 1 ≤ d
    · rw [show (i : ℤ[X]) + 1 = C ((i : ℤ) + 1) by simp, coeff_mul_C]
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ i + 1 by positivity)]
      rw [← Nat.cast_add_one, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hf (i + 1) j) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hH)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt houter (by omega))]; simpa using hDH
  have he (i : ℕ × ℕ) (j : ClosedFormColumns d) : |((closedFormCoefficientMatrix d f i j : ℤ) : ℝ)| ≤ 2 * d * H := by
    change |((((closedFormOperator f (closedFormPair ℤ d (Pi.single j 1))).coeff i.1).coeff i.2 : ℤ) : ℝ)| ≤ _
    cases j with
    | inl j =>
      rw [closedFormPair_single_inl]
      change |((((((bivariateCoefficientDerivative ℤ) (monomial j.1.val (monomial j.2.val 1))) * f -
        monomial j.1.val (monomial j.2.val 1) * (bivariateCoefficientDerivative ℤ) f -
        (0 : ℤ[X][X]).derivative * f + 0 * f.derivative).coeff i.1).coeff i.2 : ℤ) : ℝ)| ≤ _
      simp only [map_zero, zero_mul, sub_zero, add_zero, bivariateCoefficientDerivative_monomial, one_mul]
      have hh := (hsub (bivariateCoefficientBound_monomial_mul hH hf (j.2.val : ℤ) j.1.val (j.2.val - 1))
        (bivariateCoefficientBound_monomial_mul hDH hdi 1 j.1.val j.2.val)) i.1 i.2
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.2.val), Int.cast_one, abs_one, one_mul] at hh
      have hj : (j.2.val : ℝ) ≤ d := by exact_mod_cast j.2.isLt.le
      nlinarith
    | inr j =>
      rw [closedFormPair_single_inr]
      change |(((((bivariateCoefficientDerivative ℤ) 0 * f - 0 * (bivariateCoefficientDerivative ℤ) f -
        (monomial j.1.val (monomial j.2.val 1)).derivative * f +
        monomial j.1.val (monomial j.2.val 1) * f.derivative).coeff i.1).coeff i.2 : ℤ) : ℝ)| ≤ _
      simp only [map_zero, zero_mul, sub_self, zero_sub, bivariate_derivative_monomial, one_mul]
      rw [neg_add_eq_sub]
      have hh := (hsub (bivariateCoefficientBound_monomial_mul hDH hdo 1 j.1.val j.2.val)
        (bivariateCoefficientBound_monomial_mul hH hf (j.1.val : ℤ) (j.1.val - 1) j.2.val)) i.1 i.2
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.1.val), Int.cast_one, abs_one, one_mul] at hh
      have hj : (j.1.val : ℝ) ≤ d := by exact_mod_cast j.1.isLt.le
      nlinarith
  have hb := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := ((closedFormCoefficientMatrix d f).submatrix a c).map (Int.castRingHom ℝ)) (fun i j => he (a i) (c j))
  rw [show (((closedFormCoefficientMatrix d f).submatrix a c).map (Int.castRingHom ℝ)).det =
    Int.castRingHom ℝ (((closedFormCoefficientMatrix d f).submatrix a c).det) from
      ((Int.castRingHom ℝ).map_det _).symm] at hb
  simpa [nsmul_eq_mul] using hb

end
end CCDN
