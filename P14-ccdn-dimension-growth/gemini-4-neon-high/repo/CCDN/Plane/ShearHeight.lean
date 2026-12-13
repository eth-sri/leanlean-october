/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.ShearNormalization

/-! Explicit coefficient-height bounds for the bounded integral shear. -/

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

private lemma bivariateCoefficientBound_shear_linear_pow (a : ℤ) (n : ℕ) :
    BivariateCoefficientBound ((C X + C (C a) * X : ℤ[X][X]) ^ n) ((1 + |(a : ℝ)|) ^ n) := by
  induction n with
  | zero =>
    intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [coeff_one, hi, hj]
  | succ n ih =>
    rw [pow_succ', pow_succ']
    have h₁ := bivariateCoefficientBound_monomial_mul (by positivity) ih 1 0 1
    have h₂ := bivariateCoefficientBound_monomial_mul (by positivity) ih a 1 0
    intro i j
    have he : monomial 0 (monomial 1 (1 : ℤ)) * (C X + C (C a) * X) ^ n +
        monomial 1 (monomial 0 a) * (C X + C (C a) * X) ^ n =
        (C X + C (C a) * X) * (C X + C (C a) * X) ^ n := by
      simp only [← C_mul_X_pow_eq_monomial, pow_zero, pow_one, map_one, one_mul, mul_one]; ring
    rw [← he, coeff_add, coeff_add, Int.cast_add]
    exact (abs_add_le _ _).trans <| (add_le_add (h₁ i j) (h₂ i j)).trans_eq (by simp; ring)

theorem bivariateShear_bounded_coefficient_bound (a d : ℕ) (ha : a ≤ d)
    (f : ℤ[X][X]) (hd : bivariateTotalDegree f ≤ d)
    (H : ℝ) (hH : 0 ≤ H) (hf : BivariateCoefficientBound f H) :
    BivariateCoefficientBound (bivariateShear ℤ (a : ℤ) f) (((d : ℝ) + 1) ^ (d + 2) * H) := by
  classical
  have hX0 : bivariateShear ℤ (a : ℤ) (X : ℤ[X][X]) = X := by
    rw [← bivariatePolynomialEquiv_X_zero, bivariateShear_equiv]
    change bivariatePolynomialEquiv ℤ (MvPolynomial.aeval _ (MvPolynomial.X 0)) = _
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, bivariatePolynomialEquiv_X_zero]
  have hX1 : bivariateShear ℤ (a : ℤ) (C X : ℤ[X][X]) = C X + C (C (a : ℤ)) * X := by
    rw [← bivariatePolynomialEquiv_X_one, bivariateShear_equiv]
    change bivariatePolynomialEquiv ℤ (MvPolynomial.aeval _ (MvPolynomial.X 1)) = _
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul,
      bivariatePolynomialEquiv_X_one, bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_C]
  have he := bivariateGridPolynomial_reconstruct (d + 1) f (inBivariateGrid_of_totalDegree_lt _ _ (by omega))
  change (∑ k : BivariateGrid (d + 1), monomial k.1.1 (monomial k.2.1 ((f.coeff k.1.1).coeff k.2.1))) = f at he
  have hmon (k : BivariateGrid (d + 1)) :
      BivariateCoefficientBound (bivariateShear ℤ (a : ℤ) (monomial k.1.1 (monomial k.2.1 ((f.coeff k.1.1).coeff k.2.1))))
        (H * (1 + |(a : ℝ)|) ^ d) := by
    have hm : monomial k.1.1 (monomial k.2.1 ((f.coeff k.1.1).coeff k.2.1)) =
        C (C ((f.coeff k.1.1).coeff k.2.1)) * (X : ℤ[X][X]) ^ k.1.1 * (C X) ^ k.2.1 := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]; ring
    rw [hm, map_mul, map_mul, map_pow, map_pow, hX0, hX1,
      show bivariateShear ℤ (a : ℤ) (C (C ((f.coeff k.1.1).coeff k.2.1))) = C (C ((f.coeff k.1.1).coeff k.2.1)) from
        (bivariateShear ℤ (a : ℤ)).commutes _,
      show C (C ((f.coeff k.1.1).coeff k.2.1)) * (X : ℤ[X][X]) ^ k.1.1 =
        monomial k.1.1 (monomial 0 ((f.coeff k.1.1).coeff k.2.1)) by
        simp only [← C_mul_X_pow_eq_monomial, pow_zero, mul_one]]
    exact bivariateCoefficientBound_mono
      (bivariateCoefficientBound_monomial_mul (by positivity)
        (bivariateCoefficientBound_shear_linear_pow a k.2.1) ((f.coeff k.1.1).coeff k.2.1) k.1.1 0)
      (mul_le_mul (hf _ _) (pow_le_pow_right₀ (by linarith [abs_nonneg ((a : ℤ) : ℝ)]) (by omega)) (by positivity) hH)
  intro i j
  rw [← he, map_sum, finsetSum_coeff, finsetSum_coeff, Int.cast_sum]
  have hsum : |(∑ k : BivariateGrid (d + 1), (((bivariateShear ℤ (a : ℤ) (monomial k.1.1
        (monomial k.2.1 ((f.coeff k.1.1).coeff k.2.1)))).coeff i).coeff j : ℝ))| ≤
      ((d : ℝ) + 1) ^ 2 * H * (1 + |(a : ℝ)|) ^ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ => hmon k i j).trans_eq ?_
    simp [BivariateGrid]; ring
  refine hsum.trans ?_
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
  have haR : (a : ℝ) ≤ d := by exact_mod_cast ha
  calc _ ≤ ((d : ℝ) + 1) ^ 2 * H * ((d : ℝ) + 1) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)
    _ = _ := by rw [pow_add]; ring

end
end CCDN
