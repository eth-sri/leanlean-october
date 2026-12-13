/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! Sharp coefficient control from the integer grid (CCDN Lemma 3.4.1). -/

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Finset

private lemma complex_lagrange_product_bound (s : Finset ℕ) (i k : ℕ) :
    ‖(∏ j ∈ s, Lagrange.basisDivisor (i : ℂ) (j : ℂ)).coeff k‖ ≤
      ∏ j ∈ s, ((j : ℝ) + 1) / |(i : ℝ) - j| := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => by_cases hk : k = 0 <;> simp [coeff_one, hk]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hsub : ‖(i : ℂ) - j‖ = |(i : ℝ) - j| := by
      rw [show (i : ℂ) - j = (((i : ℝ) - j : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
    let a : ℂ := ((i : ℂ) - j)⁻¹
    let b : ℂ := -((i : ℂ) - j)⁻¹ * j
    have he : Lagrange.basisDivisor (i : ℂ) (j : ℂ) = C a * X + C b := by
      simp only [Lagrange.basisDivisor, a, b, neg_mul, map_neg, map_mul, sub_eq_add_neg]; ring
    rw [he, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hH : 0 ≤ ∏ l ∈ s, ((l : ℝ) + 1) / |(i : ℝ) - l| := Finset.prod_nonneg fun _ _ => by positivity
    have hstep : ‖a * (X * ∏ l ∈ s, Lagrange.basisDivisor (i : ℂ) (l : ℂ)).coeff k +
        b * (∏ l ∈ s, Lagrange.basisDivisor (i : ℂ) (l : ℂ)).coeff k‖ ≤
        (‖a‖ + ‖b‖) * ∏ l ∈ s, ((l : ℝ) + 1) / |(i : ℝ) - l| := by
      cases k with
      | zero => simp only [coeff_X_mul_zero, mul_zero, zero_add, norm_mul]; nlinarith [ih 0, norm_nonneg a, norm_nonneg b]
      | succ k =>
        rw [coeff_X_mul]
        have h := norm_add_le (a * (∏ l ∈ s, Lagrange.basisDivisor (i : ℂ) (l : ℂ)).coeff k)
          (b * (∏ l ∈ s, Lagrange.basisDivisor (i : ℂ) (l : ℂ)).coeff (k + 1))
        rw [norm_mul, norm_mul] at h
        nlinarith [mul_le_mul_of_nonneg_left (ih k) (norm_nonneg a), mul_le_mul_of_nonneg_left (ih (k + 1)) (norm_nonneg b)]
    exact hstep.trans_eq (by simp only [a, b, norm_inv, norm_mul, norm_neg, norm_natCast, hsub]; ring)

private lemma integer_grid_lagrange_weight (d i : ℕ) (hi : i ≤ d) :
    (∏ j ∈ (range (d + 1)).erase i, ((j : ℝ) + 1) / |(i : ℝ) - j|) = ((d + 1).choose (i + 1) : ℝ) := by
  classical
  induction d generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ d ih =>
    by_cases hie : i = d + 1
    · subst i; rw [range_add_one, erase_insert (by simp), prod_div_distrib]
      have hn : (∏ j ∈ range (d + 1), ((j : ℝ) + 1)) = ((d + 1).factorial : ℝ) := by
        exact_mod_cast Finset.prod_range_add_one_eq_factorial (d + 1)
      have hd : (∏ j ∈ range (d + 1), |((d + 1 : ℕ) : ℝ) - j|) = ((d + 1).factorial : ℝ) := by
        calc _ = ∏ j ∈ range (d + 1), (((d + 1 - j : ℕ)) : ℝ) := prod_congr rfl fun j hj => by
              have hj' : j ≤ d + 1 := (mem_range.mp hj).le
              rw [Nat.cast_sub hj', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'))]
          _ = _ := by exact_mod_cast (Nat.descFactorial_eq_prod_range (d + 1) (d + 1)).symm.trans (Nat.descFactorial_self (d + 1))
      rw [hn, hd, div_self (by positivity)]; simp
    · rw [range_add_one, erase_insert_of_ne (Ne.symm hie), prod_insert (by simp [mem_erase]), ih i (by omega)]
      have hlt : (i : ℝ) < (d : ℝ) + 1 := by exact_mod_cast (show i < d + 1 by omega)
      rw [Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith)]
      have hh := Nat.choose_mul_succ_eq (d + 1) (i + 1)
      rw [show d + 1 + 1 - (i + 1) = d + 1 - i by omega] at hh
      have hhR := congrArg (fun n : ℕ => (n : ℝ)) hh
      push_cast [Nat.cast_sub (show i ≤ d + 1 by omega)] at hhR
      have hden : (i : ℝ) - ((d : ℝ) + 1) ≠ 0 := by linarith
      field_simp; nlinarith

theorem complex_polynomial_coefficient_bound_of_integer_grid
    (f : ℂ[X]) {d : ℕ} (hd : f.natDegree ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (heval : ∀ i : ℕ, i ≤ d → ‖f.eval (i : ℂ)‖ ≤ H) (k : ℕ) :
    ‖f.coeff k‖ ≤ (3 : ℝ) ^ d * H := by
  have he := Lagrange.eq_interpolate (s := range (d + 1)) (v := fun i : ℕ => (i : ℂ)) (f := f)
    (Nat.cast_injective (R := ℂ)).injOn (by
      rw [card_range, degree_lt_iff_coeff_zero]; exact fun n hn => coeff_eq_zero_of_natDegree_lt (by omega))
  have hs : (∑ i ∈ range (d + 1), ((d + 1).choose (i + 1) : ℝ)) = (2 : ℝ) ^ (d + 1) - 1 := by
    have h := Nat.sum_range_choose (d + 1); rw [Finset.sum_range_succ'] at h
    have hh := congrArg (fun n : ℕ => (n : ℝ)) h; push_cast at hh; norm_num at hh; linarith
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) - 1 ≤ 3 ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ _ (n + 1), pow_succ 3 n]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num) (n := n)]
  conv_lhs => rw [he]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  calc _ ≤ ∑ i ∈ range (d + 1), ‖(C (f.eval (i : ℂ)) * Lagrange.basis (range (d + 1)) (fun j : ℕ => (j : ℂ)) i).coeff k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ range (d + 1), H * ((d + 1).choose (i + 1) : ℝ) := sum_le_sum fun i hi => by
        have hi' : i ≤ d := by have := mem_range.mp hi; omega
        rw [coeff_C_mul, norm_mul]
        exact mul_le_mul (heval i hi') ((integer_grid_lagrange_weight d i hi') ▸
          complex_lagrange_product_bound ((range (d + 1)).erase i) i k) (norm_nonneg _) hH
    _ = H * ((2 : ℝ) ^ (d + 1) - 1) := by rw [← mul_sum, hs]
    _ ≤ H * (3 : ℝ) ^ d := mul_le_mul_of_nonneg_left (hpow d) hH
    _ = _ := mul_comm _ _

end
end CCDN
