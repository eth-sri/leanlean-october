/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.AuxiliaryPolynomial.HypersurfacePositionHeight

@[expose] public section
namespace CCDN

theorem affine_coefficient_height_cutoff (n d : ℕ) {A B : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hheight : B / A ≤ ((n + d).choose d : ℝ) * Real.log ((n + d).choose d) +
      ((n + d).choose d : ℝ) * d * Real.log B) :
    B ≤ 4 * A ^ 2 * ((d : ℝ) + 1) ^ (4 * n + 2) := by
  let N : ℝ := (n + d).choose d
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.choose_pos (by omega : d ≤ n + d)
  have hlogB : Real.log B ≤ 2 * Real.sqrt B := by
    have := Real.log_le_rpow_div (by linarith : 0 ≤ B) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have ht : 1 ≤ Real.sqrt B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
  have hNsq : N ≤ N ^ 2 := by nlinarith
  have hfirst : N * Real.log N ≤ N ^ 2 * Real.sqrt B :=
    (by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith : 0 ≤ N)) (by linarith : 0 ≤ N)] : N * Real.log N ≤ N ^ 2).trans
      (le_mul_of_one_le_right (sq_nonneg N) ht)
  have hsec : N * d * Real.log B ≤ 2 * N ^ 2 * d * Real.sqrt B := calc
    _ ≤ N * d * (2 * Real.sqrt B) := by gcongr
    _ ≤ N ^ 2 * d * (2 * Real.sqrt B) := by gcongr
    _ = _ := by ring
  have hmain : B ≤ (A * N ^ 2 * (1 + 2 * d)) * Real.sqrt B :=
    by nlinarith only [(div_le_iff₀ (by linarith : 0 < A)).mp hheight,
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsec) (by linarith : 0 ≤ A)]
  have hroot : Real.sqrt B ≤ 2 * A * N ^ 2 * (d + 1) := by
    have h1 : Real.sqrt B ≤ A * N ^ 2 * (1 + 2 * d) := (mul_le_mul_iff_right₀ (by linarith)).mp
      (by simpa only [← pow_two, Real.sq_sqrt (by linarith : 0 ≤ B), mul_comm] using hmain)
    nlinarith only [h1, show 0 ≤ A * N ^ 2 by positivity]
  have hsq : B ≤ 4 * A ^ 2 * N ^ 4 * ((d : ℝ) + 1) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hroot 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ B)] at this; linarith
  have hcnt : N ≤ ((d : ℝ) + 1) ^ n := by
    dsimp [N]; rw [← Nat.choose_symm_add, Nat.add_comm n d]; exact_mod_cast Nat.choose_add_le_add_one_pow d n
  calc B ≤ 4 * A ^ 2 * N ^ 4 * ((d : ℝ) + 1) ^ 2 := hsq
    _ ≤ 4 * A ^ 2 * (((d : ℝ) + 1) ^ n) ^ 4 * ((d : ℝ) + 1) ^ 2 := by gcongr
    _ = _ := by rw [pow_add, Nat.mul_comm 4 n, pow_mul]; ring

theorem polynomial_box_projective_power_bound {r d k : ℕ}
    (hr : 0 < r) (hd : 0 < d) {S B : ℝ} (hS : 1 ≤ S) (hB : 1 ≤ B)
    (hbound : B ≤ S * ((d : ℝ) + 1) ^ k) :
    B ^ (((r : ℝ) + 1) / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ)))) ≤
      Real.exp (Real.log S + (k : ℝ) * ((r : ℝ) + 1)) * B ^ (1 / (d : ℝ) ^ (1 / (r : ℝ))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hroot : (1 : ℝ) ≤ (d : ℝ) ^ (1 / (r : ℝ)) := Real.one_le_rpow hd1 (by positivity)
  have hlog := Real.log_le_log (by linarith : 0 < B) hbound
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog
  have hstep : Real.log B ≤ (Real.log S + (k : ℝ) * ((r : ℝ) + 1)) * ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ))) := by
    nlinarith only [hlog,
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr1 hroot) (Real.log_nonneg hS),
      mul_le_mul_of_nonneg_left (log_nat_add_one_le_root hr hd) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hr1 (show 0 ≤ (k : ℝ) * ((r : ℝ) + 1) * (d : ℝ) ^ (1 / (r : ℝ)) by positivity)]
  have hpow : B ^ (1 / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ)))) ≤ Real.exp (Real.log S + (k : ℝ) * ((r : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, ← div_eq_mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr hstep
  rw [show ((r : ℝ) + 1) / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ))) =
      1 / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ))) + 1 / (d : ℝ) ^ (1 / (r : ℝ)) by field_simp; ring,
    Real.rpow_add (by linarith)]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

end CCDN
