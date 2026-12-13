/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec4.ChoosingParameters
public import ThreeSumApsp.Sec4.Theorem30
public import ThreeSumApsp.Util.Asymptotics.Dominated

@[expose] public section

open Finset

namespace ThreeSumApsp

theorem Corollary26.setting_up (D₀ m : ℕ) (hD : 2 ≤ D₀) (hm : m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊) :
    D₀ ≤ D m ∧ D m < 4 * D₀ ∧ 4 ^ (m - 1) < D₀ := by
  obtain rfl : m = Nat.clog 4 D₀ := by rw [hm, ← Real.natCeil_logb_natCast]; norm_num
  have hpos : 1 ≤ Nat.clog 4 D₀ := Nat.clog_pos (by norm_num) hD
  have hlt : 4 ^ (Nat.clog 4 D₀ - 1) < D₀ := Nat.pow_pred_clog_lt_self (b := 4) (x := D₀) (by norm_num) (by omega)
  have hsucc : 4 ^ Nat.clog 4 D₀ = 4 * 4 ^ (Nat.clog 4 D₀ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
  exact ⟨Nat.le_pow_clog (by norm_num) _, by unfold D; omega, hlt⟩

theorem Corollary26.padding {N D₀ : ℕ} (D' : ℕ) (hD : D₀ ≤ D') (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) : padInnerCols D' X * padInnerRows D' Y = X * Y := by
  ext I J; rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective (Fin.castLE hD) (Fin.castLE_injective hD) _ _
    (fun k hk => by simp [padInnerCols, show ¬ (k : ℕ) < D₀ from fun h => hk ⟨⟨k, h⟩, rfl⟩])
    fun k => by simp [padInnerCols, padInnerRows, k.isLt]).symm

structure Sizes where
  D₀ : ℕ
  N : ℕ
  m : ℕ

structure Sizes.SetUp (p : Sizes) : Prop where
  two_le : 2 ≤ p.D₀
  m_eq : p.m = ⌈Real.logb 4 (p.D₀ : ℝ)⌉₊

theorem Sizes.SetUp.le {p : Sizes} (h : p.SetUp) : p.D₀ ≤ D p.m := (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).1
theorem Sizes.SetUp.lt {p : Sizes} (h : p.SetUp) : D p.m < 4 * p.D₀ := (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).2.1
theorem Sizes.SetUp.gt {p : Sizes} (h : p.SetUp) : 4 ^ (p.m - 1) < p.D₀ := (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).2.2

theorem Sizes.SetUp.m_pos {p : Sizes} (h : p.SetUp) : 1 ≤ p.m :=
  Nat.pos_of_ne_zero fun h0 => by have := h.le; have := h.two_le; rw [h0, D, pow_zero] at *; omega

theorem padded_le (a : ℝ) (k : ℕ) :
    Dominated Sizes.SetUp (fun p => (D p.m : ℝ) ^ a * Real.log (D p.m) ^ k)
      fun p => (p.D₀ : ℝ) ^ a * Real.log p.D₀ ^ k := by
  refine .of_le_const_mul (C := 4 ^ |a| * 3 ^ k) (by positivity) fun ⟨D₀, _, m⟩ h => ?_
  have htwo : (2 : ℝ) ≤ D₀ := by exact_mod_cast h.two_le
  have hD₀ : (0 : ℝ) < D₀ := by linarith
  have hle4 : (D m : ℝ) ≤ 4 * D₀ := by exact_mod_cast h.lt.le
  have hpow : (D m : ℝ) ^ a ≤ 4 ^ |a| * (D₀ : ℝ) ^ a := by
    rw [show (D m : ℝ) ^ a = ((D m : ℝ) / D₀) ^ a * (D₀ : ℝ) ^ a by
      rw [← Real.mul_rpow (by positivity) hD₀.le, div_mul_cancel₀ _ hD₀.ne']]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le ((one_le_div hD₀).2 (by exact_mod_cast h.le)) (le_abs_self a)).trans
        (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hD₀).2 hle4) (abs_nonneg a))) (by positivity)
  have hlog : Real.log (D m) ≤ 3 * Real.log D₀ :=
    (Real.log_le_log (cast_D_pos m) hle4).trans <| by
      rw [Real.log_mul (by norm_num) hD₀.ne', Real.log_four]; linarith [Real.log_le_log two_pos htwo]
  exact (mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hlog k) (by positivity) (by positivity)).trans_eq
    (by rw [mul_pow]; ring)

noncomputable def switchOf (θ : ℝ) (m : ℕ) : ℕ := ⌈θ * (m : ℝ)⌉₊

theorem switchOf_le {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) : switchOf θ m ≤ m :=
  Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg m) hθ)

theorem sum_alpha_le {x : ℝ} (hx : 0 < x) (h9x : 1 ≤ 9 * x) {m t : ℕ} (htm : t ≤ m) :
    ∑ d ∈ range (t + 1), (alpha m d : ℝ) ≤ (9 * x) ^ t * (1 + 1 / x) ^ m := by
  have hterm : ∀ d ∈ range (t + 1), (alpha m d : ℝ) ≤ (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
    fun d hd => by
      have : (9 * x) ^ d ≤ (9 * x) ^ t := pow_le_pow_right₀ h9x (by rw [mem_range] at hd; omega)
      calc (alpha m d : ℝ) = (9 * x) ^ d * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
            rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow, show 9 * x * (1 / x) = 9 by field_simp]; push_cast; ring
        _ ≤ _ := by gcongr
  calc ∑ d ∈ range (t + 1), (alpha m d : ℝ)
      ≤ ∑ d ∈ range (t + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := sum_le_sum hterm
    _ ≤ ∑ d ∈ range (m + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
    _ = (9 * x) ^ t * (1 + 1 / x) ^ m := by rw [← mul_sum, ← add_pow, add_comm]

theorem rpow_mul_pow_eq_D_rpow_qOf {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℕ) :
    (9 * ((1 - θ) / θ)) ^ (θ * (m : ℝ)) * (1 + 1 / ((1 - θ) / θ)) ^ m = (D m : ℝ) ^ qOf θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  rw [← exp_entropy_eq_D_rpow_qOf, show 1 + 1 / ((1 - θ) / θ) = (1 - θ)⁻¹ by field_simp; ring,
    Real.rpow_def_of_pos (by positivity), ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
    ← Real.exp_add, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
    Real.log_div h1θ.ne' hθ0.ne', entropy]
  congr 1; ring

end ThreeSumApsp
