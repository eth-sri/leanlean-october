/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Spec.Sec3.Problems
public import ThreeSumApsp.Util.Flag

@[expose] public section

namespace ThreeSumApsp.Spec

theorem exists_sum_lt_iff {n : ℕ} (hn : 1 ≤ n) (A B : List ℤ) (i j : ℕ) (z : ℤ) :
    (∃ k < n, entry n A i k + entry n B k j < z) ↔ minPlusEntry n A B i j < z :=
  ⟨fun ⟨_, hk, h⟩ => (minPlusEntry_le n A B i j hk).trans_lt h,
   fun h => by obtain ⟨k, hk, he⟩ := exists_minPlusEntry_eq hn A B i j; exact ⟨k, hk, he ▸ h⟩⟩

def bitLo (U : ℤ) (t : ℕ) (c : ℤ) : ℤ := -(2 * U) + (((c + 2 * U).toNat / 2 ^ t * 2 ^ t : ℕ) : ℤ)

theorem bitLo_zero {U c : ℤ} (h : -(2 * U) ≤ c) : bitLo U 0 c = c := by
  rw [bitLo, pow_zero, Nat.div_one, Nat.mul_one, Int.toNat_of_nonneg (by linarith)]; ring

theorem bitLo_top {U c : ℤ} {R : ℕ} (h : c + 2 * U < 2 ^ R) : bitLo U R c = -(2 * U) := by
  have hlt : (c + 2 * U).toNat < 2 ^ R := by rw [Int.toNat_lt' (by positivity)]; exact_mod_cast h
  simp [bitLo, Nat.div_eq_of_lt hlt]

theorem le_bitLo (U : ℤ) (t : ℕ) (c : ℤ) : -(2 * U) ≤ bitLo U t c :=
  le_add_of_nonneg_right (Int.natCast_nonneg _)

theorem bitLo_le {U c : ℤ} (h : -(2 * U) ≤ c) (t : ℕ) : bitLo U t c ≤ c := by
  have hle := Int.ofNat_le.2 (Nat.div_mul_le_self (c + 2 * U).toNat (2 ^ t))
  have hcast : ((c + 2 * U).toNat : ℤ) = c + 2 * U := Int.toNat_of_nonneg (by linarith)
  rw [bitLo]; linarith

theorem bitLo_step {U c : ℤ} (h : -(2 * U) ≤ c) (t : ℕ) :
    bitLo U t c = bitLo U (t + 1) c + 2 ^ t * (1 - flag (c < bitLo U (t + 1) c + 2 ^ t)) := by
  have hdiv : ∀ y, y / 2 ^ t * 2 ^ t = y / 2 ^ (t + 1) * 2 ^ (t + 1) +
      if y < y / 2 ^ (t + 1) * 2 ^ (t + 1) + 2 ^ t then 0 else 2 ^ t := fun y => by
    have hp : 0 < 2 ^ t := by positivity
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; generalize 2 ^ t = p at hp
    have hlow := Nat.div_mul_le_self y p; have hhigh := Nat.lt_div_mul_add (a := y) hp
    generalize y / p = q at hlow hhigh
    rcases Nat.even_or_odd' q with ⟨b, rfl | rfl⟩
    · rw [show 2 * b / 2 = b by omega, show b * (p * 2) = 2 * b * p by ring, if_pos hhigh, Nat.add_zero]
    · have hle : b * (p * 2) + p ≤ y := (show _ = (2 * b + 1) * p by ring).trans_le hlow
      rw [show (2 * b + 1) / 2 = b by omega, if_neg (not_lt.2 hle)]; ring
  have hy : ((c + 2 * U).toNat : ℤ) = c + 2 * U := Int.toNat_of_nonneg (by linarith)
  have hpow : ((2 ^ t : ℕ) : ℤ) = 2 ^ t := by push_cast; rfl
  simp only [bitLo, hdiv]
  generalize (c + 2 * U).toNat = y at hy; generalize y / 2 ^ (t + 1) * 2 ^ (t + 1) = z
  rw [← hpow]; generalize 2 ^ t = p
  split_ifs with hlt
  · rw [flag_of (by omega)]; push_cast; ring
  · rw [flag_of_not (by omega)]; push_cast; ring

end ThreeSumApsp.Spec
