/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace CCDN
noncomputable section
open Finset

lemma hypersurface_rank_binomial_bounds {r d M s : ℕ} (hdM : d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M) :
    d * (r + (M - d)).choose r ≤ s ∧ s ≤ d * (r + M).choose r := by
  have hsum (k : ℕ) : ∀ m, (∑ i ∈ range m, (r + 1 + k + i).choose r) + (r + 1 + k).choose (r + 1) =
      (r + 1 + k + m).choose (r + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, show r + 1 + k + (m + 1) = (r + 1 + k + m) + 1 by omega]
      have := Nat.choose_succ_succ' (r + 1 + k + m) r; omega
  have hs : s = ∑ i ∈ range d, (r + 1 + (M - d) + i).choose r := by
    have hh := hsum (M - d) d
    rw [show r + 1 + (M - d) + d = r + 1 + M by omega] at hh
    rw [← Nat.choose_symm_add (a := r + 1) (b := M - d), ← Nat.choose_symm_add (a := r + 1) (b := M)] at hr
    omega
  rw [hs]
  exact ⟨by simpa using sum_le_sum (s := range d) fun i _ => Nat.choose_le_choose r (show r + (M - d) ≤ r + 1 + (M - d) + i by omega),
    by simpa using sum_le_sum (s := range d) fun i hi => Nat.choose_le_choose r (by have := mem_range.mp hi; omega : r + 1 + (M - d) + i ≤ r + M)⟩

theorem hypersurface_rank_power_bounds {r d M s : ℕ} (hdM : d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M) :
    (d : ℝ) * ((M : ℝ) - d + 1) ^ r / (r.factorial : ℝ) ≤ s ∧
      (s : ℝ) ≤ (d : ℝ) * ((M : ℝ) + r) ^ r / (r.factorial : ℝ) := by
  obtain ⟨hlo, hhi⟩ := hypersurface_rank_binomial_bounds hdM hr
  have hl : ((M : ℝ) - d + 1) ^ r / (r.factorial : ℝ) ≤ (r + (M - d)).choose r := by
    have h := Nat.pow_le_choose (α := ℝ) r (r + (M - d))
    rw [show r + (M - d) + 1 - r = M - d + 1 by omega] at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hdM] using h
  have hu : ((r + M).choose r : ℝ) ≤ ((M : ℝ) + r) ^ r / (r.factorial : ℝ) := by
    simpa only [Nat.cast_add, add_comm] using Nat.choose_le_pow_div (α := ℝ) r (r + M)
  have hloR : (d : ℝ) * ((r + (M - d)).choose r : ℝ) ≤ s := by exact_mod_cast hlo
  have hhiR : (s : ℝ) ≤ (d : ℝ) * ((r + M).choose r : ℝ) := by exact_mod_cast hhi
  exact ⟨by simpa only [← mul_div_assoc] using (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)).trans hloR,
    hhiR.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d))⟩

end
end CCDN
