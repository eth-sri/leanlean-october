/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
import Mathlib.Algebra.BigOperators.Fin

/-! Slicing a finite set by a bounded integral parameter. -/

@[expose] public section
namespace CCDN
open MvPolynomial

lemma card_le_of_integer_fibers {α : Type*} (S : Finset α) (k : α → ℤ)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hk : ∀ x ∈ S, |(k x : ℝ)| ≤ R)
    (hc : ∀ t, ((S.filter fun x => k x = t).card : ℝ) ≤ C) :
    (S.card : ℝ) ≤ C * (2 * R + 1) := by
  have hsub : S.image k ⊆ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have h : |k x| ≤ ⌊R⌋ := Int.le_floor.mpr (by simpa using hk x hx)
    exact Finset.mem_Icc.mpr (abs_le.mp h)
  have hl : ((S.image k).card : ℝ) ≤ 2 * R + 1 := by
    have h := Finset.card_le_card hsub
    rw [Int.card_Icc] at h
    have h' := Int.floor_nonneg.mpr hR
    exact (Nat.cast_le.mpr h).trans (by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith [Int.floor_le R])
  rw [Finset.card_eq_sum_card_image k S, Nat.cast_sum]
  apply (Finset.sum_le_card_nsmul _ _ C fun t _ => hc t).trans
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hl hC

lemma mem_integer_zeros {n : ℕ} {f : MvPolynomial (Fin n) ℤ} {B : ℝ} {x : IntPoint n} :
    x ∈ integralPoints (zeroLocus (map (Int.castRingHom ℚ) f)) B ↔
      InBox x B ∧ eval x f = 0 := by
  rw [mem_integralPoints]
  change _ ∧ eval (Int.castRingHom ℚ ∘ x) _ = 0 ↔ _
  rw [← show Int.castRingHom ℚ (eval x f) = _ from map_eval (Int.castRingHom ℚ) x f]
  simp

end CCDN
