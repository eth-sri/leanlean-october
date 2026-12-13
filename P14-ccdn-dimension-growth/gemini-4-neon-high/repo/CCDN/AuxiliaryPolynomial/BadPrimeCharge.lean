/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Analysis.PrimeCutoff
public import CCDN.AuxiliaryPolynomial.DegreeBound
import CCDN.Analysis.PrimeProduct

@[expose] public section
namespace CCDN
noncomputable section
open Finset Real

lemma prime_divisor_log_sum_le (P : Finset ℕ) {D : ℤ} (hD : 0 < D)
    (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, (p : ℤ) ∣ D) :
    (∑ p ∈ P, Real.log p) ≤ Real.log D := by
  simpa only [Nat.cast_one, one_mul] using sum_log_prime_powers_le_log P (fun _ => 1)
    hD hP (fun p hp => by simpa only [pow_one] using hdiv p hp)

lemma prime_divisor_charge_le (P : Finset ℕ) {D : ℤ} (hD : 0 < D)
    (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, (p : ℤ) ∣ D)
    {T : ℝ} (hT : 0 < T) (hlo : ∀ p ∈ P, T ≤ (p : ℝ)) :
    (∑ p ∈ P, Real.log p / p) ≤ Real.log D / T := calc
  _ ≤ ∑ p ∈ P, Real.log p / T := sum_le_sum fun p hp => div_le_div_of_nonneg_left (by positivity) hT (hlo p hp)
  _ = (∑ p ∈ P, Real.log p) / T := (sum_div _ _ _).symm
  _ ≤ _ := div_le_div_of_nonneg_right (prime_divisor_log_sum_le P hD hP hdiv) hT.le

theorem bad_prime_charge_of_height (P : Finset ℕ) {D : ℤ} (hD : 0 < D)
    (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, (p : ℤ) ∣ D)
    {L H : ℝ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hlo : ∀ p ∈ P, L < (p : ℝ))
    (hheight : Real.log D ≤ L * H) :
    (∑ p ∈ P, Real.log p / p) ≤ Real.log H + 2 * mertensError + 1 := by
  classical
  let T := L * H
  have hLT : L ≤ T := le_mul_of_one_le_right (by linarith) hH
  let U := (Ioc 0 ⌊L⌋₊).filter Nat.Prime
  let V := (Ioc 0 ⌊T⌋₊).filter Nat.Prime
  have hUV : U ⊆ V := fun p hp =>
    (prime_mem_upto_iff (by linarith) (mem_filter.mp hp).2).mpr
      (((prime_mem_upto_iff (by linarith) (mem_filter.mp hp).2).mp hp).trans hLT)
  have hPV : P.filter (fun p : ℕ => (p : ℝ) ≤ T) ⊆ V \ U := fun p hp =>
    mem_sdiff.mpr ⟨(prime_mem_upto_iff (by linarith) (hP p (mem_filter.mp hp).1)).mpr (mem_filter.mp hp).2,
      fun hu => (not_le_of_gt (hlo p (mem_filter.mp hp).1))
        ((prime_mem_upto_iff (by linarith) (hP p (mem_filter.mp hp).1)).mp hu)⟩
  have hlow : (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ T), Real.log p / p) ≤
      Real.log T - Real.log L + 2 * mertensError := by
    have hsum : (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ T), Real.log p / p) ≤
        ∑ p ∈ V \ U, Real.log p / p :=
      sum_le_sum_of_subset_of_nonneg hPV fun _ _ _ => by positivity
    have hsd := sum_sdiff hUV (f := fun p : ℕ => Real.log p / p)
    have hl := (abs_le.mp (Mertens.prime_sum_bounded_error hL)).1
    have ht := (abs_le.mp (Mertens.prime_sum_bounded_error (hL.trans hLT))).2
    linarith only [hsum, hsd, hl, ht]
  have hhigh := prime_divisor_charge_le (P.filter fun p : ℕ => ¬(p : ℝ) ≤ T) hD
    (fun p hp => hP p (mem_filter.mp hp).1) (fun p hp => hdiv p (mem_filter.mp hp).1)
    (by linarith) (fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
  have hsplit := sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ T) (fun p : ℕ => Real.log p / p)
  have ht : Real.log D / T ≤ 1 := (div_le_one (by positivity)).mpr hheight
  rw [show Real.log T = Real.log L + Real.log H from Real.log_mul (by linarith) (by linarith)] at hlow
  linarith only [hlow, hhigh, hsplit, ht]

end
end CCDN
