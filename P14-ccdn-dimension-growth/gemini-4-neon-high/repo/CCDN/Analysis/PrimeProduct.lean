/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace CCDN

theorem sum_log_prime_powers_le_log (P : Finset ℕ) (e : ℕ → ℕ) {D : ℤ}
    (hD : 0 < D) (hP : ∀ p ∈ P, Nat.Prime p)
    (hdiv : ∀ p ∈ P, (p : ℤ) ^ e p ∣ D) :
    (∑ p ∈ P, (e p : ℝ) * Real.log p) ≤ Real.log D := by
  have hdvd : (∏ p ∈ P, (p : ℤ) ^ e p) ∣ D := Finset.prod_dvd_of_coprime
    (fun p hp q hq hpq => (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)).pow)
    hdiv
  have hpR : ∀ p ∈ P, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hP p hp).pos
  have hlog := Real.log_le_log (Finset.prod_pos fun p hp => pow_pos (hpR p hp) _)
    (by exact_mod_cast Int.le_of_dvd hD hdvd : (∏ p ∈ P, (p : ℝ) ^ e p) ≤ D)
  rw [Real.log_prod fun p hp => (pow_pos (hpR p hp) _).ne'] at hlog
  simpa only [Real.log_pow] using hlog

end CCDN
