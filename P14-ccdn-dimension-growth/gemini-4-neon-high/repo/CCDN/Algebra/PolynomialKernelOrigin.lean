/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
import CCDN.Algebra.PolynomialMatrixSpecialization

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix

theorem polynomial_matrix_kernel_nonzero_at_zero {K ι κ : Type*} [Field K] [CharZero K]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ (Polynomial K))
    (hA : ∀ k : ℕ, ¬ Function.Injective (A.map (Polynomial.evalRingHom (k : K))).mulVecLin) :
    ∃ v : κ → Polynomial K, A *ᵥ v = 0 ∧ ∃ j, (v j).eval 0 ≠ 0 := by
  classical
  let f := algebraMap (Polynomial K) (RatFunc K)
  have hgen : ¬ Function.Injective (A.map f).mulVecLin := fun hi => by
    obtain ⟨k, hk⟩ := polynomial_matrix_injective_specialization A hi; exact hA k hk
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hgen
  let u := x - y
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hMu : (A.map f) *ᵥ u = 0 := by change (A.map f).mulVecLin (x - y) = 0; rw [map_sub, hxy, sub_self]
  obtain ⟨q, C, hq, hC⟩ := ratFunc_matrix_common_denominator (fun i (_ : Unit) => u i)
  let w : κ → Polynomial K := fun i => C i ()
  have hw0 : w ≠ 0 := fun hz => hu (funext fun i => (mul_eq_zero.mp (by
    have := hC i (); rw [show C i () = 0 from congrFun hz i, map_zero] at this; exact this.symm)).resolve_left (RatFunc.algebraMap_ne_zero hq))
  have hAw : A *ᵥ w = 0 := funext fun i => RatFunc.algebraMap_injective K (by
    change f (∑ j, A i j * w j) = f 0; rw [map_sum, map_zero]
    simp only [map_mul, show ∀ j, f (w j) = f q * u j from fun j => hC j ()]
    have hh : ∑ j, f (A i j) * u j = 0 := congrFun hMu i
    calc ∑ j, f (A i j) * (f q * u j) = f q * ∑ j, f (A i j) * u j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hh, mul_zero])
  have hex : ∃ N : ℕ, ∃ i, (w i).coeff N ≠ 0 := by by_contra! h; exact hw0 (funext fun i => by ext N; exact h N i)
  let N := Nat.find hex
  choose v hv using fun i => Polynomial.X_pow_dvd_iff.mpr fun m hm => by by_contra hn; exact Nat.find_min hex hm ⟨i, hn⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hex
  refine ⟨v, funext fun i => mul_left_cancel₀ (pow_ne_zero N (Polynomial.X_ne_zero : (X : Polynomial K) ≠ 0)) (by
    simp only [Pi.zero_apply, mul_zero]; change X ^ N * (∑ t, A i t * v t) = 0; rw [Finset.mul_sum]
    have hh : ∑ t, A i t * w t = 0 := congrFun hAw i
    rw [← hh]; exact Finset.sum_congr rfl fun t _ => by rw [hv t]; ring),
    j, by rw [← Polynomial.coeff_zero_eq_eval_zero]
          have hc : (w j).coeff N = (v j).coeff 0 := by
            rw [hv j]; simpa only [zero_add] using Polynomial.coeff_X_pow_mul (v j) N 0
          exact hc ▸ hj⟩

end
end CCDN
