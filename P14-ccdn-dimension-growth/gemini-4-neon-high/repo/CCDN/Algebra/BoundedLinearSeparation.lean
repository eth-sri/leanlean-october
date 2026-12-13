/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots

/-! A finite family of distinct coordinate vectors is separated by a bounded
integer linear form on the moment curve (1,t,...,t^(n-1)). The proof avoids
an unquantified genericity argument. -/

@[expose] public section
namespace CCDN
noncomputable section

/-- In characteristic zero, a nonzero polynomial `P` does not vanish at some natural number
`k ≤ P.natDegree`. -/
lemma polynomial_exists_small_nat_eval_ne_zero {K : Type*} [Field K] [CharZero K]
    (P : Polynomial K) (hP : P ≠ 0) :
    ∃ k : ℕ, k ≤ P.natDegree ∧ P.eval (k : K) ≠ 0 := by
  by_contra! hn
  exact hP <| Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun k : Fin (P.natDegree + 1) => (k.val : K))
    (fun _ _ h => Fin.ext (Nat.cast_injective h)) (fun i => hn i.val (by omega)) (by simp)

/-- Bounded integer moment-curve coefficients separate every pair of a finite
family of distinct vectors. -/
theorem exists_bounded_moment_separation {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] [DecidableEq ι] {n : ℕ}
    (v : ι → Fin n → K) (hv : Function.Injective v) :
    ∃ k : ℕ, k ≤ n * (Fintype.card ι) ^ 2 ∧
      Function.Injective (fun i => ∑ j : Fin n, v i j * (k : K) ^ j.val) := by
  classical
  let T := {t : ι × ι // t.1 ≠ t.2}
  let P (t : T) : Polynomial K := Polynomial.ofFn n fun j => v t.1.1 j - v t.1.2 j
  have hQ : (∏ t : T, P t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ he =>
    t.2 <| hv <| funext fun j => by
      simpa [P, Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt, sub_eq_zero] using
        congrArg (fun q : Polynomial K => q.coeff j.val) he
  have hd : (∏ t : T, P t).natDegree ≤ n * (Fintype.card ι) ^ 2 := by
    calc _ ≤ ∑ _t : T, n := (Polynomial.natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun t _ => by
            cases n with
            | zero => simp [P]
            | succ n => exact Nat.le_of_lt (Polynomial.ofFn_natDegree_lt (by omega) _))
      _ = Fintype.card T * n := by simp
      _ ≤ (Fintype.card ι) ^ 2 * n := Nat.mul_le_mul_right n (by
          simpa only [Fintype.card_prod, pow_two] using
            Fintype.card_subtype_le (fun t : ι × ι => t.1 ≠ t.2))
      _ = _ := Nat.mul_comm _ _
  obtain ⟨k, hk, hval⟩ := polynomial_exists_small_nat_eval_ne_zero _ hQ
  refine ⟨k, hk.trans hd, fun i j he => ?_⟩
  by_contra hij
  let t : T := ⟨(i, j), hij⟩
  refine (Finset.prod_ne_zero_iff.mp (by simpa [Polynomial.eval_prod] using hval)) t (Finset.mem_univ t) ?_
  simp only [P, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial, t]
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using he

end
end CCDN
