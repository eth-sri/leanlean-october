module

public import Mathlib

/-!
# Trace of a matrix power as a sum over closed chains

For a square matrix `A` indexed by a finite type `S` and `m ≥ 1`,
`tr (A ^ m) = ∑_{x : Fin m → S} ∏_{j : Fin m} A (x j) (x (j + 1 mod m))`.
-/

@[expose] public section

open Finset Matrix

namespace PottsDiscontinuity.SixVertex

/-- Matrix power entries as sums over chains `x₀ = a, x₁, …, x_m` ending in `b`. -/
theorem pow_succ_apply_chain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (m : ℕ) (a b : S) :
    (A ^ (m + 1)) a b = ∑ x : Fin (m + 1) → S,
      if x 0 = a then (∏ j : Fin m, A (x j.castSucc) (x j.succ)) * A (x (Fin.last m)) b else 0 := by
  induction m generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    rw [← Equiv.sum_comp  (Fin.snocEquiv fun _  => S), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    have hx : ∀ i : Fin m, (Fin.snoc x c : Fin _ → S) i.castSucc.succ = x i.succ := by
      grind [Fin.snoc_castSucc]
    simp_all [Fin.prod_univ_castSucc]

/-- `tr (A ^ (m + 1))` as a sum over closed chains of length `m + 1`. -/
theorem trace_pow_succ_eq_sum_chain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (m : ℕ) :
    Matrix.trace (A ^ (m + 1)) = ∑ x : Fin (m + 1) → S,
      ∏ j : Fin (m + 1), A (x j) (x (finRotate (m + 1) j)) := by
  simp_all [Matrix.trace, pow_succ_apply_chain, Finset.sum_comm, Fin.prod_univ_castSucc]

end PottsDiscontinuity.SixVertex
