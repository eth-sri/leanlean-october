/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Projection.CurvePrimitivePair
public import CCDN.Projection.InfinityParameterReduction
import CCDN.Algebra.BoundedLinearSeparation
import CCDN.Algebra.CoordinatePowerGeneration
import Mathlib.Algebra.Polynomial.OfFn

/-! Bounded integer moment form avoiding a finite set of nonzero directions. -/

@[expose] public section
namespace CCDN
noncomputable section

lemma momentCoordinate_homogeneous (K : Type*) [Field K] (n k : ℕ) :
    (momentCoordinate K n k).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem exists_bounded_moment_nonvanishing {K ι : Type*} [Field K] [CharZero K]
    [Fintype ι] {n : ℕ} (v : ι → Fin n → K) (hv : ∀ i, v i ≠ 0) :
    ∃ k : ℕ, k ≤ n * Fintype.card ι ∧ ∀ i, ∑ j : Fin n, v i j * (k : K) ^ j.val ≠ 0 := by
  classical
  let P (i : ι) : Polynomial K := Polynomial.ofFn n (v i)
  have hPn (i : ι) : P i ≠ 0 := fun he => hv i <| funext fun j => by
    simpa only [P, Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt, Polynomial.coeff_zero, Pi.zero_apply] using
      congrArg (fun q : Polynomial K => q.coeff j.val) he
  have hPd (i : ι) : (P i).natDegree ≤ n := by
    cases n with
    | zero => simp [P]
    | succ n => exact (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) _).le
  let Q := ∏ i, P i
  have hd : Q.natDegree ≤ n * Fintype.card ι :=
    (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => n) fun i _ => hPd i).trans_eq (by simp [Nat.mul_comm])
  obtain ⟨k, hk, hval⟩ := polynomial_exists_small_nat_eval_ne_zero Q (Finset.prod_ne_zero_iff.mpr fun i _ => hPn i)
  refine ⟨k, hk.trans hd, fun i => ?_⟩
  have hp : (∏ i, (P i).eval (k : K)) ≠ 0 := by simpa only [Q, Polynomial.eval_prod] using hval
  simpa only [P, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using
    Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

theorem filtration_recurrence_of_infinity_avoidance {K L σ : Type*}
    [Field K] [Field L] [Algebra K L] [IsAlgClosed L] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (l : MvPolynomial σ K) (hl : l.IsHomogeneous 1)
    (hzero : ∀ z ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I ⊔ Ideal.span {l}), z = 0) :
    ∃ N : ℕ, ∀ m ≥ N, filteredCoordinateSpace I (m + 1) =
      filteredCoordinateSpace I m ⊔ (filteredCoordinateSpace I m).map
        (LinearMap.mulLeft K ((Ideal.Quotient.mk I) l)) := by
  obtain ⟨N, hN, hred⟩ := exists_power_reductions_of_infinity_avoidance I l hl hzero
  exact ⟨Fintype.card σ * N, eventual_generation_of_power_reductions I l hl.totalDegree_le N hN hred⟩

end
end CCDN
