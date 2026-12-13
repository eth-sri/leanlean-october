/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.IntegerCoefficientHeight
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Coefficient-height bounds for evaluating a polynomial on a bounded box. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem polynomial_eval₂_box_bound {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℤ) (H A : ℝ) (hH : 0 ≤ H) (hA : 1 ≤ A)
    (hf : CoefficientHeightLE f H) (v : σ → ℝ) (hv : ∀ i, |v i| ≤ A) :
    |eval₂ (Int.castRingHom ℝ) v f| ≤
      ((f.totalDegree : ℝ) + 1) ^ Fintype.card σ * H * A ^ f.totalDegree := by
  classical
  have hcard : f.support.card ≤ (f.totalDegree + 1) ^ Fintype.card σ := by
    let ψ : {e // e ∈ f.support} → σ → Fin (f.totalDegree + 1) := fun e i =>
      ⟨e.1 i, Nat.lt_succ_of_le ((degreeOf_le_iff.mp le_rfl e.1 e.2).trans (degreeOf_le_totalDegree f i))⟩
    simpa using Fintype.card_le_of_injective ψ fun _ _ h =>
      Subtype.ext (Finsupp.ext fun i => congrArg (fun w => (w i).val) h)
  rw [eval₂_eq']
  have h1 : |∑ e ∈ f.support, (Int.castRingHom ℝ) (f.coeff e) * ∏ i, v i ^ e i| ≤
      (f.support.card : ℝ) * H * A ^ f.totalDegree :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => H * A ^ f.totalDegree) fun e he => by
        have hd : ∑ i, e i ≤ f.totalDegree := by
          simpa only [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)] using le_totalDegree he
        have hp : |∏ i, v i ^ e i| ≤ A ^ f.totalDegree := by
          rw [Finset.abs_prod]
          exact ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _).trans_eq
            (Finset.prod_pow_eq_pow_sum _ _ _)).trans (pow_le_pow_right₀ hA hd)
        rw [abs_mul]; exact mul_le_mul (hf e) hp (abs_nonneg _) hH).trans_eq (by simp; ring)
  have hc : (f.support.card : ℝ) ≤ ((f.totalDegree : ℝ) + 1) ^ Fintype.card σ := by exact_mod_cast hcard
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hH) (pow_nonneg (by linarith) _))

end
end CCDN
