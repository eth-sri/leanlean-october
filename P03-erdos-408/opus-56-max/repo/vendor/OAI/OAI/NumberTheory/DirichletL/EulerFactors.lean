module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace OAI.SevenEighths.EulerFactors

def factor (N : ℝ) (a s : ℂ)  := 1 - a * N ^ (-s)

theorem factor_ne_zero {N } (hN : 1 < N) {a s }
    (ha : ‖a‖ ≤ 1) (hs : 0 < s.re) : factor N a s ≠ 0 := by
  intro h
  have hlt := show ‖a * (N : ℂ) ^ (-s)‖ < 1 by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.neg_re]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by linarith) _)
        _ < 1 := by simpa using Real.rpow_lt_one_of_one_lt_of_neg hN (neg_neg_of_pos hs)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  grind

theorem differentiable_factor {N } (hN : 0 < N) (a) :
    Differentiable ℂ (factor N a) := (differentiable_const 1).sub ((differentiable_const a).mul
    (differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hN.ne'))))

section
variable {ι : Type*} (S : Finset ι) (N : ι → ℝ) (a : ι → ℂ)

def deletedProduct
    (s)  := ∏ p ∈ S, factor (N p) (a p) s

theorem deletedProduct_ne_zero (hN : ∀ p ∈ S, 1 < N p) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    {s } (hs : 0 < s.re) : deletedProduct S N a s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  grind [factor_ne_zero]

end

theorem differentiable_deletedProduct {ι : Type*} (S : Finset ι) (N)
    (a) (hN : ∀ p ∈ S, 0 < N p) :
    Differentiable ℂ (deletedProduct S N a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact differentiable_const _
  | @insert p S hp ih =>
    rw [show deletedProduct (insert p S) N a = fun s => factor (N p) (a p) s * deletedProduct S N a s by
        funext s
        simp only [deletedProduct, Finset.prod_insert hp]]
    exact (differentiable_factor (hN p (Finset.mem_insert_self p S)) _).mul (ih (by grind))
