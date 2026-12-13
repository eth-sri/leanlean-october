module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace OAI.SevenEighths.EulerFactors

def factor (N : ℝ) (a s : ℂ) : ℂ := 1 - a * (N : ℂ) ^ (-s)

section
variable {N : ℝ}

section
variable (hN : 1 < N) {a s : ℂ} (ha : ‖a‖ ≤ 1) (hs : 0 < s.re)
include hN ha hs

theorem norm_term_lt_one : ‖a * (N : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < N),
    Complex.neg_re]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha <| Real.rpow_nonneg (by linarith) _) <| by simpa using Real.rpow_lt_one_of_one_lt_of_neg hN <| neg_neg_of_pos hs

theorem factor_ne_zero : factor N a s ≠ 0 := by
  intro h
  have hlt := norm_term_lt_one hN ha hs
  rw [sub_eq_zero.mp h |>.symm, norm_one] at hlt
  exact (lt_irrefl _ hlt)

end

theorem differentiable_factor (hN : 0 < N) (a : ℂ) :
    Differentiable ℂ <| factor N a := differentiable_const (1 : ℂ) |>.sub <| differentiable_const a |>.mul
    <| differentiable_id.neg.const_cpow <| Or.inl <| Complex.ofReal_ne_zero.mpr hN.ne'

end

variable {ι : Type*} (S : Finset ι) (N : ι → ℝ) (a : ι → ℂ)

def deletedProduct (s : ℂ) : ℂ := ∏ p ∈ S, factor (N p) (a p) s

theorem deletedProduct_ne_zero (hN : ∀ p ∈ S, 1 < N p) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : deletedProduct S N a s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact factor_ne_zero (hN p hp) (ha p hp) hs

theorem differentiable_deletedProduct (hN : ∀ p ∈ S, 0 < N p) :
    Differentiable ℂ <| deletedProduct S N a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact differentiable_const _
  | @insert p S hp ih =>
    have hpN := hN p <| Finset.mem_insert_self p S
    rw [show deletedProduct (insert p S) N a =
        fun s => factor (N p) (a p) s * deletedProduct S N a s by
      funext s
      simp only [deletedProduct, Finset.prod_insert hp]]
    exact differentiable_factor hpN (a p) |>.mul <| ih fun q hq => hN q <| Finset.mem_insert_of_mem hq

end OAI.SevenEighths.EulerFactors
