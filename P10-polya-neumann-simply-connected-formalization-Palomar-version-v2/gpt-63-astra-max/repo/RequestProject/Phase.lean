module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

open Set Real

noncomputable section

namespace PolyaNeumann

/-- The negative argument `Arg₋ z`: for `|z| = 1`, `z ≠ 1`, the unique `t ∈ (-2π, 0)` with
`e^{it} = z`. -/
def argNeg (z : ℂ) : ℝ := if Complex.arg z ≤ 0 then Complex.arg z else Complex.arg z - 2 * π

theorem argNeg_mem (z : ℂ) : argNeg z ∈ Ioc (-2 * π) 0 := by
  unfold argNeg
  split_ifs <;> constructor <;> linarith [Complex.neg_pi_lt_arg z,Complex.arg_le_pi z,Real.pi_pos]

@[simp] theorem argNeg_one : argNeg 1 = 0 := by simp [argNeg]

/-- `e^{i Arg₋ z} = z` on the unit circle. -/
theorem exp_argNeg {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (argNeg z * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  unfold argNeg
  split_ifs
  · exact h
  · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h]
    push_cast
    rw [Complex.exp_two_pi_mul_I, div_one]

end PolyaNeumann

end
