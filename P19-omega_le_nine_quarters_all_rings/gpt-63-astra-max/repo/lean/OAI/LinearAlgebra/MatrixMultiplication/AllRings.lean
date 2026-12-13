module

/-
Copyright (c) 2026. Released under Apache-2.0.
Integral extension of OpenAI's matrix-multiplication proof and its all-fields
extension, adapted from Sela Navot's all-rings formalization.
-/

public import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.Programs
public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Integral.Convolution

/-! # Division-free multiplication over every ring

With positive slack the per-level growth factor `u` strictly exceeds both
the number of recursive calls and the quadratic growth factor. Absorb all
linear work in one constant and round sizes up to powers of the block size.
-/

public section

namespace OAI.MatrixMultiplication
open Arithmetic AuxiliarySeparation

universe u
variable (R : Type u) [Ring R]

theorem matrix_multiplication_cost_le_nine_quarters_all_rings (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ P : MatrixAlgorithm R n n n,
        P.Correct ∧ (P.cost : ℝ) ≤
          C * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) := by
  obtain ⟨n, r, hn, hr, sch⟩ := block (Integral.exactRankExponent_int_le_nine_quarters.trans_lt
    (lt_add_of_pos_right _ hε))
  let u := (n : ℝ)^(9 / 4 + ε)
  -- The gap u - r pays for the six scalar operations per summand and
  -- matrix entry at each level of the recursion.
  obtain ⟨C, hc, hC⟩ := exists_ge_ge 1 (6 * r * (n : ℝ)^2 / (u - r))
  rw [div_le_iff₀ (sub_pos.mpr hr)] at hC
  have sq : (n : ℝ)^2 ≤ u := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
  have aux (k : ℕ) : ∃ d : ℕ, Mult R (n^k) d ∧ (d : ℝ) ≤ C * u^k := by
    induction k with
    | zero => exact ⟨1, by rw [pow_zero]; exact scalar, by simpa⟩
    | succ k ih =>
      obtain ⟨d, h, hd⟩ := ih
      rw [pow_succ' n]
      refine ⟨_, h.block_step sch, ?_⟩
      push_cast
      rw [pow_right_comm (n : ℝ), pow_succ' u]
      linear_combination (r : ℝ) * hd + u^k * hC +
        (6 * r * (n : ℝ)^2) * pow_le_pow_left₀ (by positivity) sq k
  refine ⟨C * u, by positivity, fun m hm => ?_⟩
  obtain ⟨k, hk, hm'⟩ := exists_nat_pow_near hm hn
  obtain ⟨d, h, hd⟩ := aux (k + 1)
  obtain ⟨P, hp, rfl⟩ := h.algorithm hm'.le
  refine ⟨P, hp, ?_⟩
  rw [pow_succ' u, ← mul_assoc] at hd
  apply hd.trans
  gcongr
  unfold u
  rw [Real.rpow_pow_comm (by positivity), ← Nat.cast_pow]
  gcongr

theorem admissibleExponent_nine_quarters_all_rings : AdmissibleExponent R (9 / 4) :=
  matrix_multiplication_cost_le_nine_quarters_all_rings R

theorem omega_le_nine_quarters_all_rings : Arithmetic.omega R ≤ 9 / 4 :=
  infimum_le (admissibleExponent_nine_quarters_all_rings R) (by norm_num)

end OAI.MatrixMultiplication
