module

public import ThreeSumApsp.Sec4.Corollary31
public import ImprovedExponents.ExactCount.Tail
public import ImprovedExponents.Cost8X.Defs
import all ThreeSumApsp.Sec4.Corollary31

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Real Finset

open private levelsOf_le from ThreeSumApsp.Sec4.Corollary31

theorem first_termX {c θ γ : ℝ} (hc : 10 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hγ : γ < gammaX c θ) :
    Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => (levelsOf c m : ℝ) * m * tailX (levelsOf c m) m (switchOf θ m))
      fun m => (D m : ℝ) ^ (-γ) * Real.log (D m) ^ 2 := by
  have hδ : 0 < gammaX c θ - γ := sub_pos.2 hγ
  have hlog4 := log_four_pos
  refine .of_le_const_mul (C := 2 * (c + 1) * (c + 2) * (2 / ((gammaX c θ - γ) * log 4) ^ 2))
    (by positivity) fun m hm => ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmL : m ≤ levelsOf c m := by have := ten_mul_le_levelsOf hc m; omega
  have hL : (levelsOf c m : ℝ) ≤ (c + 1) * m := levelsOf_le hc hm
  have htail : tailX (levelsOf c m) m (switchOf θ m)
      ≤ ((m : ℝ) + 1) * (((levelsOf c m : ℝ) + 1) * (D m : ℝ) ^ (-gammaX c θ)) := by
    have hM : (0 : ℝ) < M (levelsOf c m) m :=
      sqrtKN0_sq (levelsOf c m) m ▸ pow_pos (sqrtKN0_pos hmL) 2
    rw [tailX, div_le_iff₀ hM]
    exact (sum_beta_le_rpow hc hθ0 hθ1 hm).trans_eq (by ring)
  have hsplit : (D m : ℝ) ^ (-gammaX c θ) =
      (D m : ℝ) ^ (-(gammaX c θ - γ)) * (D m : ℝ) ^ (-γ) := by
    rw [← rpow_add (cast_D_pos m)]; congr 1; ring
  have hsq : (m : ℝ) ^ 2 * (D m : ℝ) ^ (-(gammaX c θ - γ)) ≤ 2 / ((gammaX c θ - γ) * log 4) ^ 2 := by
    have hexp := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (gammaX c θ - γ) * ((m : ℝ) * log 4))
    rw [cast_D_rpow, show -(gammaX c θ - γ) * ((m : ℝ) * log 4) =
      -((gammaX c θ - γ) * ((m : ℝ) * log 4)) by ring, exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (exp_pos _) (by positivity)]
    rw [show (m : ℝ) ^ 2 * ((gammaX c θ - γ) * log 4) ^ 2 =
      ((gammaX c θ - γ) * ((m : ℝ) * log 4)) ^ 2 by ring]
    linarith [mul_nonneg hδ.le (mul_nonneg (Nat.cast_nonneg m) hlog4.le)]
  have hmlog : (m : ℝ) ≤ Real.log (D m) := cast_le_log_cast_D m
  have hpow : (0 : ℝ) ≤ (D m : ℝ) ^ (-gammaX c θ) := rpow_nonneg (Nat.cast_nonneg _) _
  have hpow' : (0 : ℝ) ≤ (D m : ℝ) ^ (-γ) := rpow_nonneg (Nat.cast_nonneg _) _
  calc (levelsOf c m : ℝ) * m * tailX (levelsOf c m) m (switchOf θ m)
      ≤ (c + 1) * m * m * (((m : ℝ) + 1) * (((levelsOf c m : ℝ) + 1) * (D m : ℝ) ^ (-gammaX c θ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg m)) htail
          (tailX_nonneg _ _ _) (by positivity)
    _ ≤ (c + 1) * m * m * ((2 * (m : ℝ)) * (((c + 2) * m) * (D m : ℝ) ^ (-gammaX c θ))) := by
        gcongr <;> linarith
    _ = 2 * (c + 1) * (c + 2) * ((m : ℝ) ^ 2 * (D m : ℝ) ^ (-(gammaX c θ - γ)))
          * ((D m : ℝ) ^ (-γ) * (m : ℝ) ^ 2) := by rw [hsplit]; ring
    _ ≤ 2 * (c + 1) * (c + 2) * (2 / ((gammaX c θ - γ) * log 4) ^ 2)
          * ((D m : ℝ) ^ (-γ) * Real.log (D m) ^ 2) := by gcongr

end ImprovedExponents
