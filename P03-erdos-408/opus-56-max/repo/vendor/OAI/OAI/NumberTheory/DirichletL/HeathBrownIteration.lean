module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeathBrownIteration

section
variable (x : ℝ)

def step  := (6 * x - 4) / (3 * x - 1)

theorem step_sub (hx : 4 / 3 ≤ x) :
    step x - 4 / 3 = 2 * (x - 4 / 3) / (3 * x - 1) := by
  apply (eq_div_iff (by linarith)).mpr
  unfold step
  grind

end

theorem step_error_le {x } (hx : 4 / 3 ≤ x) :
    step x - 4 / 3 ≤ 2 / 3 * (x - 4 / 3) := by
  rw [step_sub x hx]
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith

def exponent : ℕ → ℝ
  | 0 => 2
  | n + 1 => step (exponent n)

section
variable (n : ℕ)

theorem exponent_bounds :
    4 / 3 < exponent n ∧ exponent n ≤ 2 := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih =>
    exact ⟨show (4 / 3 : ℝ) < step (OAI.SevenEighths.HeathBrownIteration.exponent n) by
        have hx := ih.1
        have h := step_sub (OAI.SevenEighths.HeathBrownIteration.exponent n) hx.le
        have hp : 0 < 2 * (OAI.SevenEighths.HeathBrownIteration.exponent n - 4 / 3) / (3 * OAI.SevenEighths.HeathBrownIteration.exponent n - 1) :=
          div_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (by linarith)
        linarith, (show step (OAI.SevenEighths.HeathBrownIteration.exponent n) < OAI.SevenEighths.HeathBrownIteration.exponent n by linarith [step_error_le ih.1.le]).le.trans ih.2⟩

theorem exponent_error_le :
    exponent n - 4 / 3 ≤ (2 / 3) ^ (n + 1) := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih =>
    calc
      _ ≤ _ :=
        step_error_le (exponent_bounds n).1.le
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

end

theorem exists_exponent_lt {ε } (hε : 0 < ε) :
    ∃ n, exponent n < 4 / 3 + ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨n, ?_⟩
  have hp : (2 / 3) ^ (n + 1) ≤ (2 / 3 : ℝ) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
  have he := exponent_error_le n
  linarith

theorem finite_improvement {P : ℝ → Prop} (hstart : P 2)
    (himprove : ∀ x, (4 / 3 : ℝ) < x → x ≤ 2 → P x → P (step x))
    {ε } (hε : 0 < ε) :
    ∃ x, (4 / 3 : ℝ) < x ∧ x ≤ 2 ∧ x < 4 / 3 + ε ∧ P x := by
  have hp (n : ℕ) : P (exponent n) := by
    induction n with
    | zero => exact hstart
    | succ n ih => exact himprove _ (exponent_bounds n).1 (exponent_bounds n).2 ih
  grind [exists_exponent_lt, exponent_bounds]
