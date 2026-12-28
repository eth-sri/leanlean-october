module

public import Erdos408.OneSided.Bands
public import Erdos408.OneSided.Lift

/-!
# Growth facts for the decomposition

With `L = log x`, eventually in `x`:

* `x^γ ≥ 2` for `γ ≥ L^{-1/100}`;
* `5 e^{2K L^{1/5}} ≤ W = exp(L^{0.24})`, so `5Y < W` whenever a label product exceeds `Y`;
* `(17X)^{3/4} e^{2K L^{1/5}} ≤ X` for `X ≥ x/C_X`, so `Y ≤ X^{1/4}` in PD (3.9);
* `e^{2KJ L^{1/5}} < 2^{⌊L⌋ + 1}`, so every pad product lies in a dyad `k ≤ ⌊L⌋`;
* `c L^E e^{-L^{a₋}} ≤ L^{-D'}`.
-/

public section

namespace Erdos408.OneSided

open Filter

/-- Eventually `L^c ≥ M`, for `c > 0`. -/
theorem eventually_le_rpow_log {c : ℝ} (hc : 0 < c) (M) :
    ∀ᶠ x : ℝ in atTop, M ≤ Real.log x ^ c :=
  ((tendsto_rpow_atTop hc).comp Real.tendsto_log_atTop).eventually_ge_atTop M

/-- Eventually `x^γ ≥ 2` for every `γ ≥ L^{-1/100}`. -/
theorem eventually_two_le_rpow :
    ∀ᶠ x : ℝ in atTop, ∀ γ, Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → 2 ≤ x ^ γ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hL hx γ hγ
  -- `L · L^{-1/100} ≥ L · L⁻¹ = 1`
  have h₁ : (Real.log x)⁻¹ ≤ Real.log x ^ (-(1 / 100 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : 1 ≤ Real.log x * Real.log x ^ (-(1 / 100 : ℝ)) := by
    calc 1 = Real.log x * (Real.log x)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
      _ ≤ _ := by gcongr
  calc 2 ≤ _ := by linarith
    _ ≤ _ := Real.add_one_le_exp _
    _ = _ := (Real.rpow_def_of_pos (by linarith) _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hγ

/-- Eventually `c L^E e^{-L^{a}} ≤ L^{-D'}`, for `a > 0`. -/
theorem eventually_mul_rpow_mul_exp_le {a : ℝ} (ha : 0 < a) (c E D' : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      c * Real.log x ^ E * Real.exp (-Real.log x ^ a) ≤ Real.log x ^ (-D') := by
  set s := (E + D' + 1) / a
  filter_upwards [((tendsto_exp_div_rpow_atTop s).comp
        ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop)).eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop c] with x hx hL hLc
  set L := Real.log x
  have hx' : 1 < Real.exp (L ^ a) / (L ^ a) ^ s := hx
  -- `e^{L^a} > (L^a)^s = L^{E + D' + 1}`
  rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ ha.ne', one_lt_div (by positivity)] at hx'
  have hL0 : 0 < L := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hLc (by positivity)
    _ = L ^ (-D') * L ^ (E + D' + 1) := by
        rw [← Real.rpow_add hL0, show -D' + (E + D' + 1) = E + 1 by ring,
          Real.rpow_add hL0, Real.rpow_one]
        ring
    _ ≤ _ := by
        gcongr
