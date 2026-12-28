module

public import Erdos821.S2.TailAbsorptionTask
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

open Filter

namespace Erdos821.S2Tail

open Erdos821.Blueprint.Graph

/-- The graph scales satisfy the crude polynomial bounds needed for the tail. -/
theorem tail_scale_bounds : ∀ᶠ x : ℝ in atTop,
    1 ≤ L x ∧ 0 ≤ T x ∧ T x ≤ L x ^ ((1 : ℝ) / 10) ∧
      N x * T x ≤ 4 * L x ∧
      (N x + 1 : ℕ) * T x ≤ 5 * L x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hsmall : (fun x => Real.log (L x)) =o[atTop]
      fun x => L x ^ ((1 : ℝ) / 10) :=
    (isLittleO_log_rpow_atTop (by norm_num)).comp_tendsto hL
  filter_upwards [hL.eventually_ge_atTop 1, hsmall.bound (by norm_num : (0 : ℝ) < 1)] with x hx hsmallx
  have hLpos : 0 < L x := by linarith
  have hLnonneg := hLpos.le
  have hTnonneg : 0 ≤ T x := Real.log_nonneg hx
  have hTle : T x ≤ L x ^ ((1 : ℝ) / 10) := by
    have habs : |Real.log (L x)| ≤ 1 * |(L x) ^ ((1 : ℝ) / 10)| := by
      omega
    rw [abs_of_nonneg (Real.log_nonneg hx), abs_of_nonneg (Real.rpow_nonneg hLnonneg _)] at habs
    simpa [T] using habs
  let w : ℝ := L x ^ ((52 : ℝ) / 100)
  have hwge : 1 ≤ w := by
    exact Real.one_le_rpow hx (by norm_num)
  have hceil : (R x : ℝ) < w + 1 := by
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hLnonneg _)
  have hN : N x ≤ 4 * w := by
    calc
      _ = 2 * (R x : ℝ) := by simp [N]
      _ ≤ 2 * (w + 1) := by nlinarith
      _ ≤ 4 * w := by nlinarith
  have hwpow : w * L x ^ ((1 : ℝ) / 10) ≤ L x := by
    calc
      _ = L x ^ ((52 : ℝ) / 100 + (1 : ℝ) / 10) := by
        rw [← Real.rpow_add hLpos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := Real.rpow_one _
  have hwt : w * T x ≤ L x := by
    nlinarith
  have hNT : N x * T x ≤ 4 * L x := by
    nlinarith
  have hNplusT : (N x + 1 : ℕ) * T x ≤ 5 * L x := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (show (N x + 1 : ℕ) ≤ 5 * w by grind) hTnonneg
      _ = 5 * (w * T x) := by ring
      _ ≤ 5 * L x := mul_le_mul_of_nonneg_left hwt (by norm_num)
  grind
