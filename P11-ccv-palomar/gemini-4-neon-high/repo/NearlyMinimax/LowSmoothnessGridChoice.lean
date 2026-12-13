module

public import Mathlib

@[expose] public section

noncomputable section
namespace NearlyMinimax

def lowSmoothnessGrid (d : ℕ) (s x : ℝ) : ℕ := Nat.ceil (4 * x ^ (2 / ((d : ℝ) + 4 * s)))

theorem lowSmoothnessGrid_rounding {d : ℕ} {s x : ℝ} (hs : 0 < s) (hx : 1 ≤ x) :
    4 * x ^ (2 / ((d : ℝ) + 4 * s)) ≤ (lowSmoothnessGrid d s x : ℝ) ∧
      (lowSmoothnessGrid d s x : ℝ) ≤ 5 * x ^ (2 / ((d : ℝ) + 4 * s)) := by
  have hbase : 1 ≤ x ^ (2 / ((d : ℝ) + 4 * s)) := Real.one_le_rpow hx (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * x ^ (2 / ((d : ℝ) + 4 * s)) by positivity)
  exact ⟨Nat.le_ceil _, by change (lowSmoothnessGrid d s x : ℝ) < _ at hc; linarith⟩

theorem lowSmoothnessGrid_ge_four {d : ℕ} {s x : ℝ} (hs : 0 < s) (hx : 1 ≤ x) :
    4 ≤ lowSmoothnessGrid d s x := by
  have hbase : 1 ≤ x ^ (2 / ((d : ℝ) + 4 * s)) := Real.one_le_rpow hx (by positivity)
  exact_mod_cast (show (4 : ℝ) ≤ lowSmoothnessGrid d s x by linarith [(lowSmoothnessGrid_rounding (d := d) hs hx).1])

theorem lowSmoothnessGrid_pair_variance_budget {d : ℕ} {s x : ℝ} (hs : 0 < s) (hx : 1 ≤ x) :
    (lowSmoothnessGrid d s x : ℝ) ^ d / x ^ 2 ≤ (5 : ℝ) ^ d * x ^ (-8 * s / ((d : ℝ) + 4 * s)) := by
  have hx0 : 0 < x := by linarith
  have hk : 0 < (lowSmoothnessGrid d s x : ℝ) := by exact_mod_cast (by have := lowSmoothnessGrid_ge_four (d := d) hs hx; omega : 0 < lowSmoothnessGrid d s x)
  have hup := pow_le_pow_left₀ hk.le (lowSmoothnessGrid_rounding (d := d) hs hx).2 d
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le] at hup
  refine (div_le_div_of_nonneg_right hup (sq_nonneg x)).trans_eq ?_
  rw [← Real.rpow_two, mul_div_assoc, ← Real.rpow_sub hx0]; congr 2; field_simp; ring

theorem lowSmoothnessGrid_pair_bias_budget {d : ℕ} {s x : ℝ} (hs : 0 < s) (hx : 1 ≤ x) :
    (lowSmoothnessGrid d s x : ℝ) ^ (-4 * s) ≤ x ^ (-8 * s / ((d : ℝ) + 4 * s)) := by
  have hx0 : 0 < x := by linarith
  have hbase : x ^ (2 / ((d : ℝ) + 4 * s)) ≤ (lowSmoothnessGrid d s x : ℝ) := by
    linarith [(lowSmoothnessGrid_rounding (d := d) hs hx).1, Real.rpow_pos_of_pos hx0 (2 / ((d : ℝ) + 4 * s))]
  have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 _) hbase (by linarith : -4 * s ≤ 0)
  rw [← Real.rpow_mul hx0.le] at hh
  exact hh.trans_eq (by congr 1; ring)

end NearlyMinimax
