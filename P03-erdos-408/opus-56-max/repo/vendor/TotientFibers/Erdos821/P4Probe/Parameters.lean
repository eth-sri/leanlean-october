module

public import Erdos821.P4Probe.Blocks
public import Erdos821.P4Probe.Costs
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

open Filter

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

def probeBeta (ell m : ℕ)  := 2 * ell ^ ell / (m : ℝ) ^ ell

lemma sqrt_beta_power_le (beta c₀ E L) (b : ℕ)
    (hb : 0 < beta) (hb1 : beta < 1) (hL : 1 ≤ L)
    (hlog : c₀ / 6 * Real.log beta ≤ -(E + 2))
    (hsize : c₀ * Real.log L / 3 ≤ (b : ℝ)) :
    Real.sqrt (beta ^ b) ≤ L ^ (-(E + 2)) := by
  rw [show Real.sqrt (beta ^ b) = Real.exp (Real.log beta * b / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
        Real.rpow_def_of_pos hb]
      congr 1
      ring, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hL)]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.log_neg hb hb1, Real.log_nonneg hL]

lemma probe_power_le (a C) (m n : ℕ) (L)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (hn : (n : ℝ) ≤ C * Real.log L) :
    a ^ (m * n) ≤ L ^ ((m : ℝ) * C * Real.log a) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one ha), Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hL)]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hn
    (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ha))
  grind
