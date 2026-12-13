module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace ImprovedExponents

open Real Set

noncomputable def g2 (c δ : ℝ) : ℝ :=
  negMulLog (c - 1 + δ) - negMulLog (c - 1) + negMulLog (1 - δ) + δ * log 9

theorem g2_antitoneOn_right {c : ℝ} (hc : 10 ≤ c) : AntitoneOn (g2 c) (Icc 0 1) := by
  have hd (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
      HasDerivAt (g2 c) (log (9 * (1 - δ) / (c - 1 + δ))) δ := by
    have hpos : 0 < c - 1 + δ := by linarith
    refine ((((hasDerivAt_negMulLog hpos.ne').comp δ ((hasDerivAt_id δ).const_add (c - 1))).sub_const
      (negMulLog (c - 1))).add ((hasDerivAt_negMulLog (sub_pos.2 h1).ne').comp δ
        ((hasDerivAt_id δ).const_sub 1))).add ((hasDerivAt_id δ).mul_const (log 9)) |>.congr_deriv ?_
    rw [log_div (by nlinarith) hpos.ne', log_mul (by norm_num) (sub_pos.2 h1).ne']; ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by unfold g2; fun_prop)
    (fun δ hδ => by rw [interior_Icc] at hδ; exact (hd δ hδ.1 hδ.2).differentiableAt.differentiableWithinAt)
    fun δ hδ => by
      rw [interior_Icc] at hδ; obtain ⟨h0, h1⟩ := hδ; rw [(hd δ h0 h1).deriv]
      exact log_nonpos (div_nonneg (by nlinarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))

theorem g2_antitoneOn_left {δ : ℝ} (hδ : 0 ≤ δ) : AntitoneOn (fun c => g2 c δ) (Ici 1) := by
  have hd (c : ℝ) (hc : 1 < c) : HasDerivAt (fun c => g2 c δ) (log ((c - 1) / (c - 1 + δ))) c := by
    have hpos : 0 < c - 1 + δ := by linarith
    refine (((((hasDerivAt_negMulLog hpos.ne').comp c (((hasDerivAt_id c).sub_const 1).add_const δ)).sub
      ((hasDerivAt_negMulLog (sub_pos.2 hc).ne').comp c ((hasDerivAt_id c).sub_const 1))).add_const
      (negMulLog (1 - δ))).add_const (δ * log 9)).congr_deriv ?_
    rw [log_div (sub_pos.2 hc).ne' hpos.ne']; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (by unfold g2; fun_prop)
    (fun c hc => by rw [interior_Ici] at hc; exact (hd c hc).differentiableAt.differentiableWithinAt)
    fun c hc => by
      rw [interior_Ici] at hc; have hc' : 1 < c := hc; rw [(hd c hc').deriv]
      exact log_nonpos (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))

theorem exp_neg_negMulLog_natCast (n : ℕ) : exp (-negMulLog (n : ℝ)) = (n : ℝ) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [negMulLog, neg_mul, neg_neg, exp_nat_mul, exp_log (by exact_mod_cast hn)]

theorem mul_negMulLog_div {m : ℝ} (hm : 0 < m) (x : ℝ) :
    m * negMulLog (x / m) = negMulLog x + x * log m := by
  rw [div_eq_mul_inv, negMulLog_mul]; simp only [negMulLog, log_inv]; field_simp

theorem exp_mul_g2_div {L m t : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) (ht : t ≤ m) :
    exp ((m : ℝ) * g2 (L / m) (t / m))
      = (9 : ℝ) ^ t * ((m : ℝ) ^ m * ((L - m : ℕ) : ℝ) ^ (L - m))
        / (((m - t : ℕ) : ℝ) ^ (m - t) * ((L - m + t : ℕ) : ℝ) ^ (L - m + t)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : (L : ℝ) / m - 1 + t / m = ((L - m + t : ℕ) : ℝ) / m := by
    push_cast [Nat.cast_sub hmL]; field_simp
  have e2 : (L : ℝ) / m - 1 = ((L - m : ℕ) : ℝ) / m := by push_cast [Nat.cast_sub hmL]; field_simp
  have e3 : 1 - (t : ℝ) / m = ((m - t : ℕ) : ℝ) / m := by push_cast [Nat.cast_sub ht]; field_simp
  have hmg : (m : ℝ) * g2 (L / m) (t / m) = negMulLog ((L - m + t : ℕ) : ℝ) -
      negMulLog ((L - m : ℕ) : ℝ) + negMulLog ((m - t : ℕ) : ℝ) - negMulLog (m : ℝ) + t * log 9 := by
    rw [g2, e1, e2, e3, mul_add, mul_add, mul_sub, mul_negMulLog_div hm0, mul_negMulLog_div hm0,
      mul_negMulLog_div hm0, show (m : ℝ) * ((t : ℝ) / m * log 9) = t * log 9 by field_simp,
      show negMulLog (m : ℝ) = -((m : ℝ) * log m) by rw [negMulLog]; ring]
    push_cast [Nat.cast_sub hmL, Nat.cast_sub ht]; ring
  rw [hmg, ← exp_neg_negMulLog_natCast (L - m + t), ← exp_neg_negMulLog_natCast (L - m),
    ← exp_neg_negMulLog_natCast (m - t), ← exp_neg_negMulLog_natCast m,
    ← show exp ((t : ℝ) * log 9) = (9 : ℝ) ^ t by rw [exp_nat_mul, exp_log (by norm_num)],
    ← exp_add, ← exp_add, ← exp_add, ← exp_sub]
  congr 1; ring

end ImprovedExponents
