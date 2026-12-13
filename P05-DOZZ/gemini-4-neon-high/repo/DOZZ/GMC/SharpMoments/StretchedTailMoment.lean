/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Negative moments from stretched-exponential small-ball tails -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- A stretched-exponential bound on small-ball probabilities gives every negative moment, with a
bound depending only on the tail constants and the order. -/
theorem lintegral_rpow_neg_le_of_stretched_tail
    (C d β q : ℝ) (hd : 0 < d) (hβ : 1 < β) (hq : 0 < q) :
    ∃ K : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (m : Ω → ℝ≥0∞), AEMeasurable m P →
      (∀ x : ℝ, 0 ≤ x → P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-x))} ≤
        ENNReal.ofReal (C * Real.exp (-d * x ^ β))) →
      ∫⁻ ω, m ω ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  let term (n : ℕ) : ℝ := Real.exp (q * ((n : ℝ) + 1)) * (max C 0 * Real.exp (-d * (n : ℝ) ^ β))
  have htnn (n : ℕ) : 0 ≤ term n := mul_nonneg (Real.exp_pos _).le (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
  have hsum : Summable term := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => max C 0 * Real.exp (-(n : ℝ)))
      (Real.summable_exp_neg_nat.mul_left _) ?_
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.2 hβ)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hpow.eventually_ge_atTop ((2 * q + 1) / d), eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1'
    have hsplit : (n : ℝ) ^ β = (n : ℝ) ^ (β - 1) * n := by
      simpa [sub_add_cancel] using Real.rpow_add_one hn0.ne' (β - 1)
    have h1 : 2 * q + 1 ≤ d * (n : ℝ) ^ (β - 1) := by rw [div_le_iff₀ hd] at hn; linarith
    have h2 : (2 * q + 1) * n ≤ d * (n : ℝ) ^ β := by rw [hsplit, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hn0.le
    have h3 : q ≤ q * n := le_mul_of_one_le_right hq.le hn1'
    rw [Real.norm_of_nonneg (htnn n), show term n = max C 0 * Real.exp (q * ((n : ℝ) + 1) + -d * (n : ℝ) ^ β) by
      dsimp [term]; rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (le_max_right _ _)
  refine ⟨1 + ∑' n : ℕ, term n, fun P _ m hm htail => ?_⟩
  let layer (n : ℕ) (v : ℝ≥0∞) : ℝ≥0∞ :=
    {w : ℝ≥0∞ | w ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))}.indicator
      (fun _ => ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1)))) v
  have hpt (v : ℝ≥0∞) : v ^ (-q) ≤ 1 + ∑' n : ℕ, layer n v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · have htop : ∑' n : ℕ, layer n 0 = ⊤ := top_le_iff.1 <| by
        rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
        refine ENNReal.tsum_le_tsum fun n => ?_
        dsimp only [layer]
        rw [Set.indicator_of_mem (by simp : (0 : ℝ≥0∞) ∈ {w : ℝ≥0∞ | w ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))}), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
      rw [htop, ENNReal.zero_rpow_of_neg (neg_lt_zero.2 hq)]; simp
    rcases eq_or_ne v ⊤ with rfl | hvt
    · rw [ENNReal.top_rpow_of_neg (neg_lt_zero.2 hq)]; exact zero_le
    by_cases hv1 : 1 ≤ v
    · exact (ENNReal.rpow_le_one_of_one_le_of_neg hv1 (neg_lt_zero.2 hq)).trans le_self_add
    · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r = v := ⟨v.toReal, ENNReal.toReal_pos hv0 hvt, ENNReal.ofReal_toReal hvt⟩
      have hr1 := (ENNReal.ofReal_lt_one.1 (not_le.1 hv1)).le
      set n := ⌊-Real.log r⌋₊
      have hn1 : r ≤ Real.exp (-(n : ℝ)) := by
        calc r = Real.exp (-(-Real.log r)) := by rw [neg_neg, Real.exp_log hr]
          _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (neg_le_neg (Nat.floor_le (by linarith [Real.log_nonpos hr.le hr1])))
      have hn2 : r ^ (-q) ≤ Real.exp (q * ((n : ℝ) + 1)) := by
        rw [Real.rpow_def_of_pos hr]; exact Real.exp_le_exp.2 (by nlinarith [Nat.lt_floor_add_one (-Real.log r)])
      calc ENNReal.ofReal r ^ (-q) = ENNReal.ofReal (r ^ (-q)) := ENNReal.ofReal_rpow_of_pos hr
        _ ≤ ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1))) := ENNReal.ofReal_le_ofReal hn2
        _ = layer n (ENNReal.ofReal r) := by
              dsimp only [layer]; rw [Set.indicator_of_mem (show ENNReal.ofReal r ∈ {w : ℝ≥0∞ | w ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))} from ENNReal.ofReal_le_ofReal hn1)]
        _ ≤ ∑' k : ℕ, layer k (ENNReal.ofReal r) := ENNReal.le_tsum (f := fun k => layer k (ENNReal.ofReal r)) n
        _ ≤ _ := le_add_self
  calc ∫⁻ ω, m ω ^ (-q) ∂P
      ≤ ∫⁻ ω, (1 + ∑' n : ℕ, layer n (m ω)) ∂P := lintegral_mono fun ω => hpt (m ω)
    _ = 1 + ∑' n : ℕ, ∫⁻ ω, layer n (m ω) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => show AEMeasurable (fun ω => layer n (m ω)) P from
            (measurable_const.indicator measurableSet_Iic).comp_aemeasurable hm]
    _ = 1 + ∑' n : ℕ, ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1))) * P {ω | m ω ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)))} := by
        congr 1; exact tsum_congr fun n => lintegral_indicator_const₀ (hm.nullMeasurable measurableSet_Iic) _
    _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (term n) := add_le_add_right (ENNReal.tsum_le_tsum fun n => by
        calc _ ≤ ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1))) * ENNReal.ofReal (C * Real.exp (-d * (n : ℝ) ^ β)) :=
                mul_le_mul_right (htail n (Nat.cast_nonneg n)) _
          _ = ENNReal.ofReal (Real.exp (q * ((n : ℝ) + 1)) * (C * Real.exp (-d * (n : ℝ) ^ β))) :=
                (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
          _ ≤ ENNReal.ofReal (term n) := ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (Real.exp_pos _).le)) _
    _ = ENNReal.ofReal (1 + ∑' n : ℕ, term n) := by
        rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg htnn), ENNReal.ofReal_tsum_of_nonneg htnn hsum, ENNReal.ofReal_one]

end DOZZ.Proofs
