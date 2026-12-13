/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Statements
import CCDN.ForMathlib.Log

@[expose] public section
namespace CCDN
noncomputable section

theorem sum_curveBound_le_surface_degree_budget {ι : Type*}
    (s : Finset ι) (δ : ι → ℕ) {d : ℕ} (hd : 16 ≤ d)
    {B C : ℝ} (hC : 0 ≤ C) (hB : 1 ≤ B) (hδ : ∀ i ∈ s, 2 ≤ δ i)
    (hD : (∑ i ∈ s, (δ i : ℝ)) ≤
      C * (d : ℝ) ^ (9 / 2 : ℝ) * B ^ (1 / Real.sqrt d)) :
    ∑ i ∈ s, curveBound (δ i) B ≤
      Real.exp 1 * (480 * C + 2 * C ^ 4) * (d : ℝ) ^ 18 * B := by
  have hB0 : 0 < B := by linarith
  have hlog := Real.log_nonneg hB
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hinv : 1 / Real.sqrt (d : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by exact_mod_cast hd))
  set S := ∑ i ∈ s, (δ i : ℝ)
  set U := 96 * Real.exp 1 * B ^ (1 / 2 : ℝ) * (Real.log B + 1)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hU0 : 0 ≤ U := by positivity
  have hpt : ∀ i ∈ s, curveBound (δ i) B ≤ (δ i : ℝ) * U + 2 * Real.exp 1 * (δ i : ℝ) ^ 4 := by
    intro i hi
    have hδ2 : (2 : ℝ) ≤ δ i := by exact_mod_cast hδ i hi
    unfold curveBound
    by_cases h : (δ i : ℝ) ≤ Real.log B
    · have hpoly : (δ i : ℝ) ^ 3 ≤ 48 * Real.exp ((δ i : ℝ) / 2) := by
        have := Real.pow_div_factorial_le_exp ((δ i : ℝ) / 2) (by positivity) 3
        norm_num at this; nlinarith
      have hexp : (δ i : ℝ) / 2 + Real.log B / δ i ≤ 1 + Real.log B / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hδ2),
          div_mul_cancel₀ (Real.log B) (by linarith : (δ i : ℝ) ≠ 0)]
      have hwt : (δ i : ℝ) ^ 3 * B ^ (1 / (δ i : ℝ)) ≤ 48 * Real.exp 1 * B ^ (1 / 2 : ℝ) := by
        calc _ ≤ 48 * Real.exp ((δ i : ℝ) / 2) * B ^ (1 / (δ i : ℝ)) := by gcongr
          _ = 48 * Real.exp ((δ i : ℝ) / 2 + Real.log B / δ i) := by
              rw [Real.rpow_def_of_pos hB0, Real.exp_add, mul_assoc]; congr 3; ring
          _ ≤ 48 * Real.exp (1 + Real.log B / 2) := by gcongr
          _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos hB0, mul_assoc]; congr 3; ring
      have hc : (δ i : ℝ) ^ 3 * B ^ (1 / (δ i : ℝ)) * (Real.log B + δ i) ≤ U := by
        have : (δ i : ℝ) ^ 3 * B ^ (1 / (δ i : ℝ)) * (Real.log B + δ i) ≤
            (48 * Real.exp 1 * B ^ (1 / 2 : ℝ)) * (2 * (Real.log B + 1)) := by gcongr; linarith
        linarith
      nlinarith [show 0 ≤ 2 * Real.exp 1 * (δ i : ℝ) ^ 4 by positivity]
    · have hpow : B ^ (1 / (δ i : ℝ)) ≤ Real.exp 1 := by
        rw [Real.rpow_def_of_pos hB0]
        exact Real.exp_le_exp.mpr (by simpa only [mul_one_div] using (div_le_one (by linarith)).mpr (le_of_not_ge h))
      have : (δ i : ℝ) ^ 3 * B ^ (1 / (δ i : ℝ)) * (Real.log B + δ i) ≤
          (δ i : ℝ) ^ 3 * Real.exp 1 * (2 * δ i) := by gcongr; linarith
      nlinarith [show 0 ≤ (δ i : ℝ) * U by positivity]
  have h4 : ∑ i ∈ s, (δ i : ℝ) ^ 4 ≤ S ^ 4 := calc
    _ = ∑ i ∈ s, (δ i : ℝ) * (δ i : ℝ) ^ 3 := Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ s, (δ i : ℝ) * S ^ 3 := Finset.sum_le_sum fun i hi => by
        gcongr; exact Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hi
    _ = S ^ 4 := by rw [← Finset.sum_mul]; ring
  have hsum : ∑ i ∈ s, curveBound (δ i) B ≤ S * U + 2 * Real.exp 1 * S ^ 4 := by
    calc _ ≤ ∑ i ∈ s, ((δ i : ℝ) * U + 2 * Real.exp 1 * (δ i : ℝ) ^ 4) := Finset.sum_le_sum hpt
      _ = S * U + 2 * Real.exp 1 * ∑ i ∈ s, (δ i : ℝ) ^ 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hsmall : S * U ≤ 480 * Real.exp 1 * C * (d : ℝ) ^ 18 * B := by
    have hlogB : B ^ (1 / 2 : ℝ) * (Real.log B + 1) ≤ 5 * B ^ (3 / 4 : ℝ) := by
      have := Real.rpow_half_mul_log_add_le (ε := 1 / 4) (D := 1) hB (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    have hbw : B ^ (1 / Real.sqrt (d : ℝ)) * (B ^ (1 / 2 : ℝ) * (Real.log B + 1)) ≤ 5 * B := calc
      _ ≤ B ^ (1 / Real.sqrt (d : ℝ)) * (5 * B ^ (3 / 4 : ℝ)) := by gcongr
      _ = 5 * B ^ (1 / Real.sqrt (d : ℝ) + 3 / 4) := by rw [Real.rpow_add hB0]; ring
      _ ≤ 5 * B ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by norm_num)
      _ = 5 * B := by rw [Real.rpow_one]
    have hdp : (d : ℝ) ^ (9 / 2 : ℝ) ≤ (d : ℝ) ^ 18 := by
      simpa [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (9 / 2 : ℝ) ≤ 18)
    calc _ ≤ C * (d : ℝ) ^ (9 / 2 : ℝ) * B ^ (1 / Real.sqrt d) * U := by gcongr
      _ = 96 * Real.exp 1 * C * (d : ℝ) ^ (9 / 2 : ℝ) *
          (B ^ (1 / Real.sqrt d) * (B ^ (1 / 2 : ℝ) * (Real.log B + 1))) := by ring
      _ ≤ 96 * Real.exp 1 * C * (d : ℝ) ^ (9 / 2 : ℝ) * (5 * B) := by gcongr
      _ = 480 * Real.exp 1 * C * (d : ℝ) ^ (9 / 2 : ℝ) * B := by ring
      _ ≤ _ := by gcongr
  have hbig : S ^ 4 ≤ C ^ 4 * (d : ℝ) ^ 18 * B := by
    have hpow := pow_le_pow_left₀ hS0 hD 4
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by linarith) (9 / 2 : ℝ) 4,
      ← Real.rpow_mul_natCast hB0.le (1 / Real.sqrt d) 4] at hpow
    norm_num only [show (9 / 2 : ℝ) * (4 : ℕ) = 18 by norm_num, Real.rpow_ofNat] at hpow
    have hbox : B ^ (1 / Real.sqrt (d : ℝ) * 4) ≤ B := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB (by linarith : 1 / Real.sqrt (d : ℝ) * 4 ≤ 1)
    exact hpow.trans (by gcongr)
  nlinarith [Real.exp_pos 1]

end
end CCDN
