module

public import ThreeSumApsp.Sec3.Parameters

@[expose] public section

namespace ImprovedExponents

theorem prod5_le {N x₁ x₂ x₃ x₄ x₅ c₁ c₂ c₃ c₄ c₅ e₁ e₂ e₃ e₄ e₅ E : ℝ} (hN : 1 ≤ N)
    (h0₂ : 0 ≤ x₂) (h0₃ : 0 ≤ x₃) (h0₄ : 0 ≤ x₄) (h0₅ : 0 ≤ x₅)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅)
    (h₁ : x₁ ≤ c₁ * N ^ e₁) (h₂ : x₂ ≤ c₂ * N ^ e₂) (h₃ : x₃ ≤ c₃ * N ^ e₃)
    (h₄ : x₄ ≤ c₄ * N ^ e₄) (h₅ : x₅ ≤ c₅ * N ^ e₅) (hE : e₁ + e₂ + e₃ + e₄ + e₅ ≤ E) :
    x₁ * x₂ * x₃ * x₄ * x₅ ≤ c₁ * c₂ * c₃ * c₄ * c₅ * N ^ E := by
  have hN0 : 0 < N := by linarith
  calc x₁ * x₂ * x₃ * x₄ * x₅
      ≤ c₁ * N ^ e₁ * (c₂ * N ^ e₂) * (c₃ * N ^ e₃) * (c₄ * N ^ e₄) * (c₅ * N ^ e₅) := by gcongr
    _ = c₁ * c₂ * c₃ * c₄ * c₅ * N ^ (e₁ + e₂ + e₃ + e₄ + e₅) := by
        simp only [Real.rpow_add hN0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hE) (by positivity)

theorem log_add_one_pow_three_le {N τ : ℝ} (hN : 1 ≤ N) (hτ : 0 < τ) :
    (Real.log N + 1) ^ 3 ≤ (3 / τ + 1) ^ 3 * N ^ τ := by
  have hN0 : 0 < N := by linarith
  have hlog := Real.log_le_rpow_div hN0.le (by positivity : 0 < τ / 3)
  have hone : 1 ≤ N ^ (τ / 3) := Real.one_le_rpow hN (by positivity)
  have hle : Real.log N + 1 ≤ (3 / τ + 1) * N ^ (τ / 3) := by
    have : N ^ (τ / 3) / (τ / 3) = 3 / τ * N ^ (τ / 3) := by field_simp
    linarith
  calc (Real.log N + 1) ^ 3 ≤ ((3 / τ + 1) * N ^ (τ / 3)) ^ 3 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hN]) hle 3
    _ = (3 / τ + 1) ^ 3 * N ^ τ := by
        rw [mul_pow, ← Real.rpow_natCast (N ^ (τ / 3)), ← Real.rpow_mul hN0.le]
        congr 2; push_cast; ring

theorem logb_two_seven_le : Real.logb 2 7 ≤ 2.81 := by
  refine le_trans ?_ (by norm_num : (250 / 89 : ℝ) ≤ 2.81)
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  refine le_of_pow_le_pow_left₀ (n := 89) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (250 / 89 : ℝ)) 89, ← Real.rpow_mul (by norm_num),
    show (250 / 89 : ℝ) * (89 : ℕ) = (250 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

theorem total_le {Tn N G Tdv pre wq rd sc pr bd C CL S R κ k1 k2 k3 k4 : ℝ}
    (h17 : Tn ≤ 4 * N * G * (Tdv + C * rd) + C * (sc + pr + bd))
    (hL : Tdv ≤ CL * (pre + wq)) (hB : 0 ≤ pre + wq) (hNG : 0 ≤ N * G) (hC : 0 ≤ C)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4)
    (t1 : N * G * pre ≤ k1 * S) (t2 : N * G * wq ≤ k2 * S) (t3 : N * G * rd ≤ k3 * S)
    (t4 : sc ≤ κ * (k4 * S)) (t5 : pr ≤ S) (t6 : bd ≤ 2 * S) (hS : S ≤ R) (hκS : κ * S ≤ R) :
    Tn ≤ (4 * |CL| * k1 + 4 * |CL| * k2 + 4 * C * k3 + C * k4 + C + C * 2) * R := by
  have hA := abs_nonneg CL
  have hTd : Tdv ≤ |CL| * (pre + wq) := hL.trans (mul_le_mul_of_nonneg_right (le_abs_self CL) hB)
  nlinarith [mul_le_mul_of_nonneg_left (show Tdv + C * rd ≤ |CL| * (pre + wq) + C * rd by linarith)
      (by linarith : 0 ≤ 4 * N * G),
    mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 4 * |CL|),
    mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ 4 * |CL|),
    mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 4 * C),
    mul_le_mul_of_nonneg_left t4 hC,
    mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ 4 * |CL| * k1 + 4 * |CL| * k2 + 4 * C * k3 + C + C * 2),
    mul_le_mul_of_nonneg_left hκS (by positivity : 0 ≤ C * k4)]

end ImprovedExponents
