module

public import ImprovedExponents.Pipeline.HostBound

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Light Light.Sec4

theorem lopClaim_of_thinClaim (M : DetTimeModel) {ε γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hε : ε * (1 + γ) ≤ 1) (h : ThinClaim M ε γ q) (hlop : Claim.LopCountFromThinProduct M)
    (hdet : Claim.LopDetectFromCount M) : LopClaim M ε γ q := by
  obtain ⟨C, T, hT, hb⟩ := h
  obtain ⟨C₁, hlop⟩ := hlop
  obtain ⟨C₃, hdet⟩ := hdet
  refine ⟨|C| + 2 * |C₁| + |C₃|, _, hdet _ (hlop T hT), fun n D w hn hD hDn => ?_⟩
  have hNR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hpow : (D : ℝ) ^ (1 + γ) ≤ n := by
    refine (Real.rpow_le_rpow hD0.le hDn (by linarith)).trans ?_
    rw [← Real.rpow_mul (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hNR hε).trans_eq (Real.rpow_one _)
  have hnD : (n : ℝ) * D ≤ preBound31 γ n D := by
    rw [preBound31, le_div_iff₀ (Real.rpow_pos_of_pos hD0 _)]
    have hsplit : (D : ℝ) ^ (1 + γ) = D * (D : ℝ) ^ γ := by rw [Real.rpow_add hD0, Real.rpow_one]
    have hlog := Real.log_nonneg hDR
    nlinarith [one_le_pow₀ (n := 2) (by linarith : 1 ≤ Real.log D + 1)]
  have hnD1 : (1 : ℝ) ≤ (n : ℝ) * D := one_le_mul_of_one_le_of_one_le hNR hDR
  have hq1 := one_le_queryBound31 hD hq
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 := (hb n D w 1 hn hD hDn).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by nlinarith))
  have h2 := (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity : (0 : ℝ) ≤ n * D + w + 1)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) * D + w + 1 ≤ 2 * (preBound31 γ n D + w * queryBound31 q D)) (abs_nonneg _))
  have h3 := (mul_le_mul_of_nonneg_right (le_abs_self C₃) (by positivity : (0 : ℝ) ≤ w + 1)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith : (w : ℝ) + 1 ≤ preBound31 γ n D + w * queryBound31 q D) (abs_nonneg _))
  change T n D w 1 + C₁ * ((n : ℝ) * D + w + 1) + C₃ * ((w : ℝ) + 1) ≤ _
  linarith

end ImprovedExponents
