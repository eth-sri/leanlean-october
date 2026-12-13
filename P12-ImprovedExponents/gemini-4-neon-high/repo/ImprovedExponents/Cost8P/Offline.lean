module

public import ImprovedExponents.Pipeline.OfflineWithin
public import ImprovedExponents.Cost8P.Costs

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Real Light Light.Sec4

theorem offlineWithinP (c₀ : ℕ) {a b p q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (hc : 10 * b < a)
    (hp : 1 ≤ p) (hθ : 10 * p < 9 * q) {γ ε : ℝ} (hγ0 : 0 < γ)
    (hγ : γ < gammaX ((a : ℝ) / b) ((p : ℝ) / q)) (hε : ε < RcP ((a : ℝ) / b) γ) :
    ∃ m₁ : ℕ, ∀ (m₀ : ℕ) (hm₀ : 1 ≤ m₀), m₁ ≤ m₀ →
      ∃ A : ℝ, ∀ N D₀ w : ℕ, 1 ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
        (tOffline32P c₀ ⟨a, b, p, q, m₀, hb, hq, hc, hp, hθ, hm₀⟩ N D₀ w : ℝ) + 400
          ≤ A * (preBound31 γ N D₀ + (w : ℝ) * queryBound31 (qOf ((p : ℝ) / q)) D₀) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcR : (10 : ℝ) < (a : ℝ) / b := (lt_div_iff₀ hbR).2 (by exact_mod_cast hc)
  have hθ0 : (0 : ℝ) < (p : ℝ) / q := div_pos (by exact_mod_cast hp) hqR
  have hθ1 : (p : ℝ) / q < 0.9 := by
    rw [div_lt_iff₀ hqR]; have : (10 : ℝ) * p < 9 * q := by exact_mod_cast hθ
    linarith
  have hA := basePruned_pos (by linarith : 1 < (a : ℝ) / b)
  have hden := thinR_den_pos hA hγ0.le
  have hR0 : 0 < RcP ((a : ℝ) / b) γ := thinR_pos hA hγ0.le
  set ε₁ := max ε (RcP ((a : ℝ) / b) γ / 2)
  have hε₁0 : 0 < ε₁ := lt_max_of_lt_right (by positivity)
  have hε₁R : ε₁ < RcP ((a : ℝ) / b) γ := max_lt hε (by linarith)
  obtain ⟨C, m₁, hC, hcost⟩ := costsP hcR hθ0 hθ1 hγ0.le hγ hε₁0 hε₁R
  have h4le : log 4 ≤ basePruned ((a : ℝ) / b) := by
    have hH := entropy_nonneg (by positivity : 0 ≤ 1 / ((a : ℝ) / b))
      ((div_le_one (by linarith)).2 (by linarith))
    have h3 : log 4 ≤ 9 * log 3 := by
      have h := log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 3 ^ 9)
      rw [log_pow] at h; push_cast at h; exact h
    unfold basePruned; nlinarith [log_pos (by norm_num : (1 : ℝ) < 3)]
  have hRle1 : RcP ((a : ℝ) / b) γ ≤ 1 := by
    unfold RcP thinR; rw [div_le_one hden]; nlinarith [log_four_pos]
  have hRγ : RcP ((a : ℝ) / b) γ * γ ≤ 1 := by
    unfold RcP thinR; rw [div_mul_eq_mul_div, div_le_one hden]; linarith
  refine ⟨m₁, fun m₀ hm₀ hm₁ => ?_⟩
  obtain ⟨A, hA'⟩ := exists_tOffline32P_le ⟨a, b, p, q, m₀, hb, hq, hc, hp, hθ, hm₀⟩ hC c₀ 400
  refine ⟨A, fun N D₀ w hN hD hDN => ?_⟩
  have hDN₁ : (D₀ : ℝ) ≤ (N : ℝ) ^ ε₁ :=
    hDN.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (le_max_left _ _))
  refine hA' w ⟨hN, hD, le_of_le_rpow hN (hε₁R.le.trans hRle1) hDN₁,
    one_le_preBound31 hD (rpow_le_sq hN hγ0.le (by nlinarith) hDN₁),
    one_le_queryBound31 hD (qOf_nonneg _ hθ0 hθ1), fun hm => ?_⟩
  have hm1 : 1 ≤ logFour D₀ := le_trans hm₀ hm
  obtain ⟨hfit, hpre, hquery⟩ := hcost D₀ N (logFour D₀) (two_le_of_clog hm1) hDN₁
    (ceil_logb_four D₀).symm (le_trans hm₁ hm)
  rw [levelsOf_div a _ hb] at hfit hpre hquery
  rw [switchOf_div p _ hq] at hpre hquery
  exact ⟨⟨hm1, RatParams.ten_le_L _ _, RatParams.t_le _ _, hfit⟩,
    hpre.trans (mul_le_mul_of_nonneg_left (le_preBound31 hD le_rfl) hC),
    hquery.trans (mul_le_mul_of_nonneg_left (le_queryBound31 hD le_rfl) hC)⟩

end ImprovedExponents
