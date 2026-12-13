module

public import ImprovedExponents.Pipeline.ThinClaim
public import ImprovedExponents.Optimum.PerCBasic

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Light Light.Sec4

theorem ThinClaim.mono_gamma {M : DetTimeModel} {ε γ γ' q : ℝ} (h : ThinClaim M ε γ q)
    (hγ : γ' ≤ γ) : ThinClaim M ε γ' q := by
  obtain ⟨C, T, hT, hb⟩ := h
  refine ⟨max C 0, T, hT, fun N D w u hN hD hDN => ?_⟩
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog := Real.log_nonneg hDR
  have hpre : preBound31 γ N D ≤ preBound31 γ' N D :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hDR hγ)
  have hpre0 : 0 ≤ preBound31 γ N D := by unfold preBound31; positivity
  have hq0 : 0 ≤ (w : ℝ) * queryBound31 q D := by unfold queryBound31; positivity
  nlinarith [hb N D w u hN hD hDN, le_max_left C 0, le_max_right C 0]

theorem rat_eq_div {r : ℚ} (hr : 0 ≤ r) : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
  rw [show (r.num.toNat : ℝ) = (r.num : ℝ) by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)),
    Rat.cast_def]

theorem mul_num_lt_mul_den {r : ℚ} (hr : 0 ≤ r) {k l : ℕ} (hl : 0 < l)
    (h : (r : ℝ) < (k : ℝ) / l) : l * r.num.toNat < k * r.den := by
  rw [rat_eq_div hr, div_lt_div_iff₀ (by exact_mod_cast r.den_pos) (by exact_mod_cast hl)] at h
  exact_mod_cast (by linarith : (l : ℝ) * (r.num.toNat : ℝ) < (k : ℝ) * (r.den : ℝ))

end ImprovedExponents
