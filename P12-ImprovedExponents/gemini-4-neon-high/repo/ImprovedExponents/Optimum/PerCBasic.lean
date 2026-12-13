module

public import ImprovedExponents.ExactCount.Tail

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Real Set

noncomputable def thinR (A γ : ℝ) : ℝ := log 4 / (A + γ * log 4)
noncomputable def basePruned (c : ℝ) : ℝ := c / 2 * entropy (1 / c) + (c - 1) * log 3
noncomputable def RcP (c γ : ℝ) : ℝ := thinR (basePruned c) γ
noncomputable def cEntropy (c : ℝ) : ℝ := negMulLog (c - 1) - negMulLog c

theorem thinR_den_pos {A γ : ℝ} (hA : 0 < A) (hγ : 0 ≤ γ) : 0 < A + γ * log 4 :=
  add_pos_of_pos_of_nonneg hA (mul_nonneg hγ log_four_pos.le)

theorem thinR_pos {A γ : ℝ} (hA : 0 < A) (hγ : 0 ≤ γ) : 0 < thinR A γ :=
  div_pos log_four_pos (thinR_den_pos hA hγ)

theorem basePruned_eq {c : ℝ} (hc : 1 < c) :
    basePruned c = 1 / 2 * cEntropy c + (c - 1) * log 3 := by
  have hc0 : 0 < c := by linarith
  have h1 : 1 - 1 / c = (c - 1) / c := by field_simp
  unfold basePruned
  rw [entropy, h1, log_div (sub_pos.2 hc).ne' hc0.ne', one_div, log_inv]
  simp only [cEntropy, negMulLog]; field_simp; ring

theorem basePruned_pos {c : ℝ} (hc : 1 < c) : 0 < basePruned c := by
  have hH : 0 ≤ entropy (1 / c) := entropy_nonneg (by positivity) ((div_le_one (by linarith)).2 hc.le)
  have h3 : 0 < (c - 1) * log 3 := mul_pos (sub_pos.2 hc) (log_pos (by norm_num))
  have h2 : 0 ≤ c / 2 * entropy (1 / c) := mul_nonneg (by positivity) hH
  unfold basePruned; linarith

theorem basePruned_continuousOn : ContinuousOn basePruned (Ioi 10) := by
  have h : Continuous fun c : ℝ => 1 / 2 * cEntropy c + (c - 1) * log 3 := by
    unfold cEntropy; fun_prop
  exact (h.continuousOn.congr fun _ hx => basePruned_eq hx).mono (Ioi_subset_Ioi (by norm_num))

end ImprovedExponents
