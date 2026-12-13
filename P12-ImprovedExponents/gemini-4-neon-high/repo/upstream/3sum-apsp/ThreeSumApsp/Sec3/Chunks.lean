module

public import PaperStatements
public import ThreeSumApsp.Util.Ceil
public import ThreeSumApsp.Util.Counting

public section

namespace ThreeSumApsp

theorem one_le_queryCap {n D : ℕ} (hD : 1 ≤ D) (hDn : D ≤ n) : 1 ≤ queryCap n D := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hD.trans hDn
  refine Nat.le_floor ?_
  rw [Nat.cast_one, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
  exact ((Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ h1 two_ne_zero⟩).trans
    (by exact_mod_cast hDn)).trans (le_self_pow₀ hn two_ne_zero)

end ThreeSumApsp
