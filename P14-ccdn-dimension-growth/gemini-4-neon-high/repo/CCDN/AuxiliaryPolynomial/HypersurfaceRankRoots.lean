/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.AuxiliaryPolynomial.HypersurfaceRankProfile

@[expose] public section
namespace CCDN
noncomputable section

theorem hypersurface_rank_root_bounds {r d M s : ℕ} (hrpos : 0 < r) (hdM : d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M) :
    (d : ℝ) ^ (1 / (r : ℝ)) * ((M : ℝ) - d + 1) ≤
        (r.factorial : ℝ) ^ (1 / (r : ℝ)) * (s : ℝ) ^ (1 / (r : ℝ)) ∧
      (r.factorial : ℝ) ^ (1 / (r : ℝ)) * (s : ℝ) ^ (1 / (r : ℝ)) ≤
        (d : ℝ) ^ (1 / (r : ℝ)) * ((M : ℝ) + r) := by
  obtain ⟨hl, hu⟩ := hypersurface_rank_power_bounds hdM hr
  have hfac : (0 : ℝ) < r.factorial := by positivity
  have hmd : (0 : ℝ) ≤ (M : ℝ) - d + 1 := by linarith [show (d : ℝ) ≤ M by exact_mod_cast hdM]
  have hlroot := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hmd r))
    ((div_le_iff₀ hfac).mp hl) (by positivity : 0 ≤ 1 / (r : ℝ))
  have huroot := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg s) hfac.le)
    ((le_div_iff₀ hfac).mp hu) (by positivity : 0 ≤ 1 / (r : ℝ))
  rw [Real.mul_rpow (Nat.cast_nonneg d) (pow_nonneg hmd r), Real.mul_rpow (Nat.cast_nonneg s) hfac.le,
    one_div, Real.pow_rpow_inv_natCast hmd hrpos.ne'] at hlroot
  rw [Real.mul_rpow (Nat.cast_nonneg s) hfac.le, Real.mul_rpow (Nat.cast_nonneg d) (by positivity),
    one_div, Real.pow_rpow_inv_natCast (by positivity) hrpos.ne'] at huroot
  exact ⟨by simpa only [one_div, mul_comm] using hlroot, by simpa only [one_div, mul_comm] using huroot⟩

end
end CCDN
