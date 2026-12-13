/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Named quantities in the determinant and auxiliary-polynomial bounds for a
hypersurface of degree `d` in `ℙ^(n+2)`, and the bracket `auxDegreeBound` of the
coefficient-sensitive auxiliary theorem (CCDN Theorem 3.1.1). -/

@[expose] public section
namespace CCDN
noncomputable section

/-- The root `d ^ (1 / (n + 1))` of the degree. -/
abbrev degreeRoot (n d : ℕ) : ℝ := (d : ℝ) ^ (1 / (n + 1 : ℝ))

/-- The root `((n + 1)!) ^ (1 / (n + 1))`. -/
abbrev factorialRoot (n : ℕ) : ℝ := ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ))

/-- The coefficient-height exponent `1 / ((n + 1) d d ^ (1 / (n + 1)))`. -/
private lemma one_le_four_sub_inv (n : ℕ) : (1 : ℝ) ≤ 4 - 1 / (n + 1 : ℝ) := by
  have h := (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    (show 1 ≤ (n + 1 : ℝ) by simp)
  linarith

/-- `d ≤ d ^ (4 - 1 / (n + 1))` for a positive degree. -/
lemma le_rpow_four_sub_inv {n d : ℕ} (hd : 0 < d) :
    (d : ℝ) ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  simpa using Real.rpow_le_rpow_of_exponent_le hd1 (one_le_four_sub_inv n)

end
end CCDN
