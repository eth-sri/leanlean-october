module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

lemma pow_groups_le_rpow (C) (hC : 0 < C) (cardGroups : ℕ) (C0 L K)
    (_hC0 : 0 < C0) (hL1 : 1 < L) (hK0 : 0 ≤ K) (hK : C0 * Real.log C ≤ K)
    (hcard : (cardGroups : ℝ) ≤ C0 * Real.log L) :
    C ^ cardGroups ≤ L ^ K := by
  classical
  by_cases hC1 : 1 ≤ C
  · -- C ≥ 1, log C ≥ 0, use exp monotonic with card bound (preserves direction since log C ≥ 0)
    rw [show C ^ cardGroups = Real.exp (Real.log C * cardGroups) by
        have h1 : C ^ (cardGroups : ℝ) = Real.exp (Real.log C * (cardGroups : ℝ)) :=
          (Real.rpow_def_of_pos hC _).symm ▸ rfl
        have h2 : C ^ (cardGroups : ℝ) = C ^ cardGroups := Real.rpow_natCast C cardGroups
        grind, show L ^ K = Real.exp (K * Real.log L) by
        have h1 : L ^ K = Real.exp (Real.log L * K) := Real.rpow_def_of_pos (lt_trans zero_lt_one hL1) K
        grind]
    apply Real.exp_le_exp.mpr
    -- Need log C * card ≤ K * log L
    nlinarith
  · -- C < 1 (with 0<C<1), bound LHS ≤1 ≤ RHS (since K≥0, L>1 ⇒ L^K ≥1)
    push Not at hC1
    have hLHS_le_one : C ^ cardGroups ≤ 1 := pow_le_one₀ hC.le (le_of_lt hC1)
    have hRHS_ge_one : 1 ≤ L ^ K := by
      -- 1^K =1 ≤ L^K since 1≤L and 0≤K (rpow monotonic in base? Need Real.one_le_rpow?)
      linarith [Real.one_rpow K, Real.rpow_le_rpow zero_le_one hL1.le hK0]
    linarith
