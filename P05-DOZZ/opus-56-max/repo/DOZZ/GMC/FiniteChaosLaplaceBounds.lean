module

public import DOZZ.GMC.Moments.GaussianFDD
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

namespace DOZZ.Proofs

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} (v : ι → ℝ) (γ : ℝ) {i : ι} (x : ι → ℝ)

/-- The finite-chaos mass is nonnegative when all coefficients are nonnegative. -/
theorem finiteChaosVectorMass_nonneg (ha : ∀ i, 0 ≤ a i) :
    0 ≤ finiteChaosVectorMass a v γ x := by
  classical
  exact Finset.sum_nonneg fun i hi => mul_nonneg (ha i) (Real.exp_nonneg _)

end DOZZ.Proofs
