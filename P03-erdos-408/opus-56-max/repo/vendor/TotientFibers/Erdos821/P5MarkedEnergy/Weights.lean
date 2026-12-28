module

public import Erdos821.P5MarkedEnergy.WeightedMean

/-! The local-energy weight `(1+|h t|)^(-j)` and the split of its weighted
integral into a medium time range and a weighted tail. -/

@[expose] public noncomputable section

namespace Erdos821.P5Marked

variable (j : ℕ) (h t : ℝ)

/-- The weight of `LocalMellinEnergyTask`. -/
def wj  := (1 + |h * t|) ^ (-(j : ℤ))

theorem wj_eq : wj j h t = ((1 + |h * t|) ^ j)⁻¹ := by
  unfold wj; simp
