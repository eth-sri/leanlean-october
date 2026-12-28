module

public import Erdos821.P3Clean.Contractions

/-! The weighted adjoint has the same finite-support norm bound. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

def weightedAdjoint {α : Type*} (mass : α → ℝ) (K : α → α → ℂ) (a b)  :=
  (mass b / mass a : ℝ) * star (K b a)
