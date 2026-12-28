module

public import OAI.NumberTheory.DirichletL.Descent.FirstProfileIdentity

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

variable (s : Fin 9 → ℝ)

def firstRootScale  :=
  s 3 * Real.sqrt (s 4) * s 5 * Real.sqrt (s 7) * Real.sqrt (s 8)

theorem firstRootScale_pos (hs : ∀ i, 0 < s i) :
    0 < firstRootScale s := by
  unfold firstRootScale
  exact mul_pos (mul_pos (mul_pos (mul_pos (hs 3) (Real.sqrt_pos.2 (hs 4)))
    (hs 5)) (Real.sqrt_pos.2 (hs 7))) (Real.sqrt_pos.2 (hs 8))
