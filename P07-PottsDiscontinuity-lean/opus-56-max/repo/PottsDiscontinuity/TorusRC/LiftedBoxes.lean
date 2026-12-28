module

public import PottsDiscontinuity.FK.DomainMarkov
public import PottsDiscontinuity.TorusRC.MeasureBridge
public import PottsDiscontinuity.FK.VolumeComparison
public import PottsDiscontinuity.TorusRC.LiftedPaths

/-! # Native square boxes in the integer cover and their torus embeddings -/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength

variable {N M : ℕ}

noncomputable section

/-- Reduction modulo a period is injective on any half-open interval of that
period's length. This permits boxes with negative lifted coordinates. -/
theorem periodicCoordinate_eq_of_interval (hp : 0 < N) (L a b : ℤ)
    (ha : L ≤ a ∧ a < L + (N : ℤ)) (hb : L ≤ b ∧ b < L + (N : ℤ))
    (hab : periodicCoordinate hp a = periodicCoordinate hp b) : a = b := by
  have hmod := congrArg (fun z : Fin N => (z.val : ℤ)) hab
  simp only [periodicCoordinate_val] at hmod
  have hshift := (show Int.ModEq (N : ℤ) a b from hmod).sub_right L
  change (a - L) % (N : ℤ) = (b - L) % (N : ℤ) at hshift
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hshift
  omega

end

end PottsDiscontinuity.TorusRC
