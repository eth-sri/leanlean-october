module

public import Erdos821.P3Clean.SmallNormalization

/-! The physical conditioning map, in the original small mark measure. -/

@[expose] public noncomputable section

attribute [local instance 10000] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

local instance (priority := 11000) physicalBoolEqDecidable (b c : Bool) : Decidable (b = c) :=
  instDecidableEqBool b c

theorem physicalSmallCoefficient_norm_sq (F) (P) (J)
    (y) (z) (hV : ∀ g : P.SmallGroup, 0 ≤ P.V g.val) :
    ‖physicalSmallCoefficient F P J y * z‖ ^ 2 =
      smallMarkMass P (J + F.ell) * ‖smallArrayCoefficient F P J y * z‖ ^ 2 := by
  rw [physicalSmallCoefficient, mul_assoc, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (show 0 ≤ smallMarkMass P (J + F.ell) from Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g) _))]
