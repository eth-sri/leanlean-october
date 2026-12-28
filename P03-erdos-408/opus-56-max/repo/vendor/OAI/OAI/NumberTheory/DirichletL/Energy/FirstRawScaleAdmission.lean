module

public import OAI.NumberTheory.DirichletL.Moments.FirstChildLower
public import OAI.NumberTheory.DirichletL.Energy.AmplifiedRayDictionary

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstRawScaleAdmission

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentAmplificationChildInput CenteredMomentFirstChildLower

variable {α:Type*}[Fintype α]

variable (s : Input α)

section
variable (Z : ℝ)

def parentLower :=
  min (min (Real.logb Z s.X₁) (Real.logb Z s.X₂))
    (min (Real.logb Z s.Y₁) (Real.logb Z s.Y₂))

theorem parent_lower_scales(hZ:1<Z):
    Z^ parentLower s Z ≤s.X₁ ∧ Z^ parentLower s Z ≤s.X₂ ∧
    Z^ parentLower s Z ≤s.Y₁ ∧ Z^ parentLower s Z ≤s.Y₂:=by
  have h (X:ℝ)(hX:0<X)(hx:parentLower s Z≤Real.logb Z X):Z^ parentLower s Z ≤X:=by
    calc
      _≤_:=Real.rpow_le_rpow_of_exponent_le hZ.le hx
      _=X:=Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hX
  exact ⟨h _ s.X₁_pos ((min_le_left _ _).trans (min_le_left _ _)),
    h _ s.X₂_pos ((min_le_left _ _).trans (min_le_right _ _)),
    h _ s.Y₁_pos ((min_le_right _ _).trans (min_le_left _ _)),
    h _ s.Y₂_pos ((min_le_right _ _).trans (min_le_right _ _))⟩

end

theorem main_minimum_lower(C R)(hC:C≠0)
    (B)(τ)(t Z)(hZ:1<Z):
    let d:=child s C R B τ t
    let r:=parentLower s Z-Real.logb Z C.absNorm
    Z^r≤d.X₁ ∧ Z^r≤d.X₂ ∧ Z^r≤d.Y₁ ∧ Z^r≤d.Y₂ :=by
  have h:=parent_lower_scales s Z hZ
  exact child_lower s C R hC B τ t Z (parentLower s Z) hZ h.1 h.2.1 h.2.2.1 h.2.2.2
