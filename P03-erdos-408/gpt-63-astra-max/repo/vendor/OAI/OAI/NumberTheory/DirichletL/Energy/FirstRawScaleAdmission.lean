module

public import OAI.NumberTheory.DirichletL.Moments.FirstSecondInputGates
public import OAI.NumberTheory.DirichletL.Energy.AmplifiedRayDictionary

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstRawScaleAdmission
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum
open CenteredMomentAmplificationChildInput CenteredMomentFirstAnnularInput
open CenteredMomentFirstChildLower CenteredMomentFirstAmplificationChoice
variable {α:Type*}[Fintype α]

variable (s:Input α)

def parentLower (Z:ℝ):ℝ:=
  min (min (Real.logb Z s.X₁) <| Real.logb Z s.X₂)
    <| min (Real.logb Z s.Y₁) <| Real.logb Z s.Y₂

theorem parent_lower_scales (Z:ℝ)(hZ:1<Z):
    Z^parentLower s Z≤s.X₁ ∧ Z^parentLower s Z≤s.X₂ ∧
    Z^parentLower s Z≤s.Y₁ ∧ Z^parentLower s Z≤s.Y₂:=by
  have h (X:ℝ)(hX:0<X)(hx:parentLower s Z≤Real.logb Z X):Z^parentLower s Z≤X:=le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le hZ.le hx) <| Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hX
  exact ⟨h _ s.X₁_pos <| min_le_left _ _ |>.trans <| min_le_left _ _,
    h _ s.X₂_pos <| min_le_left _ _ |>.trans <| min_le_right _ _,
    h _ s.Y₁_pos <| min_le_right _ _ |>.trans <| min_le_left _ _,
    h _ s.Y₂_pos <| min_le_right _ _ |>.trans <| min_le_right _ _⟩

variable (C R:HeckeIdeal) (hC:C≠0) (B:actualAllocations s.pools C) (τ:Character)
include hC

theorem main_minimum_lower (t Z:ℝ)(hZ:1<Z):
    let d:=child s C R B τ t
    let r:=parentLower s Z-Real.logb Z 𝒩 C
    Z^r≤d.X₁ ∧ Z^r≤d.X₂ ∧ Z^r≤d.Y₁ ∧ Z^r≤d.Y₂:=by
  have h:=parent_lower_scales s Z hZ
  exact child_lower s C R hC B τ t Z (parentLower s Z) hZ h.1 h.2.1 h.2.2.1 h.2.2.2

variable (t:ℝ) (p:HeckeO) (hp:p≠0) (k:ℕ)
  (Bp:actualAllocations (activeInput <| child s C R B τ t).pools <| ⟮p⟯^k)
  (υ:Character)
include hp

theorem active_error_lower (v Z r:ℝ)(hZ:1<Z)
    (hX₁:Z^r≤s.X₁)(hX₂:Z^r≤s.X₂)(hY₁:Z^r≤s.Y₁)(hY₂:Z^r≤s.Y₂):
    let d:=child (activeInput <| child s C R B τ t) (⟮p⟯^k) (R*C) Bp υ v
    let r':=r-Real.logb Z 𝒩 C-errorRemoval p Z k
    Z^r'≤d.X₁ ∧ Z^r'≤d.X₂ ∧ Z^r'≤d.Y₁ ∧ Z^r'≤d.Y₂:=by
  have hc:=child_lower s C R hC B τ t Z r hZ hX₁ hX₂ hY₁ hY₂
  have hh:=child_lower (activeInput <| child s C R B τ t) (⟮p⟯^k) (R*C)
    (pow_ne_zero k <| Ideal.span_singleton_eq_bot.not.mpr hp) Bp υ v Z (r-Real.logb Z 𝒩 C) hZ
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  simpa only [show Real.logb Z 𝒩 ((⟮p⟯:HeckeIdeal)^k)=errorRemoval p Z k by
    rw [map_pow,Nat.cast_pow,Real.logb_pow]
    rfl] using hh

theorem error_minimum_lower (v Z:ℝ)(hZ:1<Z):
    let d:=child (activeInput <| child s C R B τ t) (⟮p⟯^k) (R*C) Bp υ v
    let r':=parentLower s Z-Real.logb Z 𝒩 C-errorRemoval p Z k
    Z^r'≤d.X₁ ∧ Z^r'≤d.X₂ ∧ Z^r'≤d.Y₁ ∧ Z^r'≤d.Y₂:=by
  have h:=parent_lower_scales s Z hZ
  exact active_error_lower s C R hC B τ t p hp k Bp υ v Z (parentLower s Z) hZ
    h.1 h.2.1 h.2.2.1 h.2.2.2

end OAI.SevenEighths.CenteredMomentEnergyFirstRawScaleAdmission
