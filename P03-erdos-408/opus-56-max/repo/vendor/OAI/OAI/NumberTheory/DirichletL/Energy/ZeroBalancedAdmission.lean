module

public import OAI.NumberTheory.DirichletL.Energy.ZeroBalancedDictionary
public import OAI.NumberTheory.DirichletL.Energy.NaturalSourceAdmission

public section

namespace OAI.SevenEighths.CenteredMomentEnergyZeroBalancedAdmission

open CenteredMomentEnergyState CenteredMomentFiniteProfileExceptional

variable {Z Bmask bΦ a b:ℝ}(s:NaturalState Z Bmask bΦ)(p:Profiles a b)(ha:0<a)

variable (t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)

local notation "inp"=>CenteredMomentEnergyZeroReferencePhysical.balancedInput s p ha t X₁ X₂ hX₁ hX₂

theorem four_upper_scales (Mcap Lgoal)(hZ:1<Z)(hL:0≤Lgoal)
    (hs:s.width≤Mcap)(hc₁:X₁≤Z^Lgoal)(hc₂:X₂≤Z^Lgoal) :
    (inp).X₁≤Z^ max Mcap (2*Lgoal) ∧
    (inp).X₂≤Z^ max Mcap (2*Lgoal) ∧
    (inp).Y₁≤Z^ max Mcap (2*Lgoal) ∧
    (inp).Y₂≤Z^ max Mcap (2*Lgoal) := by
  have hLg:Lgoal≤max Mcap (2*Lgoal):=by grind
  have hp := zero_lt_one.trans hZ
  refine ⟨hc₁.trans (Real.rpow_le_rpow_of_exponent_le hZ.le hLg),
    hc₂.trans (Real.rpow_le_rpow_of_exponent_le hZ.le hLg),?_,?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le hZ.le
    grind
  · calc
      _≤_:=div_le_self (mul_pos hX₁ hX₂).le (Real.one_le_rpow hZ.le (div_nonneg s.width_nonneg (by norm_num)))
      _≤_:=mul_le_mul hc₁ hc₂ hX₂.le (Real.rpow_pos_of_pos hp _).le
      _=_:=by rw [←Real.rpow_add hp];ring
      _≤_:=Real.rpow_le_rpow_of_exponent_le hZ.le (le_max_right _ _)
