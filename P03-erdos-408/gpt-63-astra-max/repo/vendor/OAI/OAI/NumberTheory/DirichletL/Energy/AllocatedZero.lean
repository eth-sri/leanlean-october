module

public import OAI.NumberTheory.DirichletL.Energy.AllocatedBound
public import OAI.NumberTheory.DirichletL.Energy.AllocatedProfiles
public import OAI.NumberTheory.DirichletL.Energy.Reindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyAllocatedZero
open scoped Classical
open HeckeFamily CenteredMomentAllocatedNaturalSource CenteredMomentDivisorAllocation
open CenteredMomentRetainedProfile
open CenteredMomentRadialEligibleEnergy (Radial)
variable {α:Type*}[Fintype α][DecidableEq α]

lemma allocatedScale_le (D:HeckeIdeal)
    (a:Allocation D (Finset.univ:Finset (α⊕Fin 2)))(X:ℝ)(hX:0<X)
    (j:Fin 2)(F:HeckeIdeals)(hF:∀I∈F,I≠0):
    clippedScale (rawScale D a X j)/𝒩 (∏I∈F,I)≤max 1 X:=by
  have hn:1≤𝒩 (CenteredMomentDivisorRectangle.selectedPlain D a j):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| CenteredMomentDivisorExtraction.selectedDivisor_ne_zero D Finset.univ a <| Sum.inr j
  have hf:1≤𝒩 (∏I∈F,I):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Finset.prod_ne_zero_iff.mpr hF
  exact div_le_self (by unfold clippedScale;positivity) hf |>.trans
    <| max_le_max_left 1 <| div_le_self hX.le hn

end OAI.SevenEighths.CenteredMomentEnergyAllocatedZero
