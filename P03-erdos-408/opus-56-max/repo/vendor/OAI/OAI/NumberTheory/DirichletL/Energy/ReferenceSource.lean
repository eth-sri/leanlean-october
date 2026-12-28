module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceReflection

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentEnergyReferenceSource

open HeckeDyadic CenteredMomentEnergyState CenteredMomentAllocatedNaturalRadial CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

def signedCommonSource {Z Bmask bΦ }(s:NaturalState Z Bmask bΦ)
    (W₁ W₂)(pool)(β:α→Ideal O→ℂ)(P)
    (t X₁ X₂)(z) :=
  let χ:=naturalCharacter s.character z
  let R:=CompletedGauss.primeSupport s.puncture
  ∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈(Finset.univ:Finset α).powerset,
    signedCoefficient χ R D₁ D₂ J pool (fun i=>heightCoefficient (β i) t) P *
      (polynomial χ false W₁ (X₁/ (∏I∈D₁,I).absNorm) 0 t *
       polynomial χ false W₂ (X₂/ (∏I∈D₂,I).absNorm) 0 t *
       ∏i∈Finset.univ\J,naturalSlot χ (pool i) (heightCoefficient (β i) t) (P i))
