module

public import OAI.NumberTheory.DirichletL.Moments.RetainedEnergy
public import OAI.NumberTheory.DirichletL.Moments.DivisorRowEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDivisorRetained

open CenteredMomentDivisorAllocation CenteredMomentDivisorRectangle CenteredMomentDivisorRaw CenteredMomentRetainedEnergy HeckeFamily

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allocatedPositiveRow (η) (m A z) (t)
    (S : ι → Finset (Ideal O)) (β : ι → Ideal O → ℂ) (P : ι → ℝ)
    (D) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂) (X₁ X₂)  :=
  retainedPositiveRow η m A z W₁ W₂ (fun i : liveIndices D a => S i)
    (fun i : liveIndices D a => β i) (fun i : liveIndices D a => P i) t
    (X₁/Ideal.absNorm (selectedPlain D a 0)) (X₂/Ideal.absNorm (selectedPlain D a 1))
