module

public import OAI.NumberTheory.DirichletL.Moments.DivisorRectangle

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDivisorRows

open CenteredMomentDivisorAllocation CenteredMomentDivisorRectangle CenteredMomentHeckeExpansion CenteredMomentRectangle HeckeFamily

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allocatedRectangle (η) (m A z) (t)
    (S : ι → Finset (Ideal O)) (β : ι → Ideal O → ℂ)
    (D) (a)
    (W₁ W₂) (X₁ X₂ Y₁ Y₂)  :=
  ∑ v : (i : ι) → S i,(∏ i,β i (v i))*
    ∑' I : Ideal O,∑' J : Ideal O,
      allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a *
        rowWeight η m A z t ((∏ i, v i)*I*J)*
        idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J
