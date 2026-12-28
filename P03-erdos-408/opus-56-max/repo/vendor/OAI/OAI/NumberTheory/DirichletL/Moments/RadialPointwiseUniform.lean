module

public import OAI.NumberTheory.DirichletL.Moments.RadialPointwiseEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRadialPointwiseUniform

open CenteredMomentEligibleEnergy CenteredMomentRadialEligibleEnergy

local notation "O" => ActualEisensteinCubic.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def Bound (ι) [Fintype ι] [DecidableEq ι] (C ε:ℝ)  :=
  ∀(s:Data ι) (r:Radial) (D:Ideal O),Squarefree D →
    ∀E Z:ℝ,0≤E → 1<Z → (∀a∈s.toSource.active D,childEnergy s r D a≤E) →
    energy s r D≤C* Ideal.absNorm D ^(2*ε)*Z^ s.toSource.allowance Z *
      (s.profileFactor*E)/ Ideal.absNorm D
