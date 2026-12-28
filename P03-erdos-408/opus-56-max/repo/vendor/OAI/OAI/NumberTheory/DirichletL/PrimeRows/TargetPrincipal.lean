module

public import OAI.NumberTheory.DirichletL.PrimeRows.CanonicalRayCube

@[expose] public noncomputable section

namespace OAI

open UniqueFactorizationMonoid

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily

local notation "O" => HeckeFamily.O

def targetPrincipalSupport (η : Character)  :=
  (normalizedFactors (η.modulus*Ideal.span {rowMaskElement}*Ideal.span { 72 })).toFinset
