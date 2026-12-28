module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

def globalNormalization (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P)
    (η) (u) (x w z)  :=
  (LFunction (fixedSourcePrincipal S hS) (6*z))⁻¹*
    (LFunction (rowCharacter S hS u) w)⁻¹*LFunction ((targetRow η u).excludePrimes S hS) x
