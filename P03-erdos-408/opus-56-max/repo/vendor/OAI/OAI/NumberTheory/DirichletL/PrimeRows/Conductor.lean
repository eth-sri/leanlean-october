module

public import OAI.NumberTheory.DirichletL.PrimeRows.Euler
public import OAI.NumberTheory.DirichletL.ConductorBounds

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification HeckeRowClosure ProbePhysical

def conductorConstant  :=
  (Ideal.span {rowMaskElement}:Ideal O).absNorm*(Ideal.span { 72 }:Ideal O).absNorm

theorem rawRow_conductor (u) :
    (rawRow u).modulus.absNorm≤conductorConstant*(Ideal.span {u.val}:Ideal O).absNorm := by
  have hb := (Classical.choose_spec
    (exists_row_character_with_conductor (fixedSourcePrincipal ∅ (by simp)) rowMaskElement 1 u.val
      rowMaskElement_ne_zero one_ne_zero u.property.1 (dvd_mul_left _ _) (dvd_mul_right _ _))).1
  change (rawRow u).modulus.absNorm≤_ at hb
  simpa [rowConductorBound,conductorConstant,fixedSourcePrincipal,HeckeRayFamily.character,
    Character.ofResidue] using hb

variable (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P)

theorem rowCharacter_conductor (u) :
    (rowCharacter S hS u).modulus.absNorm≤
      conductorConstant*(Ideal.span {u.val}:Ideal O).absNorm*(∏P∈S,P).absNorm := by
  change ((rawRow u).modulus* ∏P∈S,P).absNorm≤_
  rw [map_mul]
  exact Nat.mul_le_mul_right _ (rawRow_conductor u)

theorem targetRow_excluded_conductor
    (η) (u) :
    ((targetRow η u).excludePrimes S hS).modulus.absNorm≤
      η.modulus.absNorm*conductorConstant*(Ideal.span {u.val}:Ideal O).absNorm*(∏P∈S,P).absNorm := by
  change ((targetRow η u).modulus* ∏P∈S,P).absNorm≤_
  rw [map_mul]
  exact Nat.mul_le_mul_right _ (by
      let : Finite (O ⧸ η.modulus) := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
      let : Finite (O ⧸ (rawRow u).modulus) := Ring.HasFiniteQuotients.finiteQuotient (rawRow u).modulus_ne_bot
      calc
        _ ≤ η.modulus.absNorm*(rawRow u).modulus.absNorm :=
          FiniteConductor.absNorm_inf_le_mul _ _
        _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left η.modulus.absNorm (rawRow_conductor u))
