module

public import OAI.NumberTheory.DirichletL.Hecke.RayFamily
public import OAI.NumberTheory.DirichletL.RayQuotient

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeRayQuotient

open HeckeFamily

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)

def character (χ)  :=
  HeckeRayFamily.character M (RayQuotient.toFullRay M H hH χ)

theorem idealCoeff_character (χ : RayQuotient.Characters M H) (I) :
    idealCoeff (character M H hH χ) I = RayQuotient.idealCharacter M H hH χ I := rfl
