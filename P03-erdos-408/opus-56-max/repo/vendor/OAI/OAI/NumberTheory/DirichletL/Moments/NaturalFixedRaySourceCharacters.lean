module

public import OAI.NumberTheory.DirichletL.Moments.NaturalRowSourceDictionary
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryRelativeSlots
public import OAI.NumberTheory.DirichletL.Moments.FixedRayInducingTransport
public import OAI.NumberTheory.DirichletL.Hecke.PrimeScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalFixedRaySource

open HeckeFamily

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

def relativeCharacter (η₀ : Character) (θ : RayQuotient.Characters M H)  :=
  (HeckeRayQuotient.character M H hH θ).product η₀.inverse

lemma relativeCharacter_ideal (η₀) (θ : RayQuotient.Characters M H) (I) :
    idealCoeff (relativeCharacter M H hH η₀ θ) I=
      idealCoeff (HeckeRayQuotient.character M H hH θ) I*idealCoeff η₀.inverse I :=
  idealCoeff_product _ _ _

lemma relativeCharacter_fixedQ (η₀) (θ : RayQuotient.Characters M H)
    (Q) (hQM : Q≤M) (hQη : Q≤η₀.modulus) :
    Q≤(relativeCharacter M H hH η₀ θ).modulus := le_inf hQM hQη
