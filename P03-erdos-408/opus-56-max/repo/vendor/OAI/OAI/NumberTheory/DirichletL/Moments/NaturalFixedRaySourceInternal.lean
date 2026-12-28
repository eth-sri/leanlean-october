module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceCharacters
public import OAI.NumberTheory.DirichletL.Moments.HeckeExceptionalEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalFixedRaySource

open HeckeFamily

section
variable (Q : Ideal O)

def internalQ (η₀ : Character)  := Q⊓η₀.modulus

lemma internalQ_ne_zero (hQ : Q≠0) (η₀) : internalQ Q η₀≠0 :=
  Ideal.inf_ne_bot_of_ne_bot hQ η₀.modulus_ne_bot

lemma internalQ_ne_top (hQ : Q≠⊤) (η₀) : internalQ Q η₀≠⊤ := by
  intro h
  exact hQ (top_le_iff.mp (h ▸ (inf_le_left : internalQ Q η₀≤Q)))

end

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
