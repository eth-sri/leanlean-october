module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Moments.Lattice

@[expose] public noncomputable section

namespace OAI

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentPrimary

open ConcreteTraceCRT CompletedGauss

variable (c : O)

section
variable (χ : MulChar (O ⧸ Ideal.span {c}) ℂ)

def primaryIdealCharacter :
    Ideal O →* ℂ :=
  χ.toMonoidHom.comp ((Ideal.Quotient.mk (Ideal.span {c})).toMonoidHom.comp
    primaryGeneratorHom.toMonoidHom)

@[simp] theorem primaryIdealCharacter_apply (I : Ideal O) :
    primaryIdealCharacter c χ I =
      χ (Ideal.Quotient.mk (Ideal.span {c}) (primaryGenerator I)) := rfl

end

theorem primaryIdealCharacter_norm_le_one (hc : c ≠ 0)
    (χ) (I) :
    ‖primaryIdealCharacter c χ I‖ ≤ 1 := by
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  exact QuadraticInitialBound.norm_finite_character_le_one χ _
