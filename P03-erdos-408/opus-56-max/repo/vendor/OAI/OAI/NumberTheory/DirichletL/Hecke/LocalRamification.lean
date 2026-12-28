module

public import OAI.NumberTheory.DirichletL.Moments.Canonical
public import OAI.NumberTheory.DirichletL.ResidueCharacter

public section

namespace OAI.SevenEighths.HeckeLocalRamification

open CenteredMomentCorrelation ActualEisensteinCubic

open ConcretePrimeRowBridge hiding O

theorem primePowerCharacter_eq_one_iff (P : Ideal O) [P.IsMaximal]
    {c } (hc : 1 ≤ c) (χ : MulChar (O ⧸ P) ℂ) :
    primePowerCharacter P hc χ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    apply MulChar.ext
    intro u
    obtain ⟨x,hx⟩ := primePowerReduction_surjective P hc u
    have heq := congrArg (fun f => f x) h
    rw [primePowerCharacter_apply, hx, MulChar.one_apply (by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        apply (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P (by omega)).mpr
        change Ideal.Quotient.mk P a = u at hx
        rw [hx]
        exact u.isUnit)] at heq
    simpa  using heq
  · rintro rfl
    apply MulChar.ext
    intro u
    rw [primePowerCharacter_apply, MulChar.one_apply u.isUnit,
      MulChar.one_apply (u.isUnit.map (primePowerReduction P hc))]
