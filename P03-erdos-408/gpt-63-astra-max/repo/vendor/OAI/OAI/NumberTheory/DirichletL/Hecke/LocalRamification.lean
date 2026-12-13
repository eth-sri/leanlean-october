module

public import OAI.NumberTheory.DirichletL.Moments.Canonical
public import OAI.NumberTheory.DirichletL.ResidueCharacter

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeLocalRamification
open scoped Classical
open CenteredMomentCorrelation CenteredMomentCanonical ActualEisensteinCubic
open ConcretePrimeRowBridge hiding O

variable (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2) {c : ℕ}
  (hc : 1 ≤ c)

theorem primePowerCharacter_eq_one_iff (χ : MulChar (O ⧸ P) ℂ) :
    primePowerCharacter P hc χ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    apply MulChar.ext
    intro u
    obtain ⟨x,hx⟩ := primePowerReduction_surjective P hc (u : O ⧸ P)
    have hux : IsUnit x := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P (by omega) |>.mpr
      change Ideal.Quotient.mk P a = (u : O ⧸ P) at hx
      rw [hx]
      exact u.isUnit
    have heq := congrArg (fun f : MulChar (O ⧸ P^c) ℂ => f x) h
    rw [primePowerCharacter_apply, hx, MulChar.one_apply hux] at heq
    simpa using heq
  · rintro rfl
    apply MulChar.ext
    intro u
    rw [primePowerCharacter_apply, MulChar.one_apply u.isUnit,
      MulChar.one_apply <| u.isUnit.map <| primePowerReduction P hc]

include hchar in
theorem canonicalPrimePowerCharacter_eq_one_iff : canonicalPrimePowerCharacter P hg hc = 1 ↔ 6 ∣ c := by
  rw [canonicalPrimePowerCharacter, primePowerCharacter_eq_one_iff,
    ← orderOf_dvd_iff_pow_eq_one, actualSextic_order_six P hg hchar]

end OAI.SevenEighths.HeckeLocalRamification
