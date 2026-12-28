module

public import OAI.NumberTheory.DirichletL.Hecke.IdealBridge
public import OAI.NumberTheory.DirichletL.IdealEuler

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeFamily

private instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

variable (χ : Character)

theorem idealCoeff_norm_le_one (I) : ‖idealCoeff χ I‖ ≤ 1 := by
  let : Finite (O ⧸ χ.modulus) := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  exact IdealCharacter.norm_ofResidue_le_one χ.modulus χ.residue χ.unit_trivial I

variable {s : ℂ} (hs : 1 < s.re)
include hs

theorem LFunction_eq_series :
    LFunction χ s = IdealEuler.series (idealCoeff χ) s := by
  rw [LFunction_eq_ideal_tsum χ hs]
  exact tsum_congr (by
      intro I
      change idealCoeff χ I / Ideal.absNorm I ^s =
        idealCoeff χ I * CubicEisenstein.fullIdealWeight s I
      by_cases hI : I = 0
      · grind
      · simp only [CubicEisenstein.fullIdealWeight, hI, ite_false,
          Complex.cpow_neg, div_eq_mul_inv])

theorem LFunction_ne_zero_of_one_lt_re :
    LFunction χ s ≠ 0 := by
  rw [LFunction_eq_series χ hs]
  exact IdealEuler.series_ne_zero (idealCoeff χ) (idealCoeff_norm_le_one χ) s hs
