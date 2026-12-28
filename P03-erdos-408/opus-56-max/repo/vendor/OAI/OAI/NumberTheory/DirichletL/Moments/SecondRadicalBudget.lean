module

public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondRadicalBudget

open HeckeFamily CenteredMomentSecondHeightFamily CenteredMomentChildRows RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

def fixedFactor  := (Ideal.span {(12:O)}).absNorm*
  (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm

theorem fixedFactor_pos : 0<fixedFactor := by
  unfold fixedFactor
  apply Nat.mul_pos
  · apply Nat.mul_pos
    · simp
    · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr fixedBadMask_ne_zero))
  simp

theorem child_modulus_bound (η) (χ) :
    (childCharacter η χ).modulus.absNorm≤η.modulus.absNorm*(Ideal.span {(12:O)}).absNorm := by
  simpa  using Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero η.modulus_ne_bot
          (Ideal.span_singleton_eq_bot.not.mpr (by norm_num))))) (map_dvd Ideal.absNorm (by
        apply Ideal.dvd_iff_le.mpr
        exact le_inf Ideal.mul_le_left Ideal.mul_le_right))
