module

public import OAI.NumberTheory.DirichletL.Moments.FirstDiscardedEnergy
public import OAI.NumberTheory.DirichletL.Moments.SourceRow

public section

namespace OAI.SevenEighths.CenteredMomentFirstTailAggregate

open HeckeFamily CanonicalRowCompletion CenteredMomentFirstScale CenteredMomentHeckeExpansion CenteredMomentTwist

local notation "O" => ActualEisensteinCubic.O

theorem rowWeight_norm_le_one (η) (m A z) (t)
    (I) (hI : I≠0) : ‖rowWeight η m A z t I‖≤1 := by
  have hp := norm_real_imaginary_power (Ideal.absNorm I) t (norm_pos I hI)
  norm_cast at hp
  change ‖ idealCoeff η I*idealRowHom (m^6*(A*z)) I * Ideal.absNorm I ^(Complex.I*t)‖≤1
  rw [norm_mul,norm_mul,hp,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (idealCoeff_norm_le_one η I)).trans (idealRowHom_norm _ _)
