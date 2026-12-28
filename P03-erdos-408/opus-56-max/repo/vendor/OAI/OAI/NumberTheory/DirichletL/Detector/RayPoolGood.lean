module

public import OAI.NumberTheory.DirichletL.Detector.RaySlots

public section

namespace OAI

open Filter

namespace SevenEighths.ProbeRaySlots

open HeckeFamily ProbePhysical PrincipalSignalComparison

theorem prime_coprime_of_norm_gt (η : Character) (P : PrimeIdeal)
    (hN : (η.modulus.absNorm:ℝ)< P.val.absNorm) : IsCoprime P.val η.modulus := by
  apply Ideal.coprime_of_no_prime_ge
  intro J hPJ hηJ hJ
  rw [←((Ideal.isPrime_of_prime P.property).isMaximal P.property.ne_zero).eq_of_le hJ.ne_top hPJ] at hηJ
  exact (not_le_of_gt hN) (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot))
        (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hηJ))))
