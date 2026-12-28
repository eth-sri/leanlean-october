module

public import OAI.NumberTheory.DirichletL.Moments.CommonSectors
public import OAI.NumberTheory.DirichletL.Moments.HeckeExpansion

public section

namespace OAI.SevenEighths.CenteredMomentCommonAllocation

open CenteredMomentSupport CenteredMomentCommonSectors IdealMobiusDivisorSum

local notation "O" => ActualEisensteinCubic.O

theorem extract_coprime_product (C a) (hC : C≠0) (ha : a≠0)
    (hCa : IsCoprime C a) : supportExtract (C*a) (primeSupport C)=C := by
  rw [supportExtract_mul C a hC ha,
    supportExtract_of_subset C hC _ (Finset.Subset.refl _),
    supportExtract_of_disjoint a _ ((IdealCoprimeSieveOperator.primeSupport_disjoint_iff hC ha).mpr hCa).symm,
    mul_one]
