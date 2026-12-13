module

public import OAI.NumberTheory.DirichletL.Moments.CommonSectors

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonAllocation
open scoped Classical
open CenteredMomentSupport CenteredMomentCommonSectors IdealMobiusDivisorSum

section
variable (C a : EisIdeal) (hC : C≠0) (ha : a≠0) (hCa : IsCoprime C a)
include hC ha hCa

theorem extract_coprime_product : supportExtract (C*a) (primeSupport C)=C := by
  rw [supportExtract_mul C a hC ha,
    supportExtract_of_subset C hC _ <| Finset.Subset.refl _,
    supportExtract_of_disjoint a _ (IdealCoprimeSieveOperator.primeSupport_disjoint_iff hC ha |>.mpr hCa).symm,
    mul_one]

theorem residual_coprime_product : supportResidual (C*a) (primeSupport C)=a := by
  apply mul_left_cancel₀ hC
  have he := support_reconstruct (C*a) (mul_ne_zero hC ha) <| primeSupport C
  rwa [extract_coprime_product C a hC ha hCa] at he

end

theorem tuple_products {ι : Type*} [Fintype ι] (v : ι → EisIdeal) (C a : EisIdeal)
    (hC : C≠0) (ha : a≠0) (hCa : IsCoprime C a) (hv : ∏ i,v i=C*a) :
    (∏ i,supportExtract (v i) (primeSupport C))=C ∧
      (∏ i,supportResidual (v i) (primeSupport C))=a := by
  have hi (i : ι) : v i≠0 := Finset.prod_ne_zero_iff.mp (hv.symm ▸ mul_ne_zero hC ha) i <| Finset.mem_univ _
  constructor
  · rw [← supportExtract_prod Finset.univ v fun i _ => hi i,hv]
    exact extract_coprime_product C a hC ha hCa
  · rw [← supportResidual_prod Finset.univ v fun i _ => hi i,hv]
    exact residual_coprime_product C a hC ha hCa

theorem residual_factor_coprime (C I : EisIdeal) (hC : C≠0) :
    IsCoprime C <| supportResidual I <| primeSupport C := by
  have hh := extracted_residual_coprime C I <| primeSupport C
  rwa [supportExtract_of_subset C hC _ <| Finset.Subset.refl _] at hh

end OAI.SevenEighths.CenteredMomentCommonAllocation
