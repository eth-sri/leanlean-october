module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstSectors

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstEnergy
open scoped Classical SchwartzMap
open CenteredMomentCanonicalFirst CenteredMomentSourceRow CenteredMomentRowNorm
open CenteredMomentHeckeExpansion HeckeFamily ConcretePrimeRowBridge

theorem finiteHeckeEnergy_reduced_poisson (η : Character) (m A : Eis) (t : ℝ)
    (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m)
    (S : EisIdeals) (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    finiteHeckeEnergy η m A t S c W K =
      ∑ I : supportedColumns S,∑ J : supportedColumns S,
        c I*rowWeight η m A 1 t I*star (c J*rowWeight η m A 1 t J)*
          reducedFirstSum I J (Finset.mem_filter.mp I.property).2
            (Finset.mem_filter.mp J.property).2 W K := by
  rw [finiteHeckeEnergy_eq η m A t hmLam hm2 S c W K,
    rowEnergy_expand Finset.univ (sourceGenerator S)
      (fun I => c I*rowWeight η m A 1 t I)
      (sourceGenerator_supported S) W K hK]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  rw [sourceGenerator,sourceGenerator,
    primary_span_supported I (Finset.mem_filter.mp I.property).2,
    primary_span_supported J (Finset.mem_filter.mp J.property).2,
    canonical_pair_reduced_poisson]
  exact hK

end OAI.SevenEighths.CenteredMomentFirstEnergy

namespace OAI.SevenEighths.CenteredMomentFirstSectorEnergy
open scoped Classical
open ActualEisensteinCubic CenteredMomentCommonSectors CenteredMomentCompleteCommon
open IdealMobiusDivisorSum

theorem fixed_common_parts (C D : EisIdeal) (hC : C≠0) (hD : D≠0)
    (hCD : primeSupport C=primeSupport D) : commonPart C D=C ∧ commonPart D C=D := by
  simpa using reconstructed_commonParts C D 1 1 hC hD one_ne_zero one_ne_zero
    hCD isCoprime_one_right isCoprime_one_right isCoprime_one_left

end OAI.SevenEighths.CenteredMomentFirstSectorEnergy
