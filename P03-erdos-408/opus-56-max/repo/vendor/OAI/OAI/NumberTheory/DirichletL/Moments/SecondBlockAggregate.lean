module

public import OAI.NumberTheory.DirichletL.Moments.SecondRetainedAggregate
public import OAI.NumberTheory.DirichletL.Moments.SecondRetainedRows
public import OAI.NumberTheory.DirichletL.Moments.SecondActiveDyadic
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalBlock
public import OAI.NumberTheory.DirichletL.Moments.ActiveSource

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondBlockAggregate

open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentCanonicalFirst CenteredMomentSecondSectorFrequency CenteredMomentSecondSectorRetained CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit CenteredMomentSectorLocalization CenteredMomentActiveSource CenteredMomentSecondRetainedRows CenteredMomentSecondActiveDyadic CenteredMomentSecondDyadicPartition CenteredMomentSecondPhysicalWindow CenteredMomentSecondPhysicalBlock CenteredMomentSecondWholeKernel

local notation "O" => ActualEisensteinCubic.O

abbrev ActiveLabel (S) (β) :=
  ↥(commonLabels (supportedColumns (activeSource S β)) (supportedColumns (activeSource S β)))

abbrev SourceBlocks (C D) (U) (K R H) :=
  Blocks (sourceLower C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K)
    (sourceUpper C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K R H)

theorem sector_finite_blocks (η) (t)
    (S) (β) (H : ℝ)
    (hH : ∀I∈S,β I≠0 → (Ideal.absNorm I:ℝ)≤H)
    (C D : Ideal O) (hC : Supported C) (hD : Supported D)
    (U) (W) (K R) (hK : 0<K) :
    let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
    (∑h∈retainedRows R A,if canonicalPartition C D U (nonunitFrequencyGenerator C D U*h) then
      sectorFrequency η t (activeSource S β) β C D hC hD (physicalKernel C D W K R) (A*h) else 0)=
      ∑n : SourceBlocks C D U K R H,
        physicalBlock η t (activeSource S β) β C D hC hD U R (retainedRows R A) W K
          (fun i=>(n i:ℤ)) := by
  dsimp only
  have hA : commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U≠0 :=
    mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC)
      (nonunitFrequencyGenerator_ne_zero C D hC U)
  unfold physicalBlock
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hp : canonicalPartition C D U (nonunitFrequencyGenerator C D U*h)
  · simp only [hp,ite_true]
    unfold sectorFrequency
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hI
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J hJ
    conv_lhs => rw [show physicalKernel C D W K R (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U *h) I J= ∑ n : Blocks (sourceLower C D (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) K) (sourceUpper C D (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) K R H), physicalKernel C D W K R (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U *h) I J* ((dyadicWeight (n 0) (secondEffectiveScale C D (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) K)*dyadicWeight (n 1) (normValue h)* dyadicWeight (n 2) (Ideal.absNorm (I:Ideal O):ℝ)* dyadicWeight (n 3) (Ideal.absNorm (J:Ideal O):ℝ):ℝ):ℂ) by
        have hh := (show h≠0 by
            have hp := (mem_rowNormDisk.mp hh).1
            intro h
            simp [h] at hp)
        refine (show physicalKernel C D W K R (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U *h) I J= ∑ n : Blocks (sourceLower C D (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) K) (sourceUpper C D (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) K R H), dyadicKernel C D (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) W K R (fun i=>n i) h I J by
            by_cases hw : retainedWeight R (normValue (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U *h))=0
            · simp only [physicalKernel,dyadicKernel,hw,Complex.ofReal_zero,mul_zero,zero_mul,Finset.sum_const_zero]
            have he := retainedWeight_enclosure R _ hw
            have hh : h≠0 := by
              intro hz
              subst h
              simp [normValue] at he
            exact physical_kernel_dyadic_partition C D I J hC hD
              (sectorPool_supported C hC.1 _ I) (sectorPool_supported D hD.1 _ J)
              (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) h hA hh W K R hK _ _ (sourceLower_pos C D hC.1 hD.1 (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) hA K hK) (by
                  intro i
                  fin_cases i
                  · exact ⟨le_rfl,le_rfl⟩
                  · exact ⟨normValue_ge_one h hh,(show normValue h≤4*R/normValue (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) by
                      apply (le_div_iff₀ (normValue_pos (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) hA)).mpr
                      simpa only [normValue_mul,mul_comm] using he.2).trans (le_max_right _ _)⟩
                  · exact active_sector_norm S β H hH C hC.1 I
                  · exact active_sector_norm S β H hH D hD.1 J)).trans ?_
        apply Finset.sum_congr rfl
        intro n hn
        exact (physical_kernel_dyadic C D I J hC hD
          (sectorPool_supported C hC.1 _ I) (sectorPool_supported D hD.1 _ J)
          (OAI.SevenEighths.CenteredMomentSecondCanonical.commonFrequencyGenerator C D * OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitFrequencyGenerator C D U) h hA hh W K R hK (fun i=>n i)).symm,Finset.mul_sum]
  · simp only [hp,ite_false,Finset.sum_const_zero]
