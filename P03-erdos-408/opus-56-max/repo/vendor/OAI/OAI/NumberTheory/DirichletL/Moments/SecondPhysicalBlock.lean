module

public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalBlock

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondPhysicalBlock

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar CenteredMomentSecondSectorRetained CenteredMomentSecondPhysicalWindow CenteredMomentSecondWholeKernel CenteredMomentLogDyadic CenteredMomentSmooth CenteredMomentSupport CenteredMomentSectorLocalization CenteredMomentHeckeColumnWindow

local notation "O" => ActualEisensteinCubic.O

def outerScalar (C D : Ideal O) (K) (n : Fin 4→ℤ)  :=
  K/(Real.sqrt (Ideal.absNorm C)*Real.sqrt (Ideal.absNorm D)*
    Real.sqrt (dyadicScale (n 2))*Real.sqrt (dyadicScale (n 3)))

variable (η : Character) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (C D : Ideal O) (hC : Supported C) (hD : Supported D) (U : Finset (CommonIndex C D)) (R : ℝ) (rows : Finset O)

section
variable (W : 𝓢(ℝ,ℂ)) (K : ℝ) (n : Fin 4→ℤ)

def physicalBlock  :=
  let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
  ∑z∈rows,if canonicalPartition C D U (nonunitFrequencyGenerator C D U*z) then
    ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
      (if IsCoprime (I:Ideal O) J then
        idealCorrelation (C*I) (D*J)
          ((supported_mul_iff _ _).mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
          ((supported_mul_iff _ _).mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) (A*z) else 0)*
      (β (C*I)*heightCoeff η t I *star (β (D*J)*heightCoeff η t J))*
      (physicalKernel C D W K R (A*z) I J*
        (dyadicWeight (n 0) (secondEffectiveScale C D A K)*dyadicWeight (n 1) (normValue z)*
          dyadicWeight (n 2) (Ideal.absNorm (I:Ideal O))*
          dyadicWeight (n 3) (Ideal.absNorm (J:Ideal O)):ℝ)) else 0

def normalizedBlock  :=
  let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
  ∑z∈rows,retainedScalar C D U R z*
    ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
      (if IsCoprime (I:Ideal O) J then
        idealCorrelation (C*I) (D*J)
          ((supported_mul_iff _ _).mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
          ((supported_mul_iff _ _).mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) (A*z) else 0)*
      (β (C*I)*heightCoeff η t I *star (β (D*J)*heightCoeff η t J))*
      wholeKernel W (fun _=>logAnnulus)
        (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
        (Real.log (secondEffectiveScale C D A K/dyadicScale (n 0)))
        (Real.log (normValue z/dyadicScale (n 1)))
        (Real.log (Ideal.absNorm (I:Ideal O) /dyadicScale (n 2)))
        (Real.log (Ideal.absNorm (J:Ideal O) /dyadicScale (n 3)))

end

theorem physicalBlock_eq (hrows : ∀z∈rows,z≠0)
    (W) (K) (hK : 0<K) (n) :
    physicalBlock η t S β C D hC hD U R rows W K n=
      outerScalar C D K n * normalizer C D U *
        normalizedBlock η t S β C D hC hD U R rows W K n := by
  unfold physicalBlock normalizedBlock
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  simp_rw [physical_kernel_dyadic C D _ _ hC hD
    (sectorPool_supported C hC.1 S _) (sectorPool_supported D hD.1 S _)
    _ z (mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC) (nonunitFrequencyGenerator_ne_zero C D hC U)) (hrows z hz) W K R hK n]
  have hn := Complex.ofReal_ne_zero.mpr (normalizer_pos C D hC U).ne'
  simp only [outerScalar,Complex.ofReal_div,Complex.ofReal_mul,retainedScalar,canonicalPartitionScalar]
  simp only [normalizer] at hn ⊢
  by_cases hp : canonicalPartition C D U (nonunitFrequencyGenerator C D U*z)
  · simp only [hp,ite_true]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    grind
  · simp only [hp,ite_false,mul_zero,zero_mul,Finset.sum_const_zero]
