module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger
public import OAI.NumberTheory.DirichletL.Moments.SecondSectorChildren

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondSectorFrequency

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency CenteredMomentSecondSectorColumns CenteredMomentSecondSectorChildren CenteredMomentSupport CenteredMomentHeckeColumnWindow

local notation "O" => ActualEisensteinCubic.O

variable (η : Character) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (C D : Ideal O) (hC : Supported C) (hD : Supported D)

def sectorFrequency
    (F : O→Ideal O→Ideal O→ℂ) (j)  :=
  ∑ I : sectorPool C hC.1 S,∑ J : sectorPool D hD.1 S,
    (if IsCoprime (I:Ideal O) J then
      idealCorrelation (C*I) (D*J)
        ((supported_mul_iff _ _).mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
        ((supported_mul_iff _ _).mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) j
      else 0)*(β (C*I)*heightCoeff η t I *star (β (D*J)*heightCoeff η t J))*F j I J

variable (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) (F : O→Ideal O→Ideal O→ℂ)
include hCD

theorem sectorFrequency_zero_of_common (j) (hj : idealCorrelation C D hC hD j=0) :
    sectorFrequency η t S β C D hC hD F j=0 := by
  have he := sector_correlation_children η t S β C D hC hD hCD 1 {j} (fun _=>1) F
  simpa only [Finset.sum_singleton,one_mul,hj,zero_mul,mul_zero,Finset.sum_const_zero,
    sectorFrequency] using he

theorem sectorFrequency_tsum_common :
    ∑' j : O,sectorFrequency η t S β C D hC hD F j =
      ∑' w : O,sectorFrequency η t S β C D hC hD F (commonFrequencyGenerator C D*w) := by
  apply Eq.symm
  refine (mul_right_injective₀ (commonFrequencyGenerator_ne_zero C D hC)).tsum_eq
    (f := sectorFrequency η t S β C D hC hD F) ?_
  intro j hj
  obtain ⟨w,hw⟩ := show commonFrequencyGenerator C D∣j by
      by_contra hn
      exact hj (sectorFrequency_zero_of_common η t S β C D hC hD hCD F j
        (idealCorrelation_zero_outside_common C D hC hD hCD j hn))
  grind
