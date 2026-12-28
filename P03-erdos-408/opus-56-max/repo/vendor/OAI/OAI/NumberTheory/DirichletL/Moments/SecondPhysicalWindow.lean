module

public import OAI.NumberTheory.DirichletL.Moments.LogDyadic
public import OAI.NumberTheory.DirichletL.Moments.SecondSectorRetained

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondPhysicalWindow

open HeckeFamily CanonicalQuadraticSieve ConcreteTraceCRT CenteredMomentSecondSectorRetained CenteredMomentSecondWholeKernel CenteredMomentSectorLocalization CenteredMomentSmooth CenteredMomentLogDyadic

local notation "O" => ActualEisensteinCubic.O

theorem physical_kernel_dyadic (C D I J : Ideal O)
    (hC : Supported C) (hD : Supported D) (hI : Supported I) (hJ : Supported J)
    (A h) (hA : A≠0) (hh : h≠0) (W) (K R) (hK : 0<K)
    (n : Fin 4→ℤ) :
    physicalKernel C D W K R (A*h) I J*
      ((dyadicWeight (n 0) (secondEffectiveScale C D A K)*dyadicWeight (n 1) (normValue h)*
        dyadicWeight (n 2) (Ideal.absNorm I:ℝ)*dyadicWeight (n 3) (Ideal.absNorm J:ℝ):ℝ):ℂ)=
      (K:ℂ)/((Real.sqrt (Ideal.absNorm C:ℝ):ℂ)*(Real.sqrt (Ideal.absNorm D:ℝ):ℂ)*
        (Real.sqrt (dyadicScale (n 2)):ℂ)*(Real.sqrt (dyadicScale (n 3)):ℂ)) *
        (retainedWeight R (normValue (A*h)):ℂ)*
          wholeKernel W (fun _=>logAnnulus)
            (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
            (Real.log (secondEffectiveScale C D A K/dyadicScale (n 0)))
            (Real.log (normValue h/dyadicScale (n 1)))
            (Real.log ((Ideal.absNorm I:ℝ)/dyadicScale (n 2)))
            (Real.log ((Ideal.absNorm J:ℝ)/dyadicScale (n 3))) := by
  rw [actual_product_windows _ _ _ _ (secondEffectiveScale_pos C D hC.1 hD.1 A hA K hK)
    (normValue_pos h hh) (CenteredMomentFirstScale.norm_pos I hI.1)
    (CenteredMomentFirstScale.norm_pos J hJ.1)]
  have he := second_frequency_whole_kernel C D I J hC hD hI hJ A h hA hh K hK 1 W (fun x => OAI.SevenEighths.CenteredMomentLogDyadic.logAnnulus)
    (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 0)) (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 1)) (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 2)) (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 3)) (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _)
  have hd : ‖eisEmbedding (CompletedGauss.primaryGenerator (C*I)*
      CompletedGauss.primaryGenerator (D*J))‖^2=
      Ideal.absNorm (C*I) * Ideal.absNorm (D*J) := by
    rw [map_mul,norm_mul,mul_pow,primary_norm_sq _ ((supported_mul_iff _ _).mpr ⟨hC,hI⟩),
      primary_norm_sq _ ((supported_mul_iff _ _).mpr ⟨hD,hJ⟩)]
  rw [hd] at he
  unfold physicalKernel
  rw [hd]
  simp only [normValue_eq_embedding]
  grind
