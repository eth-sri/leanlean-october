module

public import OAI.NumberTheory.DirichletL.Moments.SecondSectorRetained

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondRetainedPair

open CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT CenteredMomentSecondSectorRetained CenteredMomentSupport CenteredMomentSecondWholeKernel CenteredMomentFirstLocalization CenteredMomentSectorLocalization CenteredMomentSecondLocalization CenteredMomentSourceRow

local notation "O" => ActualEisensteinCubic.O

theorem physical_pair_summable (C D I J : Ideal O) (hI : Supported (C*I)) (hJ : Supported (D*J))
    (W) (K R) (hK : 0<K) :
    Summable (fun j : O=>idealCorrelation (C*I) (D*J) hI hJ j*physicalKernel C D W K R j I J) := by
  have hk : 0<K/((Ideal.absNorm (C*I):ℝ)*Ideal.absNorm (D*J)) :=
    div_pos hK (mul_pos (CenteredMomentFirstScale.norm_pos _ hI.1) (CenteredMomentFirstScale.norm_pos _ hJ.1))
  have hc (j : O) : ‖idealCorrelation (C*I) (D*J) hI hJ j‖≤
      (Ideal.absNorm (C*I):ℝ)*Ideal.absNorm (D*J) := by
    have hh := CenteredMomentTail.actualCorrelation_norm_le _ _
      ((supported_span_primaryGenerator_iff _).mpr hI) ((supported_span_primaryGenerator_iff _).mpr hJ) j
    simpa only [idealCorrelation,primary_span_supported _ hI,primary_span_supported _ hJ] using hh
  have hs := weighted_fourier_summable W _ hk (idealCorrelation (C*I) (D*J) hI hJ)
    (fun j=>(retainedWeight R (normValue j))) _ hc (fun j=>retained_complex_norm R _)
  have he (j : O) : K*‖eisEmbedding j‖^2/‖eisEmbedding (primaryGenerator (C*I)*primaryGenerator (D*J))‖^2=
      K/(Ideal.absNorm (C*I) *Ideal.absNorm (D*J)) *normValue j := by
    rw [map_mul,norm_mul,mul_pow,primary_norm_sq _ hI,primary_norm_sq _ hJ,normValue_eq_embedding]
    ring
  convert hs.mul_left
    (K/((Real.sqrt (Ideal.absNorm (C*I)):ℂ)* Real.sqrt (Ideal.absNorm (D*J)))) using 1
  funext j
  dsimp only [physicalKernel]
  grind

theorem retainedPair_positive_frequency (I J : Ideal O) (hI : Supported I) (hJ : Supported J)
    (W) (K Tsec Z ξ) :
    secondRetainedPair I J hI hJ W K Tsec Z ξ=
      ∑' j : O,idealCorrelation I J hI hJ j*physicalKernel 1 1 W K (frequencyRadius Tsec Z ξ) j I J := by
  have he := (Equiv.neg O).tsum_eq (fun j=>idealCorrelation I J hI hJ j*
    physicalKernel 1 1 W K (frequencyRadius Tsec Z ξ) j I J)
  simp only [Equiv.neg_apply,physicalKernel,one_mul,map_neg,norm_neg,
    normValue_eq_embedding] at he
  simp only [physicalKernel,one_mul,normValue_eq_embedding]
  rw [←he]
  unfold secondRetainedPair
  rw [←tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [idealCorrelation,normValue_eq_embedding]
  ring
