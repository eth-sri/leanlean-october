module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveEnergy
public import OAI.NumberTheory.DirichletL.Moments.SecondLocalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondSectorFrequency
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondSectorColumns CenteredMomentSecondSectorChildren CenteredMomentSupport
open CenteredMomentHeckeColumnWindow CenteredMomentCanonicalFirst

variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC : Supported C) (hD : Supported D)

def sectorFrequency (F : Eis→EisIdeal→EisIdeal→ℂ) (j : Eis) : ℂ :=
  ∑ I : sectorPool C hC.1 S,∑ J : sectorPool D hD.1 S,
    (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
      idealCorrelation (C*I) (D*J)
        (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
        (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) j
      else 0)*(β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*F j I J

section
variable (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
  (F : Eis→EisIdeal→EisIdeal→ℂ)
include hCD

theorem sectorFrequency_zero_of_common (j : Eis) (hj : idealCorrelation C D hC hD j=0) :
    sectorFrequency η t S β C D hC hD F j=0 := by
  simpa only [Finset.sum_singleton,one_mul,hj,zero_mul,mul_zero,Finset.sum_const_zero,
    sectorFrequency] using (sector_correlation_children η t S β C D hC hD hCD 1 {j} (fun _=>1) F)

theorem sectorFrequency_common_support (j : Eis)
    (hj : sectorFrequency η t S β C D hC hD F j≠0) : commonFrequencyGenerator C D∣j := by
  by_contra hn
  exact hj <| sectorFrequency_zero_of_common η t S β C D hC hD hCD F j
    <| idealCorrelation_zero_outside_common C D hC hD hCD j hn

theorem sectorFrequency_tsum_common :
    (∑' j : Eis,sectorFrequency η t S β C D hC hD F j)=
      ∑' w : Eis,sectorFrequency η t S β C D hC hD F (commonFrequencyGenerator C D*w) := by
  apply Eq.symm
  refine mul_right_injective₀ (commonFrequencyGenerator_ne_zero C D hC) |>.tsum_eq
    (f := sectorFrequency η t S β C D hC hD F) ?_
  intro j hj
  obtain ⟨w,hw⟩ := sectorFrequency_common_support η t S β C D hC hD hCD F j hj
  exact ⟨w,hw.symm⟩

end

theorem sectorFrequency_tsum_partition (F : Eis→EisIdeal→EisIdeal→ℂ)
    (hs : Summable fun w : Eis=>sectorFrequency η t S β C D hC hD F <| commonFrequencyGenerator C D*w) :
    (∑' w : Eis,sectorFrequency η t S β C D hC hD F (commonFrequencyGenerator C D*w))=
      ∑ U : Finset (CommonIndex C D),∑' w : Eis,if canonicalPartition C D U w then
        sectorFrequency η t S β C D hC hD F <| commonFrequencyGenerator C D*w else 0 := by
  have he (w : Eis) : sectorFrequency η t S β C D hC hD F (commonFrequencyGenerator C D*w)=
      ∑ U : Finset (CommonIndex C D),if canonicalPartition C D U w then
        sectorFrequency η t S β C D hC hD F <| commonFrequencyGenerator C D*w else 0 := by
    simp [canonicalPartition,eq_comm]
  exact Eq.trans (tsum_congr he)
    <| Summable.tsum_finsetSum fun U _=>hs.indicator {w | canonicalPartition C D U w}

theorem sectorFrequency_partition_nonunit
    (U : Finset <| CommonIndex C D) (F : Eis→EisIdeal→EisIdeal→ℂ) :
    (∑' w : Eis,if canonicalPartition C D U w then
      sectorFrequency η t S β C D hC hD F <| commonFrequencyGenerator C D*w else 0)=
      ∑' h : Eis,if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*h then
        sectorFrequency η t S β C D hC hD F
          <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h else 0 := by
  let f := fun w=>if canonicalPartition C D U w then
    sectorFrequency η t S β C D hC hD F <| commonFrequencyGenerator C D*w else 0
  have hs : Function.support f⊆Set.range (nonunitFrequencyGenerator C D U*·) := by
    intro w hw
    obtain ⟨h,hh⟩ := nonunitFrequencyGenerator_dvd C D hC U w <| by
      by_contra hn
      exact hw <| by simp only [f,ite_eq_right hn]
    exact ⟨h,hh.symm⟩
  simpa only [f,mul_assoc] using mul_right_injective₀ (nonunitFrequencyGenerator_ne_zero C D hC U) |>.tsum_eq hs |>.symm

end OAI.SevenEighths.CenteredMomentSecondSectorFrequency

namespace OAI.SevenEighths.CenteredMomentSecondSectorRetained
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondSectorColumns
open CenteredMomentSecondSectorFrequency CenteredMomentSupport CenteredMomentHeckeColumnWindow
open CenteredMomentCanonicalFirst CenteredMomentSecondWholeKernel CenteredMomentFirstLocalization
open CenteredMomentSectorLocalization CenteredMomentSourceRow

def physicalKernel (C D : EisIdeal) (W : 𝒮ℂ) (K R : ℝ)
    (j : Eis) (I J : EisIdeal) : ℂ :=
  (K:ℂ)/((Real.sqrt 𝒩 (C*I):ℂ)*(Real.sqrt 𝒩 (D*J):ℂ))*
    (retainedWeight R <| normValue j:ℂ)*
      paperRadialFourier W (K*‖eisEmbedding j‖^2/
        ‖eisEmbedding <| primaryGenerator (C*I)*primaryGenerator (D*J)‖^2)

variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC : Supported C) (hD : Supported D)
  (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) (W : 𝒮ℂ) (K R : ℝ)
  (hK : 0<K)
include hK

theorem physical_sector_summable :
    Summable <| sectorFrequency η t S β C D hC hD <| physicalKernel C D W K R := by
  unfold sectorFrequency
  apply summable_sum
  intro I hI
  apply summable_sum
  intro J hJ
  by_cases hcop : IsCoprime (I:EisIdeal) (J:EisIdeal)
  · simp only [ite_eq_left hcop]
    have hCI := supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩
    have hDJ := supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩
    have hk :=
      div_pos hK <| mul_pos (CenteredMomentFirstScale.norm_pos _ hCI.1) <| CenteredMomentFirstScale.norm_pos _ hDJ.1
    have hc (j : Eis) : ‖idealCorrelation (C*I) (D*J) hCI hDJ j‖≤
        𝒩 (C*(I:EisIdeal))*Ideal.absNorm (D*(J:EisIdeal)) := by
      simpa only [CenteredMomentSupport.idealCorrelation,primary_span_supported _ hCI,primary_span_supported _ hDJ] using (CenteredMomentTail.actualCorrelation_norm_le _ _
        (supported_span_primaryGenerator_iff _ |>.mpr hCI) (supported_span_primaryGenerator_iff _ |>.mpr hDJ) j)
    have hs := weighted_fourier_summable W _ hk
      (idealCorrelation (C*I) (D*J) hCI hDJ)
      (fun j=>(retainedWeight R <| normValue j:ℂ)) _ hc fun j=>retained_complex_norm R _
    have he (j : Eis) : K*‖eisEmbedding j‖^2/‖eisEmbedding <| primaryGenerator (C*I)*primaryGenerator (D*J)‖^2=
        K/(𝒩 (C*(I:EisIdeal))*Ideal.absNorm (D*(J:EisIdeal)))*normValue j := by
      rw [map_mul,norm_mul,mul_pow,primary_norm_sq _ hCI,primary_norm_sq _ hDJ,normValue_eq_embedding]
      ring
    convert hs.mul_left
      <| β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J)*
        ((K:ℂ)/((Real.sqrt 𝒩 (C*(I:EisIdeal)):ℂ)*(Real.sqrt 𝒩 (D*(J:EisIdeal)):ℂ))) using 1
    funext j
    dsimp only [physicalKernel]
    rw [he]
    ring
  · simp [*]

include hCD in
theorem actual_retained_sector_GV :
    (∑' j : Eis,sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) j)=
      ∑ U : Finset (CommonIndex C D),∑' h : Eis,
        if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*h then
          sectorFrequency η t S β C D hC hD (physicalKernel C D W K R)
            <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h else 0 := by
  rw [sectorFrequency_tsum_common η t S β C D hC hD hCD,
    sectorFrequency_tsum_partition η t S β C D hC hD _
    <| physical_sector_summable η t S β C D hC hD W K R hK |>.comp_injective
      <| mul_right_injective₀ <| commonFrequencyGenerator_ne_zero C D hC]
  exact Finset.sum_congr rfl fun U _=>sectorFrequency_partition_nonunit η t S β C D hC hD U _

end OAI.SevenEighths.CenteredMomentSecondSectorRetained

namespace OAI.SevenEighths.CenteredMomentSecondPhysicalWindow
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve ConcreteTraceCRT CenteredMomentSecondSectorRetained
open CenteredMomentSecondWholeKernel CenteredMomentFirstWholeKernel
open CenteredMomentSectorLocalization CenteredMomentSmooth CenteredMomentLogDyadic

variable (C D I J : EisIdeal) (hC : Supported C) (hD : Supported D) (hI : Supported I)
  (hJ : Supported J) (A h : Eis) (hA : A≠0) (hh : h≠0) (W : 𝒮ℂ) (K R : ℝ) (hK : 0<K)
include hC hD hI hJ hA hh hK

theorem physical_kernel_window (V : Fin 4→ℝ→ℂ) (K₀ H₀ A₀ B₀ : ℝ)
    (hK₀ : 0<K₀) (hH₀ : 0<H₀) (hA₀ : 0<A₀) (hB₀ : 0<B₀) :
    physicalKernel C D W K R (A*h) I J*
      windows V (secondEffectiveScale C D A K) (normValue h)
        𝒩 I 𝒩 J K₀ H₀ A₀ B₀=
      (K:ℂ)/((Real.sqrt 𝒩 C:ℂ)*(Real.sqrt 𝒩 D:ℂ)*
        (Real.sqrt A₀:ℂ)*(Real.sqrt B₀:ℂ))*
        (retainedWeight R <| normValue <| A*h:ℂ)*
          wholeKernel W V (K₀*H₀/(A₀*B₀))
            (Real.log <| secondEffectiveScale C D A K/K₀) (Real.log <| normValue h/H₀)
            (Real.log <| 𝒩 I/A₀) (Real.log <| 𝒩 J/B₀) := by
  have he := second_frequency_whole_kernel C D I J hC hD hI hJ A h hA hh K hK 1 W V
    K₀ H₀ A₀ B₀ hK₀ hH₀ hA₀ hB₀
  dsimp only at he
  simp only [mul_one,normValue_eq_embedding] at he ⊢
  have hd : ‖eisEmbedding <| CompletedGauss.primaryGenerator (C*I)*
      CompletedGauss.primaryGenerator (D*J)‖^2=
      𝒩 (C*I)*𝒩 (D*J) := by
    rw [map_mul,norm_mul,mul_pow,primary_norm_sq _ <| supported_mul_iff _ _ |>.mpr ⟨hC,hI⟩,
      primary_norm_sq _ <| supported_mul_iff _ _ |>.mpr ⟨hD,hJ⟩]
  rw [hd] at he
  unfold physicalKernel
  rw [hd]
  simp only [normValue_eq_embedding]
  grind

theorem physical_kernel_dyadic (n : Fin 4→ℤ) :
    physicalKernel C D W K R (A*h) I J*
      ((dyadicWeight (n 0) (secondEffectiveScale C D A K)*dyadicWeight (n 1) (normValue h)*
        dyadicWeight (n 2) 𝒩 I*dyadicWeight (n 3) 𝒩 J:ℝ):ℂ)=
      (K:ℂ)/((Real.sqrt 𝒩 C:ℂ)*(Real.sqrt 𝒩 D:ℂ)*
        (Real.sqrt <| dyadicScale <| n 2:ℂ)*(Real.sqrt <| dyadicScale <| n 3:ℂ))*
        (retainedWeight R <| normValue <| A*h:ℂ)*
          wholeKernel W (fun _=>logAnnulus)
            (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
            (Real.log <| secondEffectiveScale C D A K/dyadicScale (n 0))
            (Real.log <| normValue h/dyadicScale (n 1))
            (Real.log <| 𝒩 I/dyadicScale (n 2))
            (Real.log <| 𝒩 J/dyadicScale (n 3)) := by
  rw [actual_product_windows _ _ _ _ (secondEffectiveScale_pos C D hC.1 hD.1 A hA K hK)
    (normValue_pos h hh) (CenteredMomentFirstScale.norm_pos I hI.1)
    <| CenteredMomentFirstScale.norm_pos J hJ.1]
  exact physical_kernel_window C D I J hC hD hI hJ A h hA hh W K R hK _ _ _ _ _
    (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _) <| dyadicScale_pos _

end OAI.SevenEighths.CenteredMomentSecondPhysicalWindow
