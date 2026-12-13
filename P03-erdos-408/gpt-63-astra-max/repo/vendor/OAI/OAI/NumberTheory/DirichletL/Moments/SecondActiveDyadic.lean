module

public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalWindow
public import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
public import OAI.NumberTheory.DirichletL.Moments.ActiveSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondRetainedPair
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT CenteredMomentSecondSectorRetained
open CenteredMomentSupport CenteredMomentSecondWholeKernel CenteredMomentFirstLocalization
open CenteredMomentSectorLocalization CenteredMomentSecondLocalization CenteredMomentSourceRow

theorem physical_pair_summable (C D I J : EisIdeal) (hI : Supported <| C*I) (hJ : Supported <| D*J)
    (W : 𝒮ℂ) (K R : ℝ) (hK : 0<K) :
    Summable fun j : Eis=>idealCorrelation (C*I) (D*J) hI hJ j*physicalKernel C D W K R j I J := by
  have hk :=
    div_pos hK <| mul_pos (CenteredMomentFirstScale.norm_pos _ hI.1) <| CenteredMomentFirstScale.norm_pos _ hJ.1
  have hc (j : Eis) : ‖idealCorrelation (C*I) (D*J) hI hJ j‖≤
      𝒩 (C*I)*Ideal.absNorm (D*J) := by
    simpa only [idealCorrelation,primary_span_supported _ hI,primary_span_supported _ hJ] using (CenteredMomentTail.actualCorrelation_norm_le _ _
      (supported_span_primaryGenerator_iff _ |>.mpr hI) (supported_span_primaryGenerator_iff _ |>.mpr hJ) j)
  have hs := weighted_fourier_summable W _ hk (idealCorrelation (C*I) (D*J) hI hJ)
    (fun j=>(retainedWeight R <| normValue j:ℂ)) _ hc fun j=>retained_complex_norm R _
  have he (j : Eis) : K*‖eisEmbedding j‖^2/‖eisEmbedding <| primaryGenerator (C*I)*primaryGenerator (D*J)‖^2=
      K/(𝒩 (C*I)*Ideal.absNorm (D*J))*normValue j := by
    rw [map_mul,norm_mul,mul_pow,primary_norm_sq _ hI,primary_norm_sq _ hJ,normValue_eq_embedding]
    ring
  convert hs.mul_left
    <| (K:ℂ)/((Real.sqrt 𝒩 (C*I):ℂ)*(Real.sqrt 𝒩 (D*J):ℂ)) using 1
  funext j
  dsimp only [physicalKernel]
  rw [he]
  ring

theorem retainedPair_positive_frequency (I J : EisIdeal) (hI : Supported I) (hJ : Supported J)
    (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) :
    secondRetainedPair I J hI hJ W K Tsec Z ξ=
      ∑' j : Eis,idealCorrelation I J hI hJ j*physicalKernel 1 1 W K (frequencyRadius Tsec Z ξ) j I J := by
  have he := Equiv.neg Eis |>.tsum_eq fun j =>idealCorrelation I J hI hJ j*
    physicalKernel 1 1 W K (frequencyRadius Tsec Z ξ) j I J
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

end OAI.SevenEighths.CenteredMomentSecondRetainedPair

namespace OAI.SevenEighths.CenteredMomentSecondDyadicPartition
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentSecondSectorRetained CenteredMomentSecondPhysicalWindow
open CenteredMomentSecondWholeKernel CenteredMomentSectorLocalization CenteredMomentSmooth
open CenteredMomentLogDyadic CenteredMomentDyadicCount

abbrev Blocks (a b : Fin 4→ℝ) := ∀ i : Fin 4,↥(indices (a i) <| b i)

theorem dyadic_product_partition (a b q : Fin 4→ℝ)
    (ha : ∀i,0<a i) (hq : ∀i,q i∈Set.Icc (a i) (b i)) :
    (∑ n : Blocks a b,∏ i : Fin 4,dyadicWeight (n i) (q i))=1 := by
  change (∑ n : (∀ i : Fin 4,↥(indices (a i) <| b i)),∏ i : Fin 4,dyadicWeight (n i) (q i))=1
  rw [←Fintype.prod_sum fun (i : Fin 4) (n : indices (a i) (b i))=>dyadicWeight n <| q i]
  have he (i : Fin 4) : (∑ n : indices (a i) (b i),dyadicWeight n (q i))=1 := by
    rw [Finset.sum_coe_sort (indices (a i) <| b i) (dyadicWeight · <| q i)]
    exact dyadic_partition_on_interval _ _ _ (ha i) <| hq i
  simp_rw [he]
  simp

theorem physical_kernel_dyadic_partition (C D I J : EisIdeal)
    (hC : Supported C) (hD : Supported D) (hI : Supported I) (hJ : Supported J)
    (A h : Eis) (hA : A≠0) (hh : h≠0) (W : 𝒮ℂ) (K R : ℝ) (hK : 0<K)
    (a b : Fin 4→ℝ) (ha : ∀i,0<a i)
    (hband : ∀i, (![secondEffectiveScale C D A K,normValue h,
      𝒩 I,𝒩 J] : Fin 4→ℝ) i∈Set.Icc (a i) (b i)) :
    physicalKernel C D W K R (A*h) I J=
      ∑ n : Blocks a b,
        (K:ℂ)/((Real.sqrt 𝒩 C:ℂ)*(Real.sqrt 𝒩 D:ℂ)*
          (Real.sqrt <| dyadicScale <| n 2:ℂ)*(Real.sqrt <| dyadicScale <| n 3:ℂ))*
          (retainedWeight R <| normValue <| A*h:ℂ)*
            wholeKernel W (fun _=>logAnnulus)
              (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
              (Real.log <| secondEffectiveScale C D A K/dyadicScale (n 0))
              (Real.log <| normValue h/dyadicScale (n 1))
              (Real.log <| 𝒩 I/dyadicScale (n 2))
              (Real.log <| 𝒩 J/dyadicScale (n 3)) := by
  let q := ![secondEffectiveScale C D A K,normValue h,
    𝒩 I,𝒩 J]
  calc
    _ = ∑ n : Blocks a b,physicalKernel C D W K R (A*h) I J*
        ((∏i : Fin 4,dyadicWeight (n i) (q i):ℝ):ℂ) :=
      Eq.trans (mul_one _).symm <| by
      rw [←Finset.mul_sum,←Complex.ofReal_sum,dyadic_product_partition a b q ha hband,Complex.ofReal_one]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Fin.prod_univ_four]
      exact physical_kernel_dyadic C D I J hC hD hI hJ A h hA hh W K R hK fun i=>n i

end OAI.SevenEighths.CenteredMomentSecondDyadicPartition

namespace OAI.SevenEighths.CenteredMomentSecondSourceRetained
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentSecondLocalization
open CenteredMomentSecondSourceEnergy CenteredMomentFirstSectors CenteredMomentSecondSectorColumns
open CenteredMomentHeckeColumnWindow CenteredMomentSecondSectorRetained
open CenteredMomentSecondRetainedPair CenteredMomentSupport CenteredMomentSectorLocalization

section
variable (I J : EisIdeal)

def retainedKernel (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) : ℂ :=
  if hI : Supported I then if hJ : Supported J then secondRetainedPair I J hI hJ W K Tsec Z ξ else 0 else 0

theorem retainedKernel_eq (hI : Supported I) (hJ : Supported J)
    (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) :
    retainedKernel I J W K Tsec Z ξ=secondRetainedPair I J hI hJ W K Tsec Z ξ := by
  simp only [retainedKernel,dite_eq_left hI,dite_eq_left hJ]

end

section
variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC : C≠0) (hD : D≠0) (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
  (W : 𝒮ℂ) (K Tsec Z ξ : ℝ)

theorem retainedEnergy_common_sectors :
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑ p∈commonLabels (supportedColumns S) <| supportedColumns S,
        ∑ q∈pairSector p.1 p.2 (supportedColumns S) <| supportedColumns S,
          β q.1*heightCoeff η t q.1*star (β q.2*heightCoeff η t q.2)*
            retainedKernel q.1 q.2 W K Tsec Z ξ := by
  let F := fun I J : EisIdeal=>β I*heightCoeff η t I*star (β J*heightCoeff η t J)*
    retainedKernel I J W K Tsec Z ξ
  have he : secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑ I : supportedColumns S,∑ J : supportedColumns S,F I J := by
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    dsimp only [F]
    rw [retainedKernel_eq I J (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2]
  rw [he]
  have hj (I : EisIdeal) : (∑ J : supportedColumns S,F I J)=∑ J∈supportedColumns S,F I J :=
    Finset.sum_coe_sort _ _
  simp_rw [hj]
  rw [Finset.sum_coe_sort (supportedColumns S) (∑ J∈supportedColumns S,F · J)]
  exact sum_common_sectors _ _ F

include hCD in
theorem retained_sector_independent :
    (∑ q∈pairSector C D (supportedColumns S) <| supportedColumns S,
      β q.1*heightCoeff η t q.1*star (β q.2*heightCoeff η t q.2)*
        retainedKernel q.1 q.2 W K Tsec Z ξ)=
      heightCoeff η t C*star (heightCoeff η t D)*
        ∑ I : sectorPool C hC S,∑ J : sectorPool D hD S,
          if IsCoprime (I:EisIdeal) (J:EisIdeal) then
            β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J)*
              retainedKernel (C*I) (D*J) W K Tsec Z ξ else 0 := by
  rw [←independent_sector_pools C D hC hD hCD S
    fun I J=>β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J)*
      retainedKernel (C*I) (D*J) W K Tsec Z ξ,
    pairSector_double_sum C D hC hD hCD _ _
    (fun I hI=>Finset.mem_filter.mp hI |>.2.1) (fun I hI=>Finset.mem_filter.mp hI |>.2.1)
    fun I J=>β I*heightCoeff η t I*star (β J*heightCoeff η t J)*
      retainedKernel I J W K Tsec Z ξ,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs <;> simp only [heightCoeff_mul,star_mul,mul_zero]
  ring

end

theorem retainedKernel_physical (C D I J : EisIdeal) (hI : Supported <| C*I) (hJ : Supported <| D*J)
    (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) :
    retainedKernel (C*I) (D*J) W K Tsec Z ξ=
      ∑' j : Eis,idealCorrelation (C*I) (D*J) hI hJ j*
        physicalKernel C D W K (frequencyRadius Tsec Z ξ) j I J := by
  rw [retainedKernel_eq _ _ hI hJ,retainedPair_positive_frequency]
  simp only [physicalKernel,one_mul]

end OAI.SevenEighths.CenteredMomentSecondSourceRetained

namespace OAI.SevenEighths.CenteredMomentSecondSourceFrequency
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentSecondSourceRetained
open CenteredMomentFirstSectors CenteredMomentSecondSectorColumns CenteredMomentHeckeColumnWindow
open CenteredMomentSecondSectorRetained CenteredMomentSecondRetainedPair
open CenteredMomentSecondSectorFrequency CenteredMomentSupport CenteredMomentSectorLocalization
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency
open CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst

variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC : Supported C) (hD : Supported D)
  (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) (W : 𝒮ℂ)
  (K Tsec Z ξ : ℝ) (hK : 0<K)
include hCD hK

theorem retained_sector_eq_physical :
    (∑ q∈pairSector C D (supportedColumns S) <| supportedColumns S,
      β q.1*heightCoeff η t q.1*star (β q.2*heightCoeff η t q.2)*
        retainedKernel q.1 q.2 W K Tsec Z ξ)=
      heightCoeff η t C*star (heightCoeff η t D)*
        ∑' j : Eis,sectorFrequency η t S β C D hC hD
          (physicalKernel C D W K <| frequencyRadius Tsec Z ξ) j := by
  rw [retained_sector_independent η t S β C D hC.1 hD.1 hCD]
  congr 1
  let c := fun I : sectorPool C hC.1 S=>β (C*I)*heightCoeff η t I
  let d := fun J : sectorPool D hD.1 S=>β (D*J)*heightCoeff η t J
  have hci (I : sectorPool C hC.1 S) : Supported <| C*(I:EisIdeal) :=
    supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩
  have hdj (J : sectorPool D hD.1 S) : Supported <| D*(J:EisIdeal) :=
    supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩
  let f := fun (I : sectorPool C hC.1 S) (J : sectorPool D hD.1 S) (j : Eis)=>
    if IsCoprime (I:EisIdeal) (J:EisIdeal) then
      c I*star (d J)*(idealCorrelation (C*I) (D*J) (hci I) (hdj J) j*
        physicalKernel C D W K (frequencyRadius Tsec Z ξ) j I J) else 0
  have hs (I : sectorPool C hC.1 S) (J : sectorPool D hD.1 S) : Summable <| f I J := by
    by_cases hc : IsCoprime (I:EisIdeal) (J:EisIdeal)
    · simpa only [f,ite_eq_left hc] using physical_pair_summable C D I J (hci I) (hdj J)
        W K (frequencyRadius Tsec Z ξ) hK |>.mul_left <| c I*star (d J)
    · simp only [f,ite_eq_right hc];exact summable_zero
  have hp (I : sectorPool C hC.1 S) (J : sectorPool D hD.1 S) :
      (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
        β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J)*
          retainedKernel (C*I) (D*J) W K Tsec Z ξ else 0)=∑' j : Eis,f I J j := by
    by_cases hc : IsCoprime (I:EisIdeal) (J:EisIdeal)
    · simp only [f,ite_eq_left hc]
      rw [retainedKernel_physical C D I J (hci I) <| hdj J,tsum_mul_left]
    · simp only [f,ite_eq_right hc,tsum_zero]
  have hf (j : Eis) : sectorFrequency η t S β C D hC hD
      (physicalKernel C D W K <| frequencyRadius Tsec Z ξ) j=
      ∑ I : sectorPool C hC.1 S,∑ J : sectorPool D hD.1 S,f I J j := by
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    dsimp only [f,c,d]
    split_ifs <;> ring
  simp_rw [hp]
  rw [tsum_congr hf, Summable.tsum_finsetSum fun I _=>summable_sum fun J _=>hs I J]
  exact Finset.sum_congr rfl fun I _=>Summable.tsum_finsetSum (fun J _=>hs I J) |>.symm

theorem original_retained_sector_GV :
    (∑ q∈pairSector C D (supportedColumns S) <| supportedColumns S,
      β q.1*heightCoeff η t q.1*star (β q.2*heightCoeff η t q.2)*
        retainedKernel q.1 q.2 W K Tsec Z ξ)=
      heightCoeff η t C*star (heightCoeff η t D)*
        ∑ U : Finset (CommonIndex C D),∑' h : Eis,
          if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*h then
            sectorFrequency η t S β C D hC hD
              (physicalKernel C D W K <| frequencyRadius Tsec Z ξ)
              <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*h else 0 := by
  rw [retained_sector_eq_physical η t S β C D hC hD hCD W K Tsec Z ξ hK,
    actual_retained_sector_GV η t S β C D hC hD hCD W K (frequencyRadius Tsec Z ξ) hK]

end OAI.SevenEighths.CenteredMomentSecondSourceFrequency

namespace OAI.SevenEighths.CenteredMomentSecondRetainedRows
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSecondSectorFrequency
open CenteredMomentSecondSectorRetained CenteredMomentSectorLocalization
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency
open CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst

def retainedRows (R : ℝ) (A : Eis) : Finset Eis := rowNormDisk <| Nat.ceil <| 4*R/normValue A

theorem retained_mem_rows (R : ℝ) (A h : Eis) (hA : A≠0)
    (hh : retainedWeight R (normValue <| A*h)≠0) : h∈retainedRows R A := by
  have he := retainedWeight_enclosure R _ hh
  have hAh : A*h≠0 := by
    intro hz
    have hn : normValue (A*h)=0 := by simp [hz,normValue]
    linarith [he.1]
  have hh0 := right_ne_zero_of_mul hAh
  apply mem_rowNormDisk.mpr
  constructor
  · have hn := normValue_pos h hh0
    unfold normValue at hn
    exact_mod_cast hn
  · have hbound : normValue h≤4*R/normValue A := by
      apply le_div_iff₀ (normValue_pos A hA) |>.mpr
      simpa only [normValue_mul,mul_comm] using he.2
    have hb := hbound.trans <| Nat.le_ceil <| 4*R/normValue A
    unfold normValue at hb
    exact_mod_cast hb

variable (η : Character) (t : ℝ) (S : EisIdeals) (β : EisIdeal→ℂ) (C D : EisIdeal)
  (hC : Supported C) (hD : Supported D)

section
variable (W : 𝒮ℂ) (K R : ℝ)

theorem physical_sector_zero_of_weight (j : Eis)
    (hj : retainedWeight R (normValue j)=0) :
    sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) j=0 := by
  simp only [sectorFrequency,physicalKernel,hj,Complex.ofReal_zero,mul_zero,zero_mul,Finset.sum_const_zero]

theorem physical_partition_finite_rows (A : Eis) (hA : A≠0) (part : Eis→Prop) :
    (∑' h : Eis,if part h then
      sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) <| A*h else 0)=
      ∑ h∈retainedRows R A,if part h then
        sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) <| A*h else 0 := by
  apply tsum_eq_sum
  intro h hh
  by_cases hp : part h
  · rw [ite_eq_left hp]
    apply physical_sector_zero_of_weight η t S β C D hC hD W K R <| A*h
    by_contra hn
    exact hh <| retained_mem_rows R A h hA hn
  · rw [ite_eq_right hp]

end

theorem actual_GV_finite_rows
    (U : Finset <| CommonIndex C D) (W : 𝒮ℂ) (K R : ℝ) :
    let A := commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
    (∑' h : Eis,if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*h then
      sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) <| A*h else 0)=
      ∑ h∈retainedRows R A,if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*h then
        sectorFrequency η t S β C D hC hD (physicalKernel C D W K R) <| A*h else 0 := by
  exact physical_partition_finite_rows η t S β C D hC hD W K R _
    (mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC)
      <| nonunitFrequencyGenerator_ne_zero C D hC U) _

end OAI.SevenEighths.CenteredMomentSecondRetainedRows

namespace OAI.SevenEighths.CenteredMomentSecondActiveDyadic
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondSectorRetained
open CenteredMomentSecondSectorColumns CenteredMomentSectorLocalization
open CenteredMomentSecondDyadicPartition CenteredMomentSecondWholeKernel CenteredMomentLogDyadic
open CenteredMomentSmooth CenteredMomentActiveSource

section
variable (C D : EisIdeal) (A : Eis)

def sourceLower (K : ℝ) : Fin 4→ℝ :=
  ![secondEffectiveScale C D A K,1,1,1]

def sourceUpper (K R H : ℝ) : Fin 4→ℝ :=
  ![secondEffectiveScale C D A K,max 1 (4*R/normValue A),
    max 1 (H/𝒩 C),max 1 (H/𝒩 D)]

def dyadicKernel (W : 𝒮ℂ) (K R : ℝ)
    (n : Fin 4→ℤ) (h : Eis) (I J : EisIdeal) : ℂ :=
  (K:ℂ)/((Real.sqrt 𝒩 C:ℂ)*(Real.sqrt 𝒩 D:ℂ)*
    (Real.sqrt <| dyadicScale <| n 2:ℂ)*(Real.sqrt <| dyadicScale <| n 3:ℂ))*
    (retainedWeight R <| normValue <| A*h:ℂ)*
      wholeKernel W (fun _=>logAnnulus)
        (dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))
        (Real.log <| secondEffectiveScale C D A K/dyadicScale (n 0))
        (Real.log <| normValue h/dyadicScale (n 1))
        (Real.log <| 𝒩 I/dyadicScale (n 2))
        (Real.log <| 𝒩 J/dyadicScale (n 3))

end

theorem active_sector_norm (S : EisIdeals) (β : EisIdeal→ℂ)
    (H : ℝ) (hH : ∀I∈S,β I≠0 → 𝒩 I≤H)
    (C : EisIdeal) (hC : C≠0) (I : sectorPool C hC <| activeSource S β) :
    𝒩 (I:EisIdeal)∈Set.Icc 1 (max 1 <| H/𝒩 C) := by
  have hh := residualPool_data S β H hH C hC I (Finset.mem_filter.mp I.property).1
  grind

theorem sourceLower_pos (C D : EisIdeal) (hC : C≠0) (hD : D≠0)
    (A : Eis) (hA : A≠0) (K : ℝ) (hK : 0<K) : ∀i,0<sourceLower C D A K i := by
  intro i
  fin_cases i
  · apply secondEffectiveScale_pos <;> assumption
  all_goals norm_num [sourceLower]

theorem active_physical_kernel_partition (_η : Character)
    (S : EisIdeals) (β : EisIdeal→ℂ) (H : ℝ)
    (hH : ∀I∈S,β I≠0 → 𝒩 I≤H)
    (C D : EisIdeal) (hC : Supported C) (hD : Supported D)
    (I : sectorPool C hC.1 <| activeSource S β) (J : sectorPool D hD.1 <| activeSource S β)
    (A h : Eis) (hA : A≠0) (W : 𝒮ℂ) (K R : ℝ) (hK : 0<K) :
    physicalKernel C D W K R (A*h) I J=
      ∑ n : Blocks (sourceLower C D A K) (sourceUpper C D A K R H),
        dyadicKernel C D A W K R (fun i=>n i) h I J := by
  by_cases hw : retainedWeight R (normValue <| A*h)=0
  · simp only [physicalKernel,dyadicKernel,hw,Complex.ofReal_zero,mul_zero,zero_mul,Finset.sum_const_zero]
  have he := retainedWeight_enclosure R _ hw
  have hh : h≠0 := by
    intro hz
    subst h
    simp [normValue] at he
  have hrow : normValue h≤4*R/normValue A := by
    apply le_div_iff₀ (normValue_pos A hA) |>.mpr
    simpa only [normValue_mul,mul_comm] using he.2
  have hb : ∀i, (![secondEffectiveScale C D A K,normValue h,
      𝒩 (I:EisIdeal),𝒩 (J:EisIdeal)] : Fin 4→ℝ) i∈
        Set.Icc (sourceLower C D A K i) (sourceUpper C D A K R H i) := by
    intro i
    fin_cases i
    · exact ⟨le_rfl,le_rfl⟩
    · exact ⟨normValue_ge_one h hh,hrow.trans <| le_max_right _ _⟩
    · apply active_sector_norm <;> assumption
    · apply active_sector_norm <;> assumption
  exact physical_kernel_dyadic_partition C D I J hC hD
    (sectorPool_supported C hC.1 _ I) (sectorPool_supported D hD.1 _ J)
    A h hA hh W K R hK _ _ (sourceLower_pos C D hC.1 hD.1 A hA K hK) hb

end OAI.SevenEighths.CenteredMomentSecondActiveDyadic
