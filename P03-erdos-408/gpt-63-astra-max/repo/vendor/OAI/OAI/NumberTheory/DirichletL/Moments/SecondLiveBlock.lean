module

public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalBudget
public import OAI.NumberTheory.DirichletL.Moments.SecondActiveDyadic
public import OAI.NumberTheory.DirichletL.Moments.SecondBlockSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondActualWidth
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalLedger CenteredMomentSectorLocalization
open CenteredMomentDescentLedger CenteredMomentPartitionNorm

theorem actual_common_log_ge_unit (C D : EisIdeal) (hC : Supported C)
    (U : Finset <| CommonIndex C D) (Z : ℝ) (hZ : 1<Z) :
    Real.logb Z 𝒩 (∏P∈U,P.val)≤Real.logb Z (normValue <| commonFrequencyGenerator C D) := by
  have hh:=common_log_ge_unit (commonPrime C D) (commonPrime_supported C D hC)
    (leftExponent C D) (rightExponent C D) (leftExponent_pos C D) (rightExponent_pos C D) U Z hZ
  rw [←commonFrequencyGenerator_span C D hC] at hh
  simpa only [unitIdeal,commonPrime_span C D hC,normValue] using hh

end OAI.SevenEighths.CenteredMomentSecondActualWidth

namespace OAI.SevenEighths.CenteredMomentSecondRetainedWidth
open scoped Classical Topology
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondRadicalBudget CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondHeightFamily CenteredMomentChildRows
open CenteredMomentCanonicalFirst CenteredMomentSupport CenteredMomentHeckeColumnWindow
open CenteredMomentSectorLocalization RayFourExpansion

theorem retained_geometry (R : ℝ) (G V z : Eis)
    (hne : retainedWeight R (normValue <| G*V*z)≠0) :
    0<R ∧ G≠0 ∧ V≠0 ∧ z≠0 ∧ 1≤normValue z ∧
      normValue z≤4*R/(normValue G*normValue V) ∧
      1≤4*R/(normValue G*normValue V) := by
  obtain ⟨hGV,hz⟩:=retained_product_ne_zero R (G*V) z hne
  have hg:=left_ne_zero_of_mul hGV
  have hv:=right_ne_zero_of_mul hGV
  have hrow:=retained_norm_enclosure R (G*V) z hGV hne
  rw [normValue_mul] at hrow
  have hn:=normValue_ge_one z hz
  have hr:=retainedWeight_enclosure R _ hne
  refine ⟨by linarith,hg,hv,hz,hn,hrow,hn.trans hrow⟩

section
variable (η τ : Character) (G V z : Eis) (U : EisIdeal) (hU : U≠0)
  (hN : τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor*U.absNorm*
    ⟮V⟯.absNorm)
  (R Z : ℝ) (hZ : 1<Z) (hne : retainedWeight R (normValue <| G*V*z)≠0)
include hU hN hZ hne

theorem retained_log_budget :
    Real.logb Z (max 1 <| 4*R/(normValue G*normValue V))+
      Real.logb Z (τ.modulus.absNorm:ℝ)≤
      Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-Real.logb Z (normValue G)+
        Real.logb Z 𝒩 U+Real.logb Z (4*(fixedFactor:ℝ)) := by
  obtain ⟨hR,hG,hV,_,_,_,hmax⟩:=retained_geometry R G V z hne
  have hg:=normValue_pos G hG
  have hv:=normValue_pos V hV
  have hF : (fixedFactor:ℝ)≠0:=by exact_mod_cast fixedFactor_pos.ne'
  have hc:=conductor_log_bound η τ U ⟮V⟯ hU
    (Ideal.span_singleton_eq_bot.not.mpr hV) hN Z hZ
  change Real.logb Z (τ.modulus.absNorm:ℝ)≤Real.logb Z (η.modulus.absNorm:ℝ)+
    Real.logb Z (fixedFactor:ℝ)+Real.logb Z 𝒩 U+Real.logb Z (normValue V) at hc
  rw [max_eq_right hmax,Real.logb_div (mul_ne_zero (by norm_num) hR.ne')
    <| mul_ne_zero hg.ne' hv.ne',Real.logb_mul (by norm_num : (4:ℝ)≠0) hR.ne',
    Real.logb_mul hg.ne' hv.ne',Real.logb_mul (by norm_num : (4:ℝ)≠0) hF]
  linarith

theorem retained_row_log_budget :
    Real.logb Z (normValue z)+Real.logb Z (τ.modulus.absNorm:ℝ)≤
      Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-Real.logb Z (normValue G)+
        Real.logb Z 𝒩 U+Real.logb Z (4*(fixedFactor:ℝ)) := by
  obtain ⟨_,_,_,hz,_,hn,_⟩:=retained_geometry R G V z hne
  have hh:=Real.logb_le_logb_of_le hZ (normValue_pos z hz) <| hn.trans <| le_max_right 1 _
  have hb:=retained_log_budget η τ G V z U hU hN R Z hZ hne
  linarith

end

theorem exists_retained_width_family (η : Character) (χ : RayCharacter)
    (C D : EisIdeal) (hC : Supported C) (U : Finset <| CommonIndex C D) :
    ∃τ : Character,
      (∀n:Eis,elementCoeff τ n=rowTwist (HeckeRowClosure.elementHom <| childCharacter η χ)
        fixedBadMask 1 (CenteredMomentSecondSixthReduction.reducedNumerator C D U) n) ∧
      (∀I:EisIdeal,Supported I → ∀t:ℝ,heightCoeff τ t I=heightCoeff η t I*
        idealRowHom (CenteredMomentSecondSixthReduction.reducedNumerator C D U) I*
        rayCharacter χ (primaryGenerator I)) ∧
      ∀hD : Supported D,CompletedGauss.primeSupport C=CompletedGauss.primeSupport D →
      ∀w:Eis,idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0 →
      τ.modulus.absNorm≤η.modulus.absNorm*fixedFactor*(∏P∈U,P.val).absNorm*
        ⟮nonunitFrequencyGenerator C D U⟯.absNorm ∧
      ∀Z R:ℝ,1<Z → ∀z:Eis,
        retainedWeight R (normValue <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z)≠0 →
        0<R ∧ z≠0 ∧ 1≤normValue z ∧
        normValue z≤4*R/(normValue (commonFrequencyGenerator C D)*normValue (nonunitFrequencyGenerator C D U)) ∧
        Real.logb Z (max 1 <| 4*R/(normValue (commonFrequencyGenerator C D)*
          normValue (nonunitFrequencyGenerator C D U)))+Real.logb Z (τ.modulus.absNorm:ℝ)≤
          Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-Real.logb Z (normValue <| commonFrequencyGenerator C D)+
            Real.logb Z 𝒩 (∏P∈U,P.val)+Real.logb Z (4*(fixedFactor:ℝ)) ∧
        Real.logb Z (normValue z)+Real.logb Z (τ.modulus.absNorm:ℝ)≤
          Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-Real.logb Z (normValue <| commonFrequencyGenerator C D)+
            Real.logb Z 𝒩 (∏P∈U,P.val)+Real.logb Z (4*(fixedFactor:ℝ)) := by
  obtain ⟨τ,he,ht,hN⟩:=exists_second_budgeted_family η χ C D hC U
  refine ⟨τ,he,ht,?_⟩
  intro hD hCD w hw
  have hb:=hN hD hCD w hw
  refine ⟨hb,?_⟩
  intro Z R hZ z hz
  have hU : (∏P∈U,P.val)≠0:=Finset.prod_ne_zero_iff.mpr
    fun P _=>commonPrime_supported_ideal C D hC P |>.1
  obtain ⟨hR,_,_,hne,h1,hrow,_⟩:=retained_geometry R _ _ z hz
  exact ⟨hR,hne,h1,hrow,retained_log_budget η τ _ _ z _ hU hb R Z hZ hz,
    retained_row_log_budget η τ _ _ z _ hU hb R Z hZ hz⟩

end OAI.SevenEighths.CenteredMomentSecondRetainedWidth

namespace OAI.SevenEighths.CenteredMomentSecondRetainedAggregate
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentCanonicalFirst CenteredMomentSecondLocalization
open CenteredMomentSecondSourceRetained CenteredMomentSecondSourceFrequency
open CenteredMomentSecondSectorFrequency CenteredMomentSecondSectorRetained
open CenteredMomentSectorLocalization CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit
open CenteredMomentHeckeColumnWindow CenteredMomentCompleteCommon

theorem commonLabels_supported (S : EisIdeals) (C D : EisIdeal)
    (h : (C,D)∈commonLabels (supportedColumns S) (supportedColumns S)) :
    Supported C ∧ Supported D := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  have hp' := Finset.mem_product.mp hp
  exact ⟨commonPart_supported _ _ (Finset.mem_filter.mp hp'.1).2,
    commonPart_supported _ _ (Finset.mem_filter.mp hp'.2).2⟩

theorem original_retained_energy_GV (η : Character) (t : ℝ)
    (S : EisIdeals) (β : EisIdeal→ℂ) (W : 𝒮ℂ)
    (K Tsec Z ξ : ℝ) (hK : 0<K) :
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑ p : commonLabels (supportedColumns S) (supportedColumns S),
        heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
          ∑ U : Finset (CommonIndex p.val.1 p.val.2),∑' h : Eis,
            if canonicalPartition p.val.1 p.val.2 U
                <| nonunitFrequencyGenerator p.val.1 p.val.2 U*h then
              sectorFrequency η t S β p.val.1 p.val.2
                (commonLabels_supported S _ _ p.property).1
                (commonLabels_supported S _ _ p.property).2
                (physicalKernel p.val.1 p.val.2 W K <| frequencyRadius Tsec Z ξ)
                <| commonFrequencyGenerator p.val.1 p.val.2*
                  nonunitFrequencyGenerator p.val.1 p.val.2 U*h else 0 := by
  rw [retainedEnergy_common_sectors, ←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro p hp
  exact original_retained_sector_GV η t S β p.val.1 p.val.2
    (commonLabels_supported S _ _ p.property).1 (commonLabels_supported S _ _ p.property).2
    (commonLabels_data _ _ _ _ p.property).2.2 W K Tsec Z ξ hK

end OAI.SevenEighths.CenteredMomentSecondRetainedAggregate

namespace OAI.SevenEighths.CenteredMomentSecondBlockAggregate
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSourceRow
open CenteredMomentFirstSectors CenteredMomentCanonicalFirst CenteredMomentSecondLocalization
open CenteredMomentSecondSectorFrequency CenteredMomentSecondSectorRetained
open CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit
open CenteredMomentHeckeColumnWindow CenteredMomentSectorLocalization CenteredMomentActiveSource
open CenteredMomentSecondRetainedAggregate CenteredMomentSecondRetainedRows
open CenteredMomentSecondActiveDyadic CenteredMomentSecondDyadicPartition
open CenteredMomentSecondPhysicalWindow CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondWholeKernel

abbrev ActiveLabel (S : EisIdeals) (β : EisIdeal→ℂ) :=
  ↥(commonLabels (supportedColumns <| activeSource S β) <| supportedColumns <| activeSource S β)

abbrev SourceBlocks (C D : EisIdeal) (U : Finset <| CommonIndex C D) (K R H : ℝ) :=
  Blocks (sourceLower C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K)
    <| sourceUpper C D (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K R H

lemma retainedRows_ne_zero (R : ℝ) (A z : Eis) (hz : z∈retainedRows R A) : z≠0 := by
  have hp := mem_rowNormDisk.mp hz |>.1
  intro h
  simp [h] at hp

variable (η : Character)
include η

theorem active_kernel_windows (S : EisIdeals) (β : EisIdeal→ℂ) (H : ℝ)
    (hH : ∀I∈S,β I≠0 → 𝒩 I≤H)
    (C D : EisIdeal) (hC : Supported C) (hD : Supported D)
    (I : sectorPool C hC.1 <| activeSource S β) (J : sectorPool D hD.1 <| activeSource S β)
    (A h : Eis) (hA : A≠0) (hh : h≠0) (W : 𝒮ℂ) (K R : ℝ) (hK : 0<K) :
    physicalKernel C D W K R (A*h) I J=
      ∑ n : Blocks (sourceLower C D A K) (sourceUpper C D A K R H),
        physicalKernel C D W K R (A*h) I J*
          ((dyadicWeight (n 0) (secondEffectiveScale C D A K)*dyadicWeight (n 1) (normValue h)*
            dyadicWeight (n 2) 𝒩 (I:EisIdeal)*
            dyadicWeight (n 3) 𝒩 (J:EisIdeal):ℝ):ℂ) := by
  refine active_physical_kernel_partition η S β H hH C D hC hD I J A h hA W K R hK |>.trans ?_
  apply Finset.sum_congr rfl
  intro n hn
  exact physical_kernel_dyadic C D I J hC hD
    (sectorPool_supported C hC.1 _ I) (sectorPool_supported D hD.1 _ J)
    A h hA hh W K R hK (fun i=>n i) |>.symm

variable (t : ℝ)

section
variable (S : EisIdeals) (β : EisIdeal→ℂ)

theorem sector_finite_blocks (H : ℝ)
    (hH : ∀I∈S,β I≠0 → 𝒩 I≤H)
    (C D : EisIdeal) (hC : Supported C) (hD : Supported D)
    (U : Finset <| CommonIndex C D) (W : 𝒮ℂ) (K R : ℝ) (hK : 0<K) :
    let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
    (∑h∈retainedRows R A,if canonicalPartition C D U <| nonunitFrequencyGenerator C D U*h then
      sectorFrequency η t (activeSource S β) β C D hC hD (physicalKernel C D W K R) <| A*h else 0)=
      ∑n : SourceBlocks C D U K R H,
        physicalBlock η t (activeSource S β) β C D hC hD U R (retainedRows R A) W K
          (fun i=>(n i:ℤ)) := by
  dsimp only
  have hA :=
    mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC)
      <| nonunitFrequencyGenerator_ne_zero C D hC U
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
    conv_lhs => rw [active_kernel_windows η S β H hH C D hC hD I J _ h hA
      (retainedRows_ne_zero R _ h hh) W K R hK,Finset.mul_sum]
  · simp only [hp,ite_false,Finset.sum_const_zero]

theorem original_secondRetainedEnergy_blocks (W : 𝒮ℂ)
    (K Tsec Z ξ H : ℝ) (hK : 0<K)
    (hH : ∀I∈S,β I≠0 → 𝒩 I≤H) :
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑p : ActiveLabel S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
        ∑U : Finset (CommonIndex p.val.1 p.val.2),
          ∑n : SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
            physicalBlock η t (activeSource S β) β p.val.1 p.val.2
              (commonLabels_supported (activeSource S β) _ _ p.property).1
              (commonLabels_supported (activeSource S β) _ _ p.property).2 U
              (frequencyRadius Tsec Z ξ)
              (retainedRows (frequencyRadius Tsec Z ξ)
                <| commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U)
              W K (fun i=>(n i:ℤ)) := by
  rw [←secondRetainedEnergy_active η t S β W K Tsec Z ξ,
    original_retained_energy_GV η t (activeSource S β) β W K Tsec Z ξ hK]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply Finset.sum_congr rfl
  intro U hU
  rw [actual_GV_finite_rows]
  apply sector_finite_blocks <;> assumption

end

lemma common_height_norm_le_one (C D : EisIdeal)
    (hC : C≠0) (hD : D≠0) :
    ‖heightCoeff η t C*star (heightCoeff η t D)‖≤1 := by
  rw [norm_mul,norm_star]
  have hc := CenteredMomentSourceSecondZeroEnergy.heightCoeff_norm_le_one η t C hC
  have hd := CenteredMomentSourceSecondZeroEnergy.heightCoeff_norm_le_one η t D hD
  nlinarith [norm_nonneg (heightCoeff η t C),norm_nonneg (heightCoeff η t D)]

end OAI.SevenEighths.CenteredMomentSecondBlockAggregate

namespace OAI.SevenEighths.CenteredMomentSecondLiveBlock
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondBlockAggregate
open CenteredMomentSecondRetainedAggregate CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondSectorRetained CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst
open CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization
open CenteredMomentHeckeColumnWindow CenteredMomentSecondLocalization CenteredMomentActiveSource

section
variable (η:Character)

section
variable (S:HeckeIdeals) (β:HeckeIdeal→ℂ)

def liveLabels :Finset <| ActiveLabel S β:=
  Finset.univ.filter fun p=>idealCoeff η p.val.1≠0 ∧ idealCoeff η p.val.2≠0

lemma mem_liveLabels (p:ActiveLabel S β):
    p∈liveLabels η S β ↔ idealCoeff η p.val.1≠0 ∧ idealCoeff η p.val.2≠0:=by
  simp only [liveLabels,Finset.mem_filter,Finset.mem_univ,true_and]

end

lemma common_height_zero_of_not_live (t:ℝ)
    (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (p:ActiveLabel S β)
    (hp:p∉liveLabels η S β):heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)=0:=by
  rw [mem_liveLabels] at hp
  push Not at hp
  by_cases hc:idealCoeff η p.val.1=0
  · simp only [heightCoeff,hc,zero_mul]
  · simp only [heightCoeff,hp hc,zero_mul,star_zero,mul_zero]

end

section
variable (C D:HeckeIdeal) (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset HeckeO)

def liveRows :Finset HeckeO:=
  rows.filter fun z=>retainedWeight R
    (normValue <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z)≠0

variable (z:HeckeO) (hz:z∈liveRows C D U R rows)
include hz

lemma liveRows_weight :
    retainedWeight R (normValue <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z)≠0:=
  Finset.mem_filter.mp hz |>.2

lemma liveRows_geometry :
    0<R ∧ z≠0 ∧ 1≤normValue z ∧ normValue z≤
      4*R/(normValue (commonFrequencyGenerator C D)*normValue (nonunitFrequencyGenerator C D U)):=by
  obtain ⟨hr,hg,hv,hz0,h1,hbound,hmax⟩:=CenteredMomentSecondRetainedWidth.retained_geometry R
    (commonFrequencyGenerator C D) (nonunitFrequencyGenerator C D U) z
    <| liveRows_weight C D U R rows z hz
  exact ⟨hr,hz0,h1,hbound⟩

end

variable (η:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ)

lemma physicalBlock_live_rows
    (C D:HeckeIdeal) (hC:Supported C) (hD:Supported D) (U:Finset <| CommonIndex C D)
    (R:ℝ) (rows:Finset HeckeO) (W:𝒮ℂ) (K:ℝ) (n:Fin 4→ℤ):
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (liveRows C D U R rows) W K n:=by
  unfold physicalBlock liveRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hr:retainedWeight R
      (normValue <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U*z)=0
  · simp only [hr,ne_eq,not_true_eq_false,physicalKernel,Complex.ofReal_zero,
      mul_zero,zero_mul,Finset.sum_const_zero,ite_self]
  · simp [*]

theorem original_live_blocks (W:𝒮ℂ)
    (K Tsec Z ξ H:ℝ) (hK:0<K)
    (hH:∀I∈S,β I≠0 → 𝒩 I≤H):
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑p∈liveLabels η S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
        ∑U:Finset (CommonIndex p.val.1 p.val.2),
          ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
            physicalBlock η t (activeSource S β) β p.val.1 p.val.2
              (commonLabels_supported (activeSource S β) _ _ p.property).1
              (commonLabels_supported (activeSource S β) _ _ p.property).2 U
              (frequencyRadius Tsec Z ξ)
              (liveRows p.val.1 p.val.2 U (frequencyRadius Tsec Z ξ)
                <| retainedRows (frequencyRadius Tsec Z ξ)
                  <| commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U)
              W K (fun i=>(n i:ℤ)):=by
  rw [original_secondRetainedEnergy_blocks η t S β W K Tsec Z ξ H hK hH]
  trans ∑p∈liveLabels η S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
    ∑U:Finset (CommonIndex p.val.1 p.val.2),
      ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
        physicalBlock η t (activeSource S β) β p.val.1 p.val.2
          (commonLabels_supported (activeSource S β) _ _ p.property).1
          (commonLabels_supported (activeSource S β) _ _ p.property).2 U
          (frequencyRadius Tsec Z ξ)
          (retainedRows (frequencyRadius Tsec Z ξ)
            <| commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U)
          W K (fun i=>(n i:ℤ))
  · symm
    apply Finset.sum_subset <| Finset.subset_univ _
    intro p hp hn
    rw [common_height_zero_of_not_live η t S β p hn,zero_mul]
  · apply Finset.sum_congr rfl
    intro p hp
    apply congrArg (heightCoeff η t p.val.1 * star (heightCoeff η t p.val.2) * ·)
    apply Finset.sum_congr rfl
    intro U hU
    apply Finset.sum_congr rfl
    intro n hn
    apply physicalBlock_live_rows

end OAI.SevenEighths.CenteredMomentSecondLiveBlock
