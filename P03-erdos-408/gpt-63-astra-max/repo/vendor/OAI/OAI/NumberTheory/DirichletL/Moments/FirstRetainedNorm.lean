module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalLedger
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceBound
public import OAI.NumberTheory.DirichletL.Moments.SecondActiveDyadic
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstRetainedSector
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentSourceRow
open CenteredMomentFirstCommonFourierTransport CenteredMomentHeckeExpansion
open CenteredMomentCommonSectors CenteredMomentFirstSectors CenteredMomentCompleteCommon

section
variable (I J : EisIdeal)

def retainedKernel (W : 𝒮ℂ) (K X Z ξ : ℝ) : ℂ :=
  if hI : Supported I then if hJ : Supported J then CenteredMomentFirstSectorLocalization.retainedPair I J hI hJ W K X Z ξ else 0 else 0

theorem retainedKernel_eq (hI : Supported I) (hJ : Supported J)
    (W : 𝒮ℂ) (K X Z ξ : ℝ) :
    retainedKernel I J W K X Z ξ=CenteredMomentFirstSectorLocalization.retainedPair I J hI hJ W K X Z ξ := by
  simp only [retainedKernel,dite_eq_left hI,dite_eq_left hJ]

end

theorem retainedEnergy_common_sectors (η : Character) (m A : Eis) (t : ℝ)
    (S : EisIdeals) (β : EisIdeal→ℂ) (W : 𝒮ℂ) (K X Z ξ : ℝ) :
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S β W K X Z ξ=
      ∑ p∈commonLabels (supportedColumns S) <| supportedColumns S,
        ∑ q∈pairSector p.1 p.2 (supportedColumns S) <| supportedColumns S,
          β q.1*rowWeight η m A 1 t q.1*star (β q.2*rowWeight η m A 1 t q.2)*
            retainedKernel q.1 q.2 W K X Z ξ := by
  let F := fun I J : EisIdeal=>β I*rowWeight η m A 1 t I*star (β J*rowWeight η m A 1 t J)*
    retainedKernel I J W K X Z ξ
  have he : CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S β W K X Z ξ=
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

theorem reconstructed_residualParts (C D I J:EisIdeal)(hC:C≠0)(hD:D≠0)(hI:I≠0)(hJ:J≠0)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (hCI:IsCoprime C I)(hCJ:IsCoprime C J)(hIJ:IsCoprime I J):
    residualPart (C*I) (D*J)=I ∧ residualPart (D*J) (C*I)=J:=by
  obtain ⟨hc,hd⟩:=reconstructed_commonParts C D I J hC hD hI hJ hCD hCI hCJ hIJ
  constructor
  · have hh:=reconstruct (C*I) (D*J) <| mul_ne_zero hC hI
    rw [hc] at hh
    exact mul_left_cancel₀ hC hh |>.symm
  · have hh:=reconstruct (D*J) (C*I) <| mul_ne_zero hD hJ
    rw [hd] at hh
    exact mul_left_cancel₀ hD hh |>.symm

theorem canonicalRetainedPair_of_common (I J C D:EisIdeal)(hI:Supported I)(hJ:Supported J)
    (hC:Supported C)(hc:commonPart I J=C)(hd:commonPart J I=D)
    (W:𝒮ℂ)(K X Z ξ:ℝ):
    CenteredMomentFirstSectorLocalization.retainedPair I J hI hJ W K X Z ξ=
      ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
        fixedRetainedTerm C D hC (CenteredMomentCanonicalFirst.residualGenerator I J)
          (CenteredMomentCanonicalFirst.residualGenerator J I)
          (CenteredMomentCanonicalFirst.residualGenerator_supported I J hI)
          (CenteredMomentCanonicalFirst.residualGenerator_supported J I hJ) E W K X Z ξ:=by
  subst C
  subst D
  apply canonicalRetainedPair_fixed

theorem retainedKernel_fixed (C D I J:EisIdeal)(hC:Supported C)(hD:Supported D)
    (hI:Supported I)(hJ:Supported J)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (hCI:IsCoprime C I)(hCJ:IsCoprime C J)(hIJ:IsCoprime I J)
    (W:𝒮ℂ)(K X Z ξ:ℝ):
    retainedKernel (C*I) (D*J) W K X Z ξ=
      ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
        fixedRetainedTerm C D hC (primaryGenerator I) (primaryGenerator J)
          (by rw [primary_span_supported I hI];exact hI)
          (by rw [primary_span_supported J hJ];exact hJ) E W K X Z ξ:=by
  have hCI' :=supported_mul_iff C I |>.mpr ⟨hC,hI⟩
  have hDJ' :=supported_mul_iff D J |>.mpr ⟨hD,hJ⟩
  rw [retainedKernel_eq _ _ hCI' hDJ']
  obtain ⟨hc,hd⟩:=reconstructed_commonParts C D I J hC.1 hD.1 hI.1 hJ.1 hCD hCI hCJ hIJ
  obtain ⟨hi,hj⟩:=reconstructed_residualParts C D I J hC.1 hD.1 hI.1 hJ.1 hCD hCI hCJ hIJ
  simpa only [CenteredMomentCanonicalFirst.residualGenerator,hi,hj] using (canonicalRetainedPair_of_common (C*I) (D*J) C D hCI' hDJ' hC hc hd W K X Z ξ)

end OAI.SevenEighths.CenteredMomentFirstRetainedSector

namespace OAI.SevenEighths.CenteredMomentFirstRetainedActive
open scoped Classical SchwartzMap
open ActualEisensteinCubic HeckeFamily CenteredMomentFirstRetainedSector CenteredMomentSourceRow
open CenteredMomentHeckeExpansion
open CenteredMomentActiveSource (activeSource supportedColumns_active)

variable (η:Character) (m A:Eis) (t:ℝ) (S:EisIdeals) (β:EisIdeal→ℂ) (W:𝒮ℂ) (K X Z ξ:ℝ)

theorem retained_energy_sum :
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S β W K X Z ξ=
      ∑I∈supportedColumns S,∑J∈supportedColumns S,
        β I*rowWeight η m A 1 t I*star (β J*rowWeight η m A 1 t J)*
          CenteredMomentFirstRetainedSector.retainedKernel I J W K X Z ξ:=by
  unfold CenteredMomentFirstSectorLocalization.retainedEnergy
  conv_rhs=>rw [←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro I hI
  conv_rhs=>rw [←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [retainedKernel_eq I J (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2]

theorem retained_energy_active :
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t (activeSource S β) β W K X Z ξ=
      CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S β W K X Z ξ:=by
  rw [retained_energy_sum,retained_energy_sum,supportedColumns_active]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hi:β I=0
  · simp [hi]
  grind

end OAI.SevenEighths.CenteredMomentFirstRetainedActive

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicAssembly
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge HeckeFamily
open CanonicalQuadraticSieve CenteredMomentFirstPhysicalSource CenteredMomentCanonicalFirst
open CenteredMomentFirstReduced CenteredMomentSupportedCorrelation CenteredMomentFirstWholeKernel
open CenteredMomentLogDyadic CenteredMomentSectorLocalization CenteredMomentDyadicCount

def retainedBlock (η:Character)(m A:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(E:Finset <| CommonIndex C D)
    (rows:Finset Eis)(W:𝒮ℂ)(K R:ℝ):ℂ:=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let k:=K/‖eisEmbedding e‖^2
  let r:=activeConductor C D
  inactiveWeight C D E * ∑h∈rows,
    ∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
      let na:=element C C hC.1 S a
      let nb:=element C D hD.1 S b
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then
        tripleRow na nb r (supportedModulusCharacter na <| element_supported C C hC.1 S a)
          (supportedModulusCharacter nb <| element_supported C D hD.1 S b)⁻¹ (activeFunction C D hC) e *
        ((k/‖eisEmbedding <| na*(nb*r)‖^2:ℝ):ℂ)*
        tripleFourier na nb r
          (supported_element_ne_zero _ <| element_supported C C hC.1 S a)
          (supported_element_ne_zero _ <| element_supported C D hD.1 S b)
          (finitePrimeModulus_ne_zero _) (supportedModulusCharacter na <| element_supported C C hC.1 S a)
          (supportedModulusCharacter nb <| element_supported C D hD.1 S b)⁻¹ (activeFunction C D hC) h*
        (coefficient η m A t c C a*star (coefficient η m A t c D b))*
        (retainedWeight R <| ‖eisEmbedding h‖^2:ℂ)*
        EisensteinSchwartzPoisson.paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| na*(nb*r)‖^2)
      else 0

def retainedIndices (R:ℝ):Finset ℤ := finite_retained_integral_dyads R |>.toFinset

lemma mem_retainedIndices (R:ℝ)(n:ℤ):
    n∈retainedIndices R↔Retained R n ∧ ∃q:ℝ,1≤q ∧ dyadicWeight n q≠0 :=
  finite_retained_integral_dyads R |>.mem_toFinset

lemma retained_partition (R q:ℝ)(hq:1≤q):
    (∑n∈retainedIndices R,dyadicWeight n q)=retainedWeight R q :=by
  unfold retainedWeight
  rw [tsum_eq_sum (s:=retainedIndices R) (fun n hn=>by
    split_ifs with hr
    · by_contra hh
      exact hn <| mem_retainedIndices R n |>.mpr ⟨hr,q,hq,hh⟩
    · rfl)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [ite_eq_left (mem_retainedIndices R n |>.mp hn).1]

section
variable (K R A B:ℝ)

def bands :Fin 4→Finset ℤ :=
  ![indices K K,retainedIndices R,indices 1 A,indices 1 B]

abbrev Blocks :=∀i:Fin 4,↥(bands K R A B i)

end

section
variable (K R A B h a b:ℝ) (hK:0<K) (hh:1≤h) (ha:a∈Set.Icc (1:ℝ) A) (hb:b∈Set.Icc (1:ℝ) B)
include hK hh ha hb

lemma product_partition :
    (∑n:Blocks K R A B,∏i:Fin 4,dyadicWeight (n i) (![K,h,a,b] i))=
      retainedWeight R h :=by
  have he (i:Fin 4):
      (∑n:bands K R A B i,dyadicWeight n (![K,h,a,b] i))=
        (if i=1 then retainedWeight R h else 1):=by
    fin_cases i
    · change (∑n:indices K K,dyadicWeight n K)=1
      rw [Finset.sum_coe_sort (indices K K) (dyadicWeight · K)]
      exact dyadic_partition_on_interval K K K hK ⟨le_rfl,le_rfl⟩
    · change (∑n:retainedIndices R,dyadicWeight n h)=retainedWeight R h
      rw [Finset.sum_coe_sort (retainedIndices R) (dyadicWeight · h)]
      exact retained_partition R h hh
    · change (∑n:indices 1 A,dyadicWeight n a)=1
      rw [Finset.sum_coe_sort (indices 1 A) (dyadicWeight · a)]
      exact dyadic_partition_on_interval 1 A a (by norm_num) ha
    · change (∑n:indices 1 B,dyadicWeight n b)=1
      rw [Finset.sum_coe_sort (indices 1 B) (dyadicWeight · b)]
      exact dyadic_partition_on_interval 1 B b (by norm_num) hb
  rw [←Fintype.prod_sum fun (i:Fin 4)(n:bands K R A B i)=>
    dyadicWeight n <| ![K,h,a,b] i]
  simp_rw [he]
  norm_num [Fin.prod_univ_four]

lemma windows_partition :
    (∑n:Blocks K R A B, windows (fun _=>logAnnulus) K h a b
      (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3))=
      (retainedWeight R h:ℂ):=by
  calc
    _ = ∑n:Blocks K R A B,((∏i:Fin 4,dyadicWeight (n i) (![K,h,a,b] i):ℝ):ℂ):=by
      apply Finset.sum_congr rfl
      intro n hn
      simpa [Fin.prod_univ_four] using
        actual_product_windows K h a b hK (zero_lt_one.trans_le hh)
          (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le hb.1) (fun i=>n i) |>.symm
    _ = _ :=by
      rw [←Complex.ofReal_sum,product_partition K R A B h a b hK hh ha hb]

end

section
variable (C D:EisIdeal)

section
variable (E:Finset <| CommonIndex C D) (K:ℝ)

def effectiveScale :ℝ:=
  K/‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2/
    ‖eisEmbedding <| activeConductor C D‖^2

lemma effectiveScale_pos (hK:0<K):
    0<effectiveScale C D E K:=by
  unfold effectiveScale
  apply div_pos (div_pos hK ?_) ?_
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| primeSubsetGenerator_ne_zero _ _
  · exact sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| finitePrimeModulus_ne_zero _

end

variable (hD:D≠0) (S:EisIdeals) (a:columns C D hD S)

lemma element_norm :
    ‖eisEmbedding <| element C D hD S a‖^2=𝒩 (a:EisIdeal):=by
  rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]

lemma element_norm_ge_one :
    1≤‖eisEmbedding <| element C D hD S a‖^2:=by
  rw [element_norm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr (column_supported C D hD S a).1

lemma element_norm_le
    (c:EisIdeal→ℂ)(H:ℝ)(hcap:∀I,c I≠0→𝒩 I≤H)(ha:c (D*a)≠0):
    ‖eisEmbedding <| element C D hD S a‖^2≤H/𝒩 D:=by
  have hDpos:(0:ℝ)<D.absNorm:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD
  rw [element_norm]
  apply le_div_iff₀ hDpos |>.mpr
  simpa only [map_mul,Nat.cast_mul,mul_comm] using hcap (D*a) ha

end

section
variable (η:Character) (m A:Eis) (t:ℝ) (S:EisIdeals) (c:EisIdeal→ℂ) (C D:EisIdeal)
  (hC:Supported C) (hD:Supported D) (E:Finset <| CommonIndex C D) (rows:Finset Eis)
  (hrows:∀h∈rows,h≠0) (W:𝒮ℂ)

include hrows in
theorem retainedBlock_eq_blocks (K R H:ℝ)(hK:0<K)
    (hcap:∀I,c I≠0→𝒩 I≤H):
    retainedBlock η m A t S c C D hC hD E rows W K R=
      ∑n:Blocks (effectiveScale C D E K) R (H/𝒩 C) (H/𝒩 D),
        block η m A t S c C D hC hD E rows W (fun _=>logAnnulus) K
          (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3):=by
  unfold retainedBlock block
  dsimp only
  rw [←Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab:IsCoprime (a:EisIdeal) (b:EisIdeal)
  · simp only [hab,ite_true]
    by_cases hca:c (C*(a:EisIdeal))=0
    · simp [coefficient,hca]
    by_cases hcb:c (D*(b:EisIdeal))=0
    · simp [coefficient,hcb]
    have hpart:=windows_partition (effectiveScale C D E K) R
      (H/𝒩 C) (H/𝒩 D) (‖eisEmbedding h‖^2)
      (‖eisEmbedding <| element C C hC.1 S a‖^2) (‖eisEmbedding <| element C D hD.1 S b‖^2)
      (effectiveScale_pos C D E K hK) (by
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr <| hrows h hh)
      ⟨element_norm_ge_one C C hC.1 S a,element_norm_le C C hC.1 S a c H hcap hca⟩
      ⟨element_norm_ge_one C D hD.1 S b,element_norm_le C D hD.1 S b c H hcap hcb⟩
    rw [←Finset.sum_mul,←Finset.mul_sum]
    congr 1
    congr 1
    exact hpart.symm
  · simp [hab]

def retainedInfiniteBlock (K R:ℝ):ℂ:=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let k:=K/‖eisEmbedding e‖^2
  let r:=activeConductor C D
  inactiveWeight C D E * ∑'h:Eis,
    ∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
      let na:=element C C hC.1 S a
      let nb:=element C D hD.1 S b
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then
        tripleRow na nb r (supportedModulusCharacter na <| element_supported C C hC.1 S a)
          (supportedModulusCharacter nb <| element_supported C D hD.1 S b)⁻¹ (activeFunction C D hC) e *
        ((k/‖eisEmbedding <| na*(nb*r)‖^2:ℝ):ℂ)*
        tripleFourier na nb r
          (supported_element_ne_zero _ <| element_supported C C hC.1 S a)
          (supported_element_ne_zero _ <| element_supported C D hD.1 S b)
          (finitePrimeModulus_ne_zero _) (supportedModulusCharacter na <| element_supported C C hC.1 S a)
          (supportedModulusCharacter nb <| element_supported C D hD.1 S b)⁻¹ (activeFunction C D hC) h*
        (coefficient η m A t c C a*star (coefficient η m A t c D b))*
        (retainedWeight R <| ‖eisEmbedding h‖^2:ℂ)*
        EisensteinSchwartzPoisson.paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| na*(nb*r)‖^2)
      else 0

end

lemma retained_rows_nonzero (R:ℝ):
    ∀h∈CenteredMomentSecondRetainedRows.retainedRows R 1,h≠0:=by
  intro h hh hz
  have hn:=mem_rowNormDisk.mp hh |>.1
  subst h
  simp at hn

theorem retainedInfiniteBlock_eq_finite
    (η:Character)(m A:Eis)(t:ℝ)(S:EisIdeals)(c:EisIdeal→ℂ)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(E:Finset <| CommonIndex C D)
    (W:𝒮ℂ)(K R:ℝ):
    retainedInfiniteBlock η m A t S c C D hC hD E W K R=
      retainedBlock η m A t S c C D hC hD E
        (CenteredMomentSecondRetainedRows.retainedRows R 1) W K R:=by
  unfold retainedInfiniteBlock retainedBlock
  dsimp only
  congr 1
  apply tsum_eq_sum
  intro h hh
  simp only [show retainedWeight R (‖eisEmbedding h‖^2)=0 by
    by_contra hn
    apply hh
    apply CenteredMomentSecondRetainedRows.retained_mem_rows R 1 h one_ne_zero
    simpa only [one_mul,normValue_eq_embedding] using hn,Complex.ofReal_zero,mul_zero,zero_mul,ite_self,Finset.sum_const_zero]

theorem original_retained_dyadic
    {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:CenteredMomentCommonRadialData.Input ι)(Rbad seed:EisIdeal)
    (hz₁:s.W₁ 0=0)(hz₂:s.W₂ 0=0)
    (m A:Eis)(t:ℝ)(S:EisIdeals)
    (C D:EisIdeal)(hC:Supported C)(hD:Supported D)(E:Finset <| CommonIndex C D)
    (W:𝒮ℂ)(K R:ℝ)(hK:0<K):
    retainedInfiniteBlock s.η m A t S
      (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed) C D hC hD E W K R=
      ∑n:Blocks (effectiveScale C D E K) R
          (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 C)
          (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 D),
        block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
          C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
          (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
            (dyadicScale <| n 2) (dyadicScale <| n 3):=by
  rw [retainedInfiniteBlock_eq_finite]
  exact retainedBlock_eq_blocks s.η m A t S _ C D hC hD E _
    (retained_rows_nonzero R) W K R _ hK
    fun I hI=>CenteredMomentOriginalCommonHarmonic.original_column_norm s Rbad seed I hz₁ hz₂ hI |>.2

end OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicAssembly

namespace OAI.SevenEighths.CenteredMomentFirstRetainedPhysical
open scoped Classical SchwartzMap
open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve CompletedGauss
open CenteredMomentFirstSectors CenteredMomentSourceRow CenteredMomentFirstRetainedSector
open CenteredMomentFirstCommonFourierTransport CenteredMomentCanonicalFirst
open CenteredMomentFirstPhysicalSource CenteredMomentHeckeExpansion

variable (η:Character) (m A:Eis) (t:ℝ) (S:EisIdeals) (c:EisIdeal→ℂ) (C D:EisIdeal)

theorem original_sector_columns (hC:C≠0)(hD:D≠0)(hCD:primeSupport C=primeSupport D)
    (W:𝒮ℂ)(K X Z ξ:ℝ):
    (∑q∈pairSector C D (supportedColumns S) <| supportedColumns S,
      c q.1*rowWeight η m A 1 t q.1*star (c q.2*rowWeight η m A 1 t q.2)*
        retainedKernel q.1 q.2 W K X Z ξ)=
    rowWeight η m A 1 t C*star (rowWeight η m A 1 t D)*
      ∑a:columns C C hC S,∑b:columns C D hD S,
        if IsCoprime (a:EisIdeal) (b:EisIdeal) then
          coefficient η m A t c C a*star (coefficient η m A t c D b)*
            retainedKernel (C*a) (D*b) W K X Z ξ else 0:=by
  rw [←original_pool_restriction C D hC hD S
    fun a b=>coefficient η m A t c C a*star (coefficient η m A t c D b)*
      retainedKernel (C*a) (D*b) W K X Z ξ,
    pairSector_double_sum C D hC hD hCD _ _
    (fun I hI=>Finset.mem_filter.mp hI |>.2.1) (fun I hI=>Finset.mem_filter.mp hI |>.2.1)
    fun I J=>c I*rowWeight η m A 1 t I*star (c J*rowWeight η m A 1 t J)*
      retainedKernel I J W K X Z ξ,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> simp only [coefficient,map_mul,star_mul,mul_zero]
  ring

variable (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D) (W:𝒮ℂ)
  (K X Z ξ:ℝ)

def fixedRetainedSector :ℂ:=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    ∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then
        coefficient η m A t c C a*star (coefficient η m A t c D b)*
          fixedRetainedTerm C D hC (element C C hC.1 S a) (element C D hD.1 S b)
            (element_supported C C hC.1 S a) (element_supported C D hD.1 S b) E W K X Z ξ
      else 0

include hCD in
theorem original_sector_fixed :
    (∑q∈pairSector C D (supportedColumns S) <| supportedColumns S,
      c q.1*rowWeight η m A 1 t q.1*star (c q.2*rowWeight η m A 1 t q.2)*
        retainedKernel q.1 q.2 W K X Z ξ)=
    rowWeight η m A 1 t C*star (rowWeight η m A 1 t D)*
      fixedRetainedSector η m A t S c C D hC hD W K X Z ξ:=by
  rw [original_sector_columns η m A t S c C D hC.1 hD.1 hCD W K X Z ξ]
  congr 1
  let F:=fun (a:columns C C hC.1 S) (b:columns C D hD.1 S) (E:Finset (CommonIndex C D))=>
    if IsCoprime (a:EisIdeal) (b:EisIdeal) then
      coefficient η m A t c C a*star (coefficient η m A t c D b)*
        fixedRetainedTerm C D hC (element C C hC.1 S a) (element C D hD.1 S b)
          (element_supported C C hC.1 S a) (element_supported C D hD.1 S b) E W K X Z ξ
    else 0
  calc
    _=∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
      ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,F a b E:=by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab:IsCoprime (a:EisIdeal) (b:EisIdeal)
      · simp only [F,hab,ite_true]
        rw [retainedKernel_fixed C D a b hC hD (column_supported C C hC.1 S a)
          (column_supported C D hD.1 S b) hCD (Finset.mem_filter.mp a.property).2
          (Finset.mem_filter.mp b.property).2 hab W K X Z ξ,Finset.mul_sum]
        rfl
      · simp only [F,hab,ite_false,Finset.sum_const_zero]
    _ = fixedRetainedSector η m A t S c C D hC hD W K X Z ξ :=
      Eq.trans (by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm) Finset.sum_comm

end OAI.SevenEighths.CenteredMomentFirstRetainedPhysical

namespace OAI.SevenEighths.CenteredMomentFirstRetainedBlock
open scoped Classical SchwartzMap
open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstRetainedPhysical
open CenteredMomentFirstCommonFourierTransport CenteredMomentFirstPhysicalSource
open CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentCanonicalFirst
open CenteredMomentFirstReduced CenteredMomentCommonSupport CenteredMomentSectorLocalization
open CenteredMomentFirstScale

lemma retained_tsum (R:ℝ)(f:Eis→ℂ):
    (∑'h:Eis,(retainedWeight R <| normValue h:ℂ)*f h)=
      ∑h∈CenteredMomentSecondRetainedRows.retainedRows R 1,
        (retainedWeight R <| normValue h:ℂ)*f h:=by
  apply tsum_eq_sum
  intro h hh
  simp only [show retainedWeight R (normValue h)=0 by
    by_contra hn
    apply hh
    apply CenteredMomentSecondRetainedRows.retained_mem_rows R 1 h one_ne_zero
    simpa only [one_mul] using hn,Complex.ofReal_zero,zero_mul]

lemma retainedFourierTerm_finite (a b r:Eis)(ha:a≠0)(hb:b≠0)(hr:r≠0)
    (χa:MulChar (Residue a) ℂ)(χb:MulChar (Residue b) ℂ)(G:Residue r→ℂ)
    (e:Eis)(E:EisIdeal)(W:𝒮ℂ)(K R:ℝ):
    retainedFourierTerm a b r ha hb hr χa χb G e E W K R=
      (UniqueFactorizationMonoid.moebius E:ℂ)*
      ∑h∈CenteredMomentSecondRetainedRows.retainedRows R 1,
        tripleRow a b r χa χb G e *
          ((K/normValue e/normValue (a*(b*r)):ℝ):ℂ)*
          tripleFourier a b r ha hb hr χa χb G h*
        (retainedWeight R <| normValue h:ℂ)*
        EisensteinSchwartzPoisson.paperRadialFourier W
          (K/normValue e*normValue h/normValue (a*(b*r))):=by
  unfold retainedFourierTerm
  dsimp only
  simp_rw [mul_assoc (retainedWeight R <| normValue _:ℂ)]
  rw [retained_tsum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  ring

lemma finite_pair_row_sum {α β:Type*}[Fintype α][Fintype β]
    (rows:Finset Eis)(p:α→β→Prop)[DecidableRel p]
    (c:α→β→ℂ)(μ:ℂ)(f:α→β→Eis→ℂ):
    (∑a:α,∑b:β,if p a b then c a b*(μ*∑h∈rows,f a b h) else 0)=
      μ*∑h∈rows,∑a:α,∑b:β,if p a b then c a b*f a b h else 0:=by
  have hp (a:α)(b:β):
      (if p a b then c a b*(μ*∑h∈rows,f a b h) else 0)=
        ∑h∈rows,μ*(if p a b then c a b*f a b h else 0):=by
    by_cases hab:p a b
    · simp only [hab,ite_true,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    · simp [hab]
  simp_rw [hp,Finset.mul_sum]
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm)
    Finset.sum_comm

variable (η:Character) (m A:Eis) (t:ℝ) (S:EisIdeals) (c:EisIdeal→ℂ) (C D:EisIdeal)
  (hC:Supported C) (hD:Supported D)

theorem fixed_sector_term_block (E:Finset <| CommonIndex C D)
    (W:𝒮ℂ)(K X Z ξ:ℝ):
    (∑a:columns C C hC.1 S,∑b:columns C D hD.1 S,
      if IsCoprime (a:EisIdeal) (b:EisIdeal) then
        coefficient η m A t c C a*star (coefficient η m A t c D b)*
          fixedRetainedTerm C D hC (element C C hC.1 S a) (element C D hD.1 S b)
            (element_supported C C hC.1 S a) (element_supported C D hD.1 S b) E W K X Z ξ
      else 0)=
    retainedInfiniteBlock η m A t S c C D hC hD E W K
      (frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ):=by
  unfold fixedRetainedTerm
  generalize_proofs
  simp_rw [retainedFourierTerm_finite]
  rw [finite_pair_row_sum, retainedInfiniteBlock_eq_finite]
  unfold retainedBlock inactiveWeight
  dsimp only
  simp only [normValue_eq_embedding]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> ring

theorem fixed_sector_blocks (W:𝒮ℂ)(K X Z ξ:ℝ):
    fixedRetainedSector η m A t S c C D hC hD W K X Z ξ=
      ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
        retainedInfiniteBlock η m A t S c C D hC hD E W K
          (frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ):=by
  unfold fixedRetainedSector
  apply Finset.sum_congr rfl
  intro E hE
  apply fixed_sector_term_block

end OAI.SevenEighths.CenteredMomentFirstRetainedBlock

namespace OAI.SevenEighths.CenteredMomentFirstRetainedAssembly
open scoped Classical SchwartzMap
open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstRetainedPhysical
open CenteredMomentFirstRetainedSector CenteredMomentFirstRetainedBlock
open CenteredMomentFirstSectorTransform CenteredMomentFirstSectors
open CenteredMomentFirstPhysicalSource CenteredMomentFirstPhysicalDyadicAssembly
open CenteredMomentSourceRow CenteredMomentHeckeExpansion CenteredMomentSectorLocalization
open CenteredMomentFirstScale CenteredMomentLogDyadic

section
variable (η:Character) (m A:Eis) (t:ℝ) (S:EisIdeals) (c:EisIdeal→ℂ) (C D:EisIdeal)
  (hC:Supported C) (hD:Supported D) (W:𝒮ℂ) (K X Z ξ:ℝ)

def infiniteSector :ℂ:=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    retainedInfiniteBlock η m A t S c C D hC hD E W K
      (frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ)

theorem retained_energy_blocks :
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S c W K X Z ξ=
      ∑p:commonLabels (supportedColumns S) (supportedColumns S),
        rowWeight η m A 1 t p.val.1*star (rowWeight η m A 1 t p.val.2)*
          infiniteSector η m A t S c p.val.1 p.val.2
            (commonLabels_supported S p).1 (commonLabels_supported S p).2 W K X Z ξ:=by
  rw [retainedEnergy_common_sectors,
    ←Finset.sum_coe_sort _ fun p:EisIdeal×EisIdeal=>
    ∑q∈pairSector p.1 p.2 (supportedColumns S) <| supportedColumns S,
      c q.1*rowWeight η m A 1 t q.1*star (c q.2*rowWeight η m A 1 t q.2)*
        retainedKernel q.1 q.2 W K X Z ξ]
  apply Finset.sum_congr rfl
  intro p hp
  rw [original_sector_fixed η m A t S c p.val.1 p.val.2
    (commonLabels_supported S p).1 (commonLabels_supported S p).2
    (commonLabels_data _ _ p.val.1 p.val.2 p.property).2.2 W K X Z ξ]
  exact congrArg (fun z=>rowWeight η m A 1 t p.val.1*star (rowWeight η m A 1 t p.val.2)*z)
    <| fixed_sector_blocks η m A t S c p.val.1 p.val.2
      (commonLabels_supported S p).1 (commonLabels_supported S p).2 W K X Z ξ

end

def physicalSector {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:CenteredMomentCommonRadialData.Input ι)(Rbad seed:EisIdeal)
    (m A:Eis)(t:ℝ)(S:EisIdeals)(C D:EisIdeal)(hC:Supported C)(hD:Supported D)
    (W:𝒮ℂ)(K X Z ξ:ℝ):ℂ:=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    let R:=frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ
    ∑n:Blocks (effectiveScale C D E K) R
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 C)
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 D),
      block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
        C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
        (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
        (dyadicScale <| n 2) (dyadicScale <| n 3)

theorem original_retained_physical
    {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:CenteredMomentCommonRadialData.Input ι)(Rbad seed:EisIdeal)
    (hz₁:s.W₁ 0=0)(hz₂:s.W₂ 0=0)
    (m A:Eis)(t:ℝ)(S:EisIdeals)(W:𝒮ℂ)(K X Z ξ:ℝ)(hK:0<K):
    CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A t S
      (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed) W K X Z ξ=
      ∑p:commonLabels (supportedColumns S) (supportedColumns S),
        rowWeight s.η m A 1 t p.val.1*star (rowWeight s.η m A 1 t p.val.2)*
          physicalSector s Rbad seed m A t S p.val.1 p.val.2
            (commonLabels_supported S p).1 (commonLabels_supported S p).2 W K X Z ξ:=by
  rw [retained_energy_blocks]
  apply Finset.sum_congr rfl
  intro p hp
  apply congrArg
  unfold infiniteSector physicalSector
  apply Finset.sum_congr rfl
  intro E hE
  exact original_retained_dyadic s Rbad seed hz₁ hz₂ m A t S p.val.1 p.val.2
    (commonLabels_supported S p).1 (commonLabels_supported S p).2 E W K _ hK

end OAI.SevenEighths.CenteredMomentFirstRetainedAssembly

namespace OAI.SevenEighths.CenteredMomentFirstRetainedNorm
open scoped Classical SchwartzMap
open ActualEisensteinCubic CanonicalQuadraticSieve CenteredMomentFirstRetainedAssembly
open CenteredMomentFirstRetainedActive CenteredMomentFirstSectorTransform
open CenteredMomentFirstSectors CenteredMomentHeckeExpansion CenteredMomentFirstPhysicalSource
open CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentSourceRow
open CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentLogDyadic
open CenteredMomentActiveSource (activeSource)
variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (s:CenteredMomentCommonRadialData.Input ι) (Rbad seed:EisIdeal)

section
variable (m A:Eis) (t:ℝ) (S:EisIdeals) (C D:EisIdeal) (hC:Supported C) (hD:Supported D)
  (W:𝒮ℂ) (K X Z ξ:ℝ)

def sector :ℂ:=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    let R:=frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ
    ∑n:Blocks (effectiveScale C D E K) R
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 C)
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 D),
      block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
        C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
        (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
        (dyadicScale <| n 2) (dyadicScale <| n 3)

def sectorMass :ℝ:=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    let R:=frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ
    ∑n:Blocks (effectiveScale C D E K) R
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 C)
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/𝒩 D),
      ‖block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
        C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
        (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
        (dyadicScale <| n 2) <| dyadicScale <| n 3‖

omit [DecidableEq ι] in
theorem sector_norm :
    ‖sector s Rbad seed m A t S C D hC hD W K X Z ξ‖≤
      sectorMass s Rbad seed m A t S C D hC hD W K X Z ξ:=by
  unfold sector sectorMass
  refine norm_sum_le _ _ |>.trans ?_
  apply Finset.sum_le_sum
  intro E hE
  exact norm_sum_le _ _

end

variable (hz₁:s.W₁ 0=0) (hz₂:s.W₂ 0=0) (m A:Eis) (t:ℝ) (S:EisIdeals) (W:𝒮ℂ) (K X Z ξ:ℝ)
  (hK:0<K)
include hz₁ hz₂ hK

theorem original_active_sectors :
    let β:=CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed
    let T:=activeSource S β
    CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A t S β W K X Z ξ=
      ∑p:commonLabels (supportedColumns T) (supportedColumns T),
        rowWeight s.η m A 1 t p.val.1*star (rowWeight s.η m A 1 t p.val.2)*
        sector s Rbad seed m A t T p.val.1 p.val.2
          (commonLabels_supported T p).1 (commonLabels_supported T p).2 W K X Z ξ:=by
  dsimp only
  rw [←retained_energy_active s.η m A t S _ W K X Z ξ]
  apply original_retained_physical <;> assumption

theorem original_retained_norm :
    let β:=CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed
    let T:=activeSource S β
    ‖CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A t S β W K X Z ξ‖≤
      ∑p:commonLabels (supportedColumns T) (supportedColumns T),
        sectorMass s Rbad seed m A t T p.val.1 p.val.2
          (commonLabels_supported T p).1 (commonLabels_supported T p).2 W K X Z ξ:=by
  dsimp only
  rw [original_active_sectors s Rbad seed hz₁ hz₂ m A t S W K X Z ξ hK]
  refine norm_sum_le _ _ |>.trans ?_
  apply Finset.sum_le_sum
  intro p hp
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    rw [norm_mul,norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one _ _ _ _ _ _
        (commonLabels_supported _ p).1.1) |>.trans
      <| CenteredMomentFirstTailAggregate.rowWeight_norm_le_one _ _ _ _ _ _
        (commonLabels_supported _ p).2.1) |>.trans <| sector_norm s Rbad seed m A t _ _ _ _ _ W K X Z ξ

end OAI.SevenEighths.CenteredMomentFirstRetainedNorm
