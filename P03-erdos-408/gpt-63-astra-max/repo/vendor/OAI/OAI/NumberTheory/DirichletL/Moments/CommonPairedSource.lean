module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalMaskedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonLinearSource
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentCommonRadialData
open CenteredMomentSourceRectangle CenteredMomentSourceRectangleEnergy CenteredMomentSourceMass
open CenteredMomentSourceProfileMass CenteredMomentSourceLiveColumn
open CenteredMomentCommonAllocationSum CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentRowNorm CenteredMomentHeckeColumnWindow CenteredMomentSecondHeightFamily
open CenteredMomentOriginalChildEnergy CenteredMomentRestrictedSource
open CenteredMomentRestrictedDomain CenteredMomentAmplificationLiveMask
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

variable (s:Input ι)

def sourceColumn (C:HeckeIdeal)(hC:Supported C)(R seed L:HeckeIdeal)(z:HeckeO):ℂ:=
  let Q:=residualPool C hC.1 <| finiteColumns <| Fintype.piFinset s.pools
  let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
    <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
  rowPolynomial Finset.univ (sourceGenerator Q)
    (fun I:supportedColumns Q=>(if IsCoprime C (I:HeckeIdeal) ∧ L∣(I:HeckeIdeal)
      then β <| C*I else 0)*heightCoeff s.η s.t I) z

def liveColumn (C R L:HeckeIdeal)(B:actualAllocations s.pools C)(z:HeckeO):ℂ:=
  let S:=liveBox s.pools B.val <| alloc_ne s C B
  rowPolynomial Finset.univ (sourceGenerator <| finiteColumns S)
    (fun I:supportedColumns <| finiteColumns S=>finiteColumnCoefficient S
      (maskedLiveProfile B.val C R L s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1) I*
        heightCoeff s.η s.t I) z

omit [DecidableEq ι] in
theorem source_column_allocation (C:HeckeIdeal)(hC:Supported C)
    (R seed L:HeckeIdeal)(hseed:seed∣C)(z:HeckeO):
    sourceColumn s C hC R seed L z=
      ∑B:actualAllocations s.pools C,frozenCoefficient B.val C R s.ν s.W s.P*
        liveColumn s C R L B z:=by
  let Q:=residualPool C hC.1 <| finiteColumns <| Fintype.piFinset s.pools
  let b:=fun B:actualAllocations s.pools C=>frozenCoefficient B.val C R s.ν s.W s.P
  let d:=fun (B:actualAllocations s.pools C)(I:supportedColumns Q)=>
    finiteColumnCoefficient (liveBox s.pools B.val <| alloc_ne s C B)
      (liveProfile B.val C R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1) I*
      ((if L∣(I:HeckeIdeal) then 1 else 0)*heightCoeff s.η s.t I)
  have he (I:supportedColumns Q):
      (if IsCoprime C (I:HeckeIdeal) ∧ L∣(I:HeckeIdeal) then
        finiteColumnCoefficient (Fintype.piFinset s.pools)
          (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) <| C*I
          else 0)*heightCoeff s.η s.t I=∑B,b B*d B I:=by
    have hc:=original_source_punctured_column s.pools s.pools_ne s.prime
      C R seed I hC.1 (Finset.mem_filter.mp I.property).2.1 hseed
      s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1
    by_cases hl:L∣(I:HeckeIdeal)
    · simp only [hl,and_true]
      rw [hc,Finset.sum_mul]
      simp only [b,d,hl,ite_true,one_mul,mul_assoc]
    · simp only [hl,and_false,ite_false,zero_mul,b,d,mul_zero,Finset.sum_const_zero]
  change rowPolynomial Finset.univ (sourceGenerator Q) _ z=_
  rw [funext he,rowPolynomial_allocation]
  apply Finset.sum_congr rfl
  intro B hB
  apply congrArg (b B*·)
  have hh:=live_rowPolynomial s.pools s.pools_ne s.prime
    B.val (alloc_ne s C B) C R hC (Finset.mem_filter.mp B.property).1
    (Finset.mem_filter.mp B.property).2 s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1
    (fun I=>(if L∣I then 1 else 0)*heightCoeff s.η s.t I) z
  change rowPolynomial Finset.univ (sourceGenerator Q) (d B) z=_ at hh
  rw [hh]
  unfold liveColumn
  congr 1
  funext I
  rw [maskedLiveProfile,column_mask]
  dsimp only [liveProfile]
  ring

theorem live_column_rectangle (C R L:HeckeIdeal)(B:actualAllocations s.pools C)(z:HeckeO):
    liveColumn s C R L B z=
      CenteredMomentDivisorRowEnergy.maskedRectangle
        (commonData s C R B).η (commonData s C R B).m (commonData s C R B).A z
        (commonData s C R B).t (commonData s C R B).slots (commonData s C R B).coefficient L
        (commonData s C R B).W₁ (commonData s C R B).W₂
        (commonData s C R B).X₁ (commonData s C R B).X₂
        (commonData s C R B).Y₁ (commonData s C R B).Y₂:=by
  unfold liveColumn
  rw [CenteredMomentCanonicalRetainedSource.liveBox_original_pools]
  have hc₁:=plainCoverage_residualPool (s.pools <| Sum.inr 0) s.W₁ 1 _
    (alloc_ne s C B <| Sum.inr 0) s.X₁ s.Y₁ s.coverage₁
  have hc₂:=plainCoverage_residualPool (s.pools <| Sum.inr 1) s.W₂ 1 _
    (alloc_ne s C B <| Sum.inr 1) s.X₂ s.Y₂ s.coverage₂
  simp only [one_mul] at hc₁ hc₂
  have he:=CenteredMomentSourceRectangleMask.source_polynomial_eq_maskedRectangle
    s.η fixedBadMask 1 z s.t (dvd_mul_right _ _) (dvd_mul_left _ _)
    (commonData s C R B).slots
    (residualPool (B.val <| Sum.inr 0) (alloc_ne s C B _) <| s.pools <| Sum.inr 0)
    (residualPool (B.val <| Sum.inr 1) (alloc_ne s C B _) <| s.pools <| Sum.inr 1)
    (R*C) L (commonData s C R B).ν (commonData s C R B).W (commonData s C R B).P
    s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ (B.val <| Sum.inr 0) (B.val <| Sum.inr 1) hc₁ hc₂
  rw [height_source_row]
  convert he using 1 <;> simp only [maskedLiveProfile,commonData,one_mul,Input.pools,Sum.elim_inl]
  all_goals rfl

end OAI.SevenEighths.CenteredMomentCommonLinearSource

namespace OAI.SevenEighths.CenteredMomentCommonLinearNormalization
open scoped Classical
open HeckeFamily CenteredMomentCommonLinearSource CenteredMomentCommonRadialData
open CenteredMomentCommonRawScale CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn
open CenteredMomentExceptionalMaskedSource CenteredMomentExceptionalAmplitudePair
open CanonicalQuadraticSieve
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s:Input ι)

section
variable (C R:HeckeIdeal) (B:actualAllocations s.pools C)

def commonScalar :ℂ:=
  (Real.sqrt <| rawReduction B.val s.P:ℂ)⁻¹*frozenCoefficient B.val C R s.ν s.W s.P

omit [DecidableEq ι] in
theorem common_volume :
    volume (commonData s C R B)=remainingRaw B.val (s.X₁*s.X₂) s.P:=by
  dsimp only [volume,commonData,remainingRaw,plainNorm]
  ring

end

theorem source_normalized (C:HeckeIdeal)(hC:Supported C)(R seed L:HeckeIdeal)
    (hseed:seed∣C)(z:HeckeO):
    (Real.sqrt <| volume s.toData:ℂ)⁻¹*sourceColumn s C hC R seed L z=
      ∑B:actualAllocations s.pools C,commonScalar s C R B*maskedAmplitude (commonData s C R B) L z:=by
  rw [source_column_allocation s C hC R seed L hseed z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [live_column_rectangle]
  have hv:=volume_pos <| commonData s C R B
  have hs:Real.sqrt (volume s.toData)=Real.sqrt (volume <| commonData s C R B)*
      Real.sqrt (rawReduction B.val s.P):=by rw [←show volume (commonData s C R B)*rawReduction B.val s.P=volume s.toData by
        rw [common_volume]
        exact raw_scale_identity B.val (alloc_ne s C B) (s.X₁*s.X₂) s.P,Real.sqrt_mul hv.le]
  unfold commonScalar maskedAmplitude
  change (Real.sqrt <| volume s.toData:ℂ)⁻¹*(_*_) =
    (Real.sqrt <| rawReduction B.val s.P:ℂ)⁻¹*_*
      ((Real.sqrt <| volume <| commonData s C R B:ℂ)⁻¹*_)
  rw [hs,Complex.ofReal_mul,mul_inv_rev]
  ring

end OAI.SevenEighths.CenteredMomentCommonLinearNormalization

namespace OAI.SevenEighths.CenteredMomentCommonPairedSource
open scoped Classical
open HeckeFamily UniqueFactorizationMonoid CanonicalQuadraticSieve CenteredMomentCommonLinearSource
open CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentExceptionalMaskedSource
open CenteredMomentExceptionalAmplitudePair
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (s:Input ι)

section
variable (C:HeckeIdeal) (hC:Supported C) (R seed L:HeckeIdeal)

def normalizedColumn (z:HeckeO):ℂ:=
  (Real.sqrt <| volume s.toData:ℂ)⁻¹*sourceColumn s C hC R seed L z

theorem norm_column (hseed:seed∣C)(z:HeckeO):
    ‖normalizedColumn s C hC R seed L z‖≤
      ∑B:actualAllocations s.pools C,‖commonScalar s C R B‖*
        ‖maskedAmplitude (commonData s C R B) L z‖:=by
  unfold normalizedColumn
  rw [source_normalized s C hC R seed L hseed]
  simpa only [norm_mul] using norm_sum_le
    (Finset.univ:Finset (actualAllocations s.pools C))
    fun B=>commonScalar s C R B*maskedAmplitude (commonData s C R B) L z

end

variable (v:Input κ) (C D:HeckeIdeal) (hC:Supported C) (hD:Supported D)

theorem paired_columns
    (R seed L:HeckeIdeal)(hsC:seed∣C)(hsD:seed∣D)(rows:Finset HeckeO):
    (∑z∈rows,‖normalizedColumn s C hC R seed L z‖*‖normalizedColumn v D hD R seed L z‖)≤
      ∑B:actualAllocations s.pools C,∑E:actualAllocations v.pools D,
        ‖commonScalar s C R B‖*‖commonScalar v D R E‖*
          ∑z∈rows,‖maskedAmplitude (commonData s C R B) L z‖*
            ‖maskedAmplitude (commonData v D R E) L z‖:=by
  calc
    _≤∑z∈rows,(∑B:actualAllocations s.pools C,‖commonScalar s C R B‖*
        ‖maskedAmplitude (commonData s C R B) L z‖)*
      (∑E:actualAllocations v.pools D,‖commonScalar v D R E‖*
        ‖maskedAmplitude (commonData v D R E) L z‖):=by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul (norm_column s C hC R seed L hsC z)
        (norm_column v D hD R seed L hsD z) (norm_nonneg _)
        <| Finset.sum_nonneg fun B _=>mul_nonneg (norm_nonneg _) <| norm_nonneg _
    _=_:=by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=rows) (t:=Finset.univ)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      apply Finset.sum_congr rfl
      intro E hE
      apply Finset.sum_congr rfl
      intro z hz
      ring

theorem whole_paired_columns
    (R seed:HeckeIdeal)(hsC:seed∣C)(hsD:seed∣D)(Ds:HeckeIdeals)(rows:Finset HeckeO):
    (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
      ‖normalizedColumn s C hC R seed L z‖*‖normalizedColumn v D hD R seed L z‖)≤
      ∑B:actualAllocations s.pools C,∑E:actualAllocations v.pools D,
        ‖commonScalar s C R B‖*‖commonScalar v D R E‖*
          ∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
            ‖maskedAmplitude (commonData s C R B) L z‖*
              ‖maskedAmplitude (commonData v D R E) L z‖:=le_of_le_of_eq (Finset.sum_le_sum fun L hL=>mul_le_mul_of_nonneg_left
        (paired_columns s v C D hC hD R seed L hsC hsD rows) <| norm_nonneg _) <| by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro E hE
      apply Finset.sum_congr rfl
      intro L hL
      apply Finset.sum_congr rfl
      intro z hz
      ring

end OAI.SevenEighths.CenteredMomentCommonPairedSource
