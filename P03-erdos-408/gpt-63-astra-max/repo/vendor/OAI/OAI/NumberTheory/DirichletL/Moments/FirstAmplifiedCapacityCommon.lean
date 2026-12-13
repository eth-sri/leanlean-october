module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacityRadius
public import OAI.NumberTheory.DirichletL.Moments.SecondCapacitySourceShift
public import OAI.NumberTheory.DirichletL.Energy.DeletedChildCapacity

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedCapacitySource
open scoped Classical
open HeckeFamily CenteredMomentSourceLiveColumn CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentCommonRawScale
open CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps
variable {ι:Type*}[Fintype ι]

theorem frozen_reduction_log (s:Input ι)(C R:HeckeIdeal)(B:actualAllocations s.pools C)
    (Z:ℝ)(hZ:1<Z)(hne:frozenCoefficient B.val C R s.ν s.W s.P≠0):
    Real.logb Z (rawReduction B.val s.P)-Real.logb Z 𝒩 C≤
      -(Fintype.card ι:ℝ)*Real.logb Z (min 1 s.lower) := by
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  have ha :=lt_min zero_lt_one s.lower_pos
  have hl:=Real.logb_le_logb_of_le hZ (mul_pos (pow_pos ha _) hr) (actual_reduction_norm B.val (alloc_ne s C B) C R (allocation_product s C B)
    s.ν s.W s.P s.P_pos s.lower s.upper s.lower_pos s.slot_support hne).1
  rw [Real.logb_mul (pow_pos ha _).ne' hr.ne',Real.logb_pow] at hl
  nlinarith

theorem inherited_affine_parent (s:Input ι)(C _R:HeckeIdeal)(B:actualAllocations s.pools C)
    (Z κ M:ℝ)(hZ:1<Z)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hcap:CenteredMomentEnergyBands.length Z s.X₁+
      CenteredMomentEnergyBands.length Z s.X₂+6*κ*(∑i,Real.logb Z (s.P i))≤M):
    Real.logb Z (volume s)+(6*κ-1)*
      (∑i:CenteredMomentCommonProfile.liveIndices B.val,Real.logb Z (s.P i))≤M := by
  have hp:=CenteredMomentEnergyInputParentCapacity.input_affine_capacity s Z κ M hZ hcap
  have hs:=CenteredMomentAllocatedChildCapacity.common_slot_logs_le s C B Z hZ hP
  nlinarith

end OAI.SevenEighths.CenteredMomentFirstAmplifiedCapacitySource

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedCapacityCommon
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentAmplificationChildInput
open CenteredMomentAmplificationChildSourceCaps CenteredMomentSourceLiveColumn
open CenteredMomentSecondCapacitySourceShift CenteredMomentSecondPhysicalBlock
open CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondRadicalBudget CenteredMomentSecondExceptionalFamily
open CenteredMomentSecondNonexceptionalScalar CenteredMomentCommonHeightEnvelope
open CenteredMomentSectorLocalization CenteredMomentAllocatedChildCapacity CenteredMomentFirstScale
variable {ι:Type*}[Fintype ι]

def envelopeRef (qref:ℝ)(C D:HeckeIdeal)(U:Finset <| CommonIndex C D)(n:Fin 4→ℤ):ℝ:=
  (fixedFactor:ℝ)*qref*(∏P∈U,P.val).absNorm*
    ⟮nonunitFrequencyGenerator C D U⟯.absNorm*dyadicScale (n 1)

def ratioPenalty (n:Fin 4→ℤ):ℝ:=
  max 1 <| 1/(dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))

lemma envelope_pos (qref:ℝ)(hq:0<qref)(C D:HeckeIdeal)(hC:Supported C)
    (U:Finset <| CommonIndex C D)(n:Fin 4→ℤ):0<envelopeRef qref C D U n:=by
  have hf:0<(fixedFactor:ℝ):=by exact_mod_cast fixedFactor_pos
  have hu:=CenteredMomentSecondPhysicalLedger.common_product_pos C D hC U
  have hv:=norm_pos ⟮nonunitFrequencyGenerator C D U⟯
    <| Ideal.span_singleton_eq_bot.not.mpr <| nonunitFrequencyGenerator_ne_zero C D hC U
  have hn:=dyadicScale_pos <| n 1
  unfold envelopeRef
  positivity

lemma adjusted_log (Z qref:ℝ)(hq:0<qref)(C D:HeckeIdeal)(hC:Supported C)
    (U:Finset <| CommonIndex C D)(n:Fin 4→ℤ):
    Real.logb Z (adjustedEnvelopeRef qref C D U n)=
      Real.logb Z (envelopeRef qref C D U n)+Real.logb Z (ratioPenalty n):=Real.logb_mul (envelope_pos qref hq C D hC U n).ne'
    (lt_of_lt_of_le zero_lt_one <| le_max_left _ _).ne'

section
variable (s:Input ι) (υ:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C D R0:HeckeIdeal)
  (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
include hCD

theorem common_raw_reference_shift
    (B:actualAllocations s.pools C)(hB:frozenCoefficient B.val C R0 s.ν s.W s.P≠0)
    (U:Finset <| CommonIndex C D)(R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)
    (K a Z qref:ℝ)(n:Fin 4→ℤ)(hq:0<qref)(hK:0<K)(ha:0<a)(hZ:1<Z)
    (hlower:∀I:HeckeIdeal,β I≠0→a*volume s≤𝒩 I)
    (hne:physicalBlock υ t S β C D hC hD U R rows W K n≠0):
    Real.logb Z (preVolume <| commonData (withHeight s υ t) C R0 B)-
      Real.logb Z (envelopeRef qref C D U n)≤
      Real.logb Z K-Real.logb Z qref-Real.logb Z (volume s)+
        Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
        (Fintype.card ι:ℝ)*Real.logb Z (max 1 s.upper)+Real.logb Z (ratioPenalty n) := by
  have hg:=actual_capacity_shift_reference υ t S β C D hC hD hCD U R rows W K
    (volume s) a Z qref n hq hK (volume_pos s) ha hZ hlower hne
  have hu:=common_volume_le (Fintype.card ι) (max 1 s.upper) (le_max_left _ _) s
    le_rfl (le_max_right _ _) C R0 B υ t hB
  have hc:=norm_pos C hC.1
  have hl:=Real.logb_le_logb_of_le hZ (volume_pos <| child s C R0 B υ t) hu
  have hb:0<max 1 s.upper:=lt_of_lt_of_le zero_lt_one <| le_max_left _ _
  rw [Real.logb_div (mul_pos (pow_pos hb _) <| volume_pos s).ne' hc.ne',
    Real.logb_mul (pow_pos hb _).ne' (volume_pos s).ne',Real.logb_pow] at hl
  rw [adjusted_log Z qref hq C D hC U n,Real.logb_div (volume_pos s).ne' hc.ne'] at hg
  have he:preVolume (commonData (withHeight s υ t) C R0 B)=volume (child s C R0 B υ t):=rfl
  rw [he]
  linarith

theorem common_raw_reference_shift_right
    (B:actualAllocations s.pools D)(hB:frozenCoefficient B.val D R0 s.ν s.W s.P≠0)
    (U:Finset <| CommonIndex C D)(R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)
    (K a Z qref:ℝ)(n:Fin 4→ℤ)(hq:0<qref)(hK:0<K)(ha:0<a)(hZ:1<Z)
    (hlower:∀I:HeckeIdeal,β I≠0→a*volume s≤𝒩 I)
    (hne:physicalBlock υ t S β C D hC hD U R rows W K n≠0):
    Real.logb Z (preVolume <| commonData (withHeight s υ t) D R0 B)-
      Real.logb Z (envelopeRef qref C D U n)≤
      Real.logb Z K-Real.logb Z qref-Real.logb Z (volume s)+
        Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
        (Fintype.card ι:ℝ)*Real.logb Z (max 1 s.upper)+Real.logb Z (ratioPenalty n) := by
  have hg:=actual_capacity_shift_reference_right υ t S β C D hC hD hCD U R rows W K
    (volume s) a Z qref n hq hK (volume_pos s) ha hZ hlower hne
  have hu:=common_volume_le (Fintype.card ι) (max 1 s.upper) (le_max_left _ _) s
    le_rfl (le_max_right _ _) D R0 B υ t hB
  have hc:=norm_pos D hD.1
  have hl:=Real.logb_le_logb_of_le hZ (volume_pos <| child s D R0 B υ t) hu
  have hb:0<max 1 s.upper:=lt_of_lt_of_le zero_lt_one <| le_max_left _ _
  rw [Real.logb_div (mul_pos (pow_pos hb _) <| volume_pos s).ne' hc.ne',
    Real.logb_mul (pow_pos hb _).ne' (volume_pos s).ne',Real.logb_pow] at hl
  rw [adjusted_log Z qref hq C D hC U n,Real.logb_div (volume_pos s).ne' hc.ne'] at hg
  have he:preVolume (commonData (withHeight s υ t) D R0 B)=volume (child s D R0 B υ t):=rfl
  rw [he]
  linarith

end

theorem actual_width_le_reference {η:Character}{C D:HeckeIdeal}{hC:Supported C}{hD:Supported D}
    {U:Finset <| CommonIndex C D}{τ:RayFourExpansion.RayCharacter→Character}
    (hf:Family η C D hC hD U τ)(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)
    (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(hK:0<K)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)
    (qref Z:ℝ)(hq:(η.modulus.absNorm:ℝ)≤qref)(hZ:1<Z)(χ:RayFourExpansion.RayCharacter):
    Real.logb Z (τ χ |>.modulus.absNorm:ℝ)+Real.logb Z (dyadicScale <| n 1)≤
      Real.logb Z (envelopeRef qref C D U n) := by
  have hqpos:=norm_pos (τ χ).modulus (τ χ).modulus_ne_bot
  have he:=family_child_envelope hf t S β R rows W K hK n hne χ
  have hb:childEnvelope η C D U n≤envelopeRef qref C D U n:=by
    unfold childEnvelope envelopeRef
    gcongr
    exact dyadicScale_pos _ |>.le
  have hh:=Real.logb_le_logb_of_le hZ (mul_pos hqpos <| dyadicScale_pos _) <| he.trans hb
  rwa [Real.logb_mul hqpos.ne' (dyadicScale_pos _).ne'] at hh

end OAI.SevenEighths.CenteredMomentFirstAmplifiedCapacityCommon
