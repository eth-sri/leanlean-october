module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacitySource
public import OAI.NumberTheory.DirichletL.Moments.FirstSecondCapacityDefect

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstAmplifiedCapacityCommon

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentSourceLiveColumn CenteredMomentSecondCapacitySourceShift CenteredMomentSecondPhysicalBlock CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentSecondRadicalBudget CenteredMomentSecondExceptionalFamily CenteredMomentSecondNonexceptionalScalar CenteredMomentCommonHeightEnvelope CenteredMomentSectorLocalization CenteredMomentAllocatedChildCapacity CenteredMomentFirstScale

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι]

def envelopeRef (qref)(C D:Ideal O)(U)(n:Fin 4→ℤ) :=
  fixedFactor *qref*(∏P∈U,P.val).absNorm*
    (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm*dyadicScale (n 1)

def ratioPenalty (n:Fin 4→ℤ) :=
  max 1 (1/(dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3))))

lemma envelope_pos (qref)(hq:0<qref)(C D:Ideal O)(hC:Supported C)
    (U)(n):0<envelopeRef qref C D U n :=by
  have hf:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
  have hu:=CenteredMomentSecondPhysicalLedger.common_product_pos C D hC U
  have hv:=norm_pos (Ideal.span {nonunitFrequencyGenerator C D U})
    (Ideal.span_singleton_eq_bot.not.mpr (nonunitFrequencyGenerator_ne_zero C D hC U))
  have hn:=dyadicScale_pos (n 1)
  unfold envelopeRef
  positivity

lemma adjusted_log (Z qref)(hq:0<qref)(C D:Ideal O)(hC:Supported C)
    (U)(n):
    Real.logb Z (adjustedEnvelopeRef qref C D U n)=
      Real.logb Z (envelopeRef qref C D U n)+Real.logb Z (ratioPenalty n) :=Real.logb_mul (envelope_pos qref hq C D hC U n).ne'
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

section
variable (s : Input ι) (υ : Character) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (C D R0 : Ideal O) (hC : Supported C) (hD : Supported D) (hCD : primeSupport C=primeSupport D)
include hCD

theorem common_raw_reference_shift
    (B:actualAllocations s.pools C)(hB:frozenCoefficient B.val C R0 s.ν s.W s.P≠0)
    (U)(R)(rows:Finset O)(W)
    (K a Z qref)(n)(hq:0<qref)(hK:0<K)(ha:0<a)(hZ:1<Z)
    (hlower:∀I,β I≠0→a*volume s≤ I.absNorm)
    (hne:physicalBlock υ t S β C D hC hD U R rows W K n≠0):
    Real.logb Z (preVolume (commonData (withHeight s υ t) C R0 B))-
      Real.logb Z (envelopeRef qref C D U n)≤
      Real.logb Z K-Real.logb Z qref-Real.logb Z (volume s)+
        Real.logb Z (4/(fixedFactor *a^2))+
        Fintype.card ι *Real.logb Z (max 1 s.upper)+Real.logb Z (ratioPenalty n) := by
  have hg:=actual_capacity_shift_reference υ t S β C D hC hD hCD U R rows W K
    (volume s) a Z qref n hq hK (volume_pos s) ha hZ hlower hne
  have hu:=common_volume_le (Fintype.card ι) (max 1 s.upper) (le_max_left _ _) s
    le_rfl (le_max_right _ _) C R0 B υ t hB
  have hc:=norm_pos C hC.1
  have hl:=Real.logb_le_logb_of_le hZ (volume_pos (child s C R0 B υ t)) hu
  have hb:0<max 1 s.upper:=by positivity
  rw [Real.logb_div (mul_pos (pow_pos hb _) (volume_pos s)).ne' hc.ne',
    Real.logb_mul (pow_pos hb _).ne' (volume_pos s).ne',Real.logb_pow] at hl
  rw [adjusted_log Z qref hq C D hC U n,Real.logb_div (volume_pos s).ne' hc.ne'] at hg
  have he:preVolume (commonData (withHeight s υ t) C R0 B)=volume (child s C R0 B υ t):=rfl
  grind

theorem common_raw_reference_shift_right
    (B:actualAllocations s.pools D)(hB:frozenCoefficient B.val D R0 s.ν s.W s.P≠0)
    (U)(R)(rows:Finset O)(W)
    (K a Z qref)(n)(hq:0<qref)(hK:0<K)(ha:0<a)(hZ:1<Z)
    (hlower:∀I,β I≠0→a*volume s≤ I.absNorm)
    (hne:physicalBlock υ t S β C D hC hD U R rows W K n≠0):
    Real.logb Z (preVolume (commonData (withHeight s υ t) D R0 B))-
      Real.logb Z (envelopeRef qref C D U n)≤
      Real.logb Z K-Real.logb Z qref-Real.logb Z (volume s)+
        Real.logb Z (4/(fixedFactor *a^2))+
        Fintype.card ι *Real.logb Z (max 1 s.upper)+Real.logb Z (ratioPenalty n) := by
  have hg:=actual_capacity_shift_reference_right υ t S β C D hC hD hCD U R rows W K
    (volume s) a Z qref n hq hK (volume_pos s) ha hZ hlower hne
  have hu:=common_volume_le (Fintype.card ι) (max 1 s.upper) (le_max_left _ _) s
    le_rfl (le_max_right _ _) D R0 B υ t hB
  have hc:=norm_pos D hD.1
  have hl:=Real.logb_le_logb_of_le hZ (volume_pos (child s D R0 B υ t)) hu
  have hb:0<max 1 s.upper:=by positivity
  rw [Real.logb_div (mul_pos (pow_pos hb _) (volume_pos s)).ne' hc.ne',
    Real.logb_mul (pow_pos hb _).ne' (volume_pos s).ne',Real.logb_pow] at hl
  rw [adjusted_log Z qref hq C D hC U n,Real.logb_div (volume_pos s).ne' hc.ne'] at hg
  have he:preVolume (commonData (withHeight s υ t) D R0 B)=volume (child s D R0 B υ t):=rfl
  grind

end

theorem actual_width_le_reference {η }{C D:Ideal O}{hC:Supported C}{hD:Supported D}
    {U }{τ }
    (hf:Family η C D hC hD U τ)(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (R)(rows:Finset O)(W)(K)(hK:0<K)(n)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)
    (qref Z:ℝ)(hq:(η.modulus.absNorm:ℝ)≤qref)(hZ:1<Z)(χ):
    Real.logb Z ((τ χ).modulus.absNorm:ℝ)+Real.logb Z (dyadicScale (n 1))≤
      Real.logb Z (envelopeRef qref C D U n) := by
  have hqpos:=norm_pos (τ χ).modulus (τ χ).modulus_ne_bot
  have hh:=Real.logb_le_logb_of_le hZ (mul_pos hqpos (dyadicScale_pos _)) ((show ((τ χ).modulus.absNorm:ℝ)*dyadicScale (n 1)≤childEnvelope η C D U n by
      have hh := (hf.physical_budget t S β R rows W K hK n hne χ).1
      exact mul_le_mul_of_nonneg_right (by
          have hhcast : (τ χ).modulus.absNorm ≤
              (η.modulus.absNorm:ℝ)*fixedFactor*(∏P∈U,P.val).absNorm*
                (Ideal.span {nonunitFrequencyGenerator C D U}).absNorm := by exact_mod_cast hh
          linarith) (dyadicScale_pos _).le).trans (show childEnvelope η C D U n≤envelopeRef qref C D U n by
      unfold childEnvelope envelopeRef
      gcongr
      exact (dyadicScale_pos _).le))
  rwa [Real.logb_mul hqpos.ne' (dyadicScale_pos _).ne'] at hh
