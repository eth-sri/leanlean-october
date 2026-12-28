module

public import OAI.NumberTheory.DirichletL.Moments.CommonLinearSource
public import OAI.NumberTheory.DirichletL.Moments.CommonRawCost

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonLinearNormalization

open CenteredMomentCommonLinearSource CenteredMomentCommonRadialData CenteredMomentCommonRawScale CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentExceptionalMaskedSource CenteredMomentExceptionalAmplitudePair CanonicalQuadraticSieve

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι) (C : Ideal O)

section
variable (R : Ideal O) (B : actualAllocations s.pools C)

def commonScalar :=
  (Real.sqrt (rawReduction B.val s.P):ℂ)⁻¹*frozenCoefficient B.val C R s.ν s.W s.P

omit [DecidableEq ι] in
theorem common_volume:
    volume (commonData s C R B)=remainingRaw B.val (s.X₁*s.X₂) s.P:=by
  dsimp only [volume,commonData,remainingRaw,plainNorm]
  ring

end

theorem source_normalized(hC:Supported C)(R seed L)
    (hseed:seed∣C)(z):
    (Real.sqrt (volume s.toData):ℂ)⁻¹*sourceColumn s C hC R seed L z=
      ∑B:actualAllocations s.pools C,commonScalar s C R B*maskedAmplitude (commonData s C R B) L z :=by
  rw [source_column_allocation s C hC R seed L hseed z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [live_column_rectangle]
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  unfold commonScalar maskedAmplitude
  change (Real.sqrt (volume s.toData):ℂ)⁻¹*(_*_) =
    (Real.sqrt (rawReduction B.val s.P):ℂ)⁻¹*_ *
      ((Real.sqrt (volume (commonData s C R B)):ℂ)⁻¹*_)
  rw [show Real.sqrt (volume s.toData)=Real.sqrt (volume (commonData s C R B))* Real.sqrt (rawReduction B.val s.P) by
      rw [←show volume (commonData s C R B)*rawReduction B.val s.P=volume s.toData by
rw [common_volume]
exact raw_scale_identity B.val (alloc_ne s C B) (s.X₁*s.X₂) s.P,Real.sqrt_mul (volume_pos (commonData s C R B)).le],Complex.ofReal_mul,mul_inv_rev]
  ring
