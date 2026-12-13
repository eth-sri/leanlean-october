module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacityCommon

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondInputCapacitySource
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
open CenteredMomentFirstPhysicalSourceSupport CenteredMomentOriginalCommonHarmonic
variable {ι:Type*}[Fintype ι]

local instance {κ:Type*}:DecidableEq κ:=Classical.decEq _

variable (N:ℕ) (slotLower plainLower:ℝ)

def lowerFactor :ℝ:=
  min 1 slotLower^N*plainLower^2

variable (hs:0<slotLower) (hp:0<plainLower)
include hs hp

lemma lowerFactor_pos :
    0<lowerFactor N slotLower plainLower:=by unfold lowerFactor;positivity

theorem actual_lower_support
    (s:Input ι)(hc:Fintype.card ι≤N)(hlo:slotLower≤s.lower)
    (hW₁:∀x,s.W₁ x≠0→plainLower≤x)(hW₂:∀x,s.W₂ x≠0→plainLower≤x)
    (R seed I:HeckeIdeal)(hne:coefficient s R seed I≠0):
    lowerFactor N slotLower plainLower*volume s≤𝒩 I:=by
  have hm :=lt_min zero_lt_one hs |>.le
  have hprod:min 1 slotLower^N≤∏i,s.lo i:=by
    apply pow_le_pow_of_le_one hm (min_le_left _ _) hc |>.trans
    have hh:=Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _:ι=>min 1 slotLower)
      (g:=s.lo) (fun _ _=>hm)
      fun i _=>min_le_right _ _ |>.trans <| hlo.trans <| s.lower_le i
    simpa only [Finset.prod_const,Finset.card_univ] using hh
  have hh:=original_column_lower s R seed I plainLower plainLower hp.le hp.le hW₁ hW₂ hne
  change (∏i,s.lo i)*plainLower*plainLower*volume s≤𝒩 I at hh
  apply le_trans _ hh
  unfold lowerFactor
  nlinarith [mul_le_mul_of_nonneg_right hprod (mul_nonneg (sq_nonneg plainLower) (volume_pos s).le)]

end OAI.SevenEighths.CenteredMomentSecondInputCapacitySource
