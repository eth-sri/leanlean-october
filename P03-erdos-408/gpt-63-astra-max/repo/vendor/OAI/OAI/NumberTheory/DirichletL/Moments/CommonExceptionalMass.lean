module

public import OAI.NumberTheory.DirichletL.Moments.CommonPairedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalCost
open scoped Classical
open HeckeFamily CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentCommonRawScale
open CenteredMomentExceptionalAmplitudePair CenteredMomentAllocatedDetectorAmplitude
open CenteredMomentAllocationCost CenteredMomentCommonProfile
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s:Input ι)

def frozenProfile :ℝ:=(∏i,s.M i)*max 1 s.upper^Fintype.card ι

omit [DecidableEq ι] in
lemma frozenProfile_nonneg :0≤frozenProfile s:=by
  exact mul_nonneg (Finset.prod_nonneg fun i _=>zero_le_one.trans <| s.M_ge_one i)
    <| pow_nonneg (zero_le_one.trans <| le_max_left _ _) _

variable (C R:HeckeIdeal)

omit [DecidableEq ι] in
theorem scalar_volume_exact (B:actualAllocations s.pools C):
    ‖commonScalar s C R B‖*Real.sqrt (volume <| commonData s C R B)=
      ‖frozenCoefficient B.val C R s.ν s.W s.P‖*Real.sqrt (volume s.toData)/rawReduction B.val s.P:=by
  have hv:=volume_pos <| commonData s C R B
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  have hs:Real.sqrt (volume s.toData)=Real.sqrt (volume <| commonData s C R B)*
      Real.sqrt (rawReduction B.val s.P):=by rw [←show volume (commonData s C R B)*rawReduction B.val s.P=volume s.toData by
        rw [common_volume]
        exact raw_scale_identity B.val (alloc_ne s C B) (s.X₁*s.X₂) s.P,Real.sqrt_mul hv.le]
  rw [commonScalar,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg <| Real.sqrt_nonneg _,hs]
  have hsq:=Real.sq_sqrt hr.le
  grind

omit [DecidableEq ι] in
theorem scalar_volume_bound (hC:C≠0)(B:actualAllocations s.pools C):
    ‖commonScalar s C R B‖*Real.sqrt (volume <| commonData s C R B)≤
      frozenProfile s*Real.sqrt (volume s.toData)/𝒩 C:=by
  rw [scalar_volume_exact]
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  have hN:(0:ℝ)<Ideal.absNorm C:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC
  by_cases hz:frozenCoefficient B.val C R s.ν s.W s.P=0
  · rw [hz,norm_zero,zero_mul,zero_div]
    exact div_nonneg (mul_nonneg (frozenProfile_nonneg s) <| Real.sqrt_nonneg _) hN.le
  · have hn:=actual_reduction_norm B.val (alloc_ne s C B) C R
      (Finset.mem_filter.mp B.property).2 s.ν s.W s.P s.P_pos s.lower s.upper
      s.lower_pos s.slot_support hz |>.2
    have hc:=frozenCoefficient_norm B.val C R s.ν s.W s.P s.M s.ν_bound s.W_bound s.M_ge_one
    calc
      _ ≤ (∏i,s.M i)*Real.sqrt (volume s.toData)*(1/rawReduction B.val s.P) :=
        le_of_le_of_eq (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc <| Real.sqrt_nonneg _) hr.le) <| by ring
      _ ≤ _ :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left (div_le_div_iff₀ hr hN |>.mpr <| by simpa using hn) <| mul_nonneg
          (Finset.prod_nonneg fun i _=>zero_le_one.trans <| s.M_ge_one i) <| Real.sqrt_nonneg _) <| by unfold frozenProfile;ring

omit [DecidableEq ι] in
theorem common_slotControl (B:actualAllocations s.pools C):
    slotControl (commonData s C R B)≤slotControl s.toData:=by
  unfold slotControl
  change (∏i:liveIndices B.val,s.M i.val)*
    (∏i:liveIndices B.val,max 1 (128*max 0 (s.hi i.val)*s.M i.val))≤_
  rw [Finset.prod_coe_sort (liveIndices B.val) s.M,
    Finset.prod_coe_sort (liveIndices B.val) fun i =>max 1 <| 128*max 0 (s.hi i)*s.M i]
  apply mul_le_mul
  · exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _=>zero_le_one.trans <| s.M_ge_one i) fun i _ _=>s.M_ge_one i
  · exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _=>zero_le_one.trans <| le_max_left _ _) fun i _ _=>le_max_left _ _
  · positivity
  · exact Finset.prod_nonneg fun i _=>zero_le_one.trans <| s.M_ge_one i

end OAI.SevenEighths.CenteredMomentCommonExceptionalCost

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalMass
open scoped Classical
open HeckeFamily CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData
open CenteredMomentCommonExceptionalCost CenteredMomentCommonAllocationSum
open CenteredMomentExceptionalAmplitudePair CenteredMomentAllocatedDetectorAmplitude
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma scalar_profile_volume (s:Input ι)(C R:HeckeIdeal)(hC:C≠0)(B:actualAllocations s.pools C):
    ‖commonScalar s C R B‖*slotControl (commonData s C R B)*Real.sqrt (volume <| commonData s C R B)≤
      slotControl s.toData*frozenProfile s*Real.sqrt (volume s.toData)/𝒩 C:=le_of_eq_of_le
    (by ring)
    <| le_of_le_of_eq
      (mul_le_mul (common_slotControl s C R B) (scalar_volume_bound s C R hC B)
        (mul_nonneg (norm_nonneg _) <| Real.sqrt_nonneg _) <| slotControl_nonneg s.toData)
      <| by ring

end OAI.SevenEighths.CenteredMomentCommonExceptionalMass
