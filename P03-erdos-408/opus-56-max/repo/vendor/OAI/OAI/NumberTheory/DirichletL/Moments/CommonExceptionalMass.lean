module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalCost

public section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalMass

open CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData CenteredMomentCommonExceptionalCost CenteredMomentCommonAllocationSum CenteredMomentExceptionalAmplitudePair CenteredMomentAllocatedDetectorAmplitude

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma scalar_profile_volume (s:Input ι)(C R)(hC:C≠0)(B):
    ‖commonScalar s C R B‖*slotControl (commonData s C R B)*Real.sqrt (volume (commonData s C R B))≤
      slotControl s.toData*frozenProfile s*Real.sqrt (volume s.toData)/(Ideal.absNorm C:ℝ) :=by
  calc
    _=_:=by ring
    _≤_:=
      mul_le_mul (common_slotControl s C R B) (show ‖commonScalar s C R B‖*Real.sqrt (volume (commonData s C R B))≤ frozenProfile s*Real.sqrt (volume s.toData)/(Ideal.absNorm C:ℝ) by
          rw [scalar_volume_exact]
          have hr:=OAI.SevenEighths.CenteredMomentCommonRawScale.rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
          have hN:(0:ℝ)<Ideal.absNorm C:=by
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC)
          by_cases hz:OAI.SevenEighths.CenteredMomentSourceLiveColumn.frozenCoefficient B.val C R s.ν s.W s.P=0
          · rw [hz,norm_zero,zero_mul,zero_div]
            exact div_nonneg (mul_nonneg (frozenProfile_nonneg s) (Real.sqrt_nonneg _)) hN.le
          · calc
              _≤_:=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (OAI.SevenEighths.CenteredMomentAllocationCost.frozenCoefficient_norm B.val C R s.ν s.W s.P s.M s.ν_bound s.W_bound s.M_ge_one) (Real.sqrt_nonneg _)) hr.le
              _= (∏i,s.M i)*Real.sqrt (volume s.toData) *(1/OAI.SevenEighths.CenteredMomentCommonRawScale.rawReduction B.val s.P):=by ring
              _≤_:=
                mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hr hN).mpr (by simpa using (OAI.SevenEighths.CenteredMomentCommonRawScale.actual_reduction_norm B.val (alloc_ne s C B) C R
                        (Finset.mem_filter.mp B.property).2 s.ν s.W s.P s.P_pos s.lower s.upper
                        s.lower_pos s.slot_support hz).2)) (mul_nonneg
                  (Finset.prod_nonneg (fun i _=>zero_le_one.trans (s.M_ge_one i))) (Real.sqrt_nonneg _))
              _=_:=by unfold frozenProfile;ring)
        (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (slotControl_nonneg s.toData)
    _=_:=by ring
