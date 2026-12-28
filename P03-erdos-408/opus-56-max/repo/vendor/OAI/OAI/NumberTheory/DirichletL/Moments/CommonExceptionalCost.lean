module

public import OAI.NumberTheory.DirichletL.Moments.CommonPairedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalCost

open CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentCommonRawScale CenteredMomentExceptionalAmplitudePair CenteredMomentAllocatedDetectorAmplitude CenteredMomentCommonProfile

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι)

def frozenProfile :=(∏i,s.M i)* max 1 s.upper ^Fintype.card ι

omit [DecidableEq ι] in
lemma frozenProfile_nonneg:0≤frozenProfile s:=by
  unfold frozenProfile
  exact mul_nonneg (Finset.prod_nonneg (fun i _=>zero_le_one.trans (s.M_ge_one i)))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

variable (C R : Ideal O) (B : actualAllocations s.pools C)

omit [DecidableEq ι] in
theorem scalar_volume_exact:
    ‖commonScalar s C R B‖*Real.sqrt (volume (commonData s C R B))=
      ‖frozenCoefficient B.val C R s.ν s.W s.P‖*Real.sqrt (volume s.toData)/rawReduction B.val s.P:=by
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  rw [commonScalar,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),show Real.sqrt (volume s.toData)=Real.sqrt (volume (commonData s C R B))* Real.sqrt (rawReduction B.val s.P) by rw [←show volume (commonData s C R B)*rawReduction B.val s.P=volume s.toData by
        rw [common_volume]
        exact raw_scale_identity B.val (alloc_ne s C B) (s.X₁*s.X₂) s.P,Real.sqrt_mul (volume_pos (commonData s C R B)).le]]
  grind

omit [DecidableEq ι] in
theorem common_slotControl:
    slotControl (commonData s C R B)≤slotControl s.toData:=by
  unfold slotControl
  change (∏i:liveIndices B.val,s.M i.val)*
    ∏i:liveIndices B.val,max 1 (128*max 0 (s.hi i.val)*s.M i.val) ≤_
  rw [Finset.prod_coe_sort (liveIndices B.val) s.M,
    Finset.prod_coe_sort (liveIndices B.val) (fun i=>max 1 (128*max 0 (s.hi i)*s.M i))]
  apply mul_le_mul
  · exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _=>zero_le_one.trans (s.M_ge_one i)) (fun i _ _=>s.M_ge_one i)
  · exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _=>zero_le_one.trans (le_max_left _ _)) (fun i _ _=>le_max_left _ _)
  · positivity
  · exact Finset.prod_nonneg (fun i _=>zero_le_one.trans (s.M_ge_one i))
