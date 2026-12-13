module

public import OAI.NumberTheory.DirichletL.Moments.AllocatedCenteredCapped
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformTests

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude
open scoped Classical
open HeckeFamily CenteredMomentEligibleEnergy CenteredMomentDivisorAllocation
open CenteredMomentDivisorRaw CenteredMomentDivisorRows
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s:Data ι)

def amplitude (D:HeckeIdeal)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) (z:HeckeO):ℂ:=
  (Real.sqrt <| s.X₁*s.X₂*∏i,s.P i:ℂ)⁻¹*
    allocatedRectangle s.η s.m s.A z s.t s.slots s.coefficient D a s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂

def slotControl :ℝ:=
  (∏i,s.M i)*(∏i,max 1 (128*max 0 (s.hi i)*s.M i))

omit [DecidableEq ι] in
lemma slotControl_nonneg :0≤slotControl s:=by
  unfold slotControl
  exact mul_nonneg (Finset.prod_nonneg fun i _=>(zero_le_one.trans <| s.M_ge_one i))
    <| Finset.prod_nonneg fun i _=>zero_le_one.trans <| le_max_left _ _

lemma slot_product_bound (D:HeckeIdeal)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))):
    (∏i∈frozenIndices D a,s.M i)*(∏i:liveIndices D a,128*max 0 (s.hi i)*s.M i)≤slotControl s:=by
  have hf:(∏i∈frozenIndices D a,s.M i)≤∏i,s.M i:=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _=>zero_le_one.trans <| s.M_ge_one i) fun i _ _=>s.M_ge_one i
  have hl:(∏i:liveIndices D a,128*max 0 (s.hi i)*s.M i)≤∏i,max 1 (128*max 0 (s.hi i)*s.M i):=by
    have he := Finset.prod_coe_sort (liveIndices D a) fun i:ι=>128*max 0 (s.hi i)*s.M i
    rw [he]
    apply Finset.prod_le_prod₀ (fun i _=>mul_nonneg (mul_nonneg (by norm_num) <| le_max_left _ _)
      <| zero_le_one.trans <| s.M_ge_one i) (fun i _=>le_max_right 1 _) |>.trans
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _=>zero_le_one.trans <| le_max_left _ _) fun i _ _=>le_max_left _ _
  exact mul_le_mul hf hl (Finset.prod_nonneg fun i _=>mul_nonneg (mul_nonneg (by norm_num) <| le_max_left _ _) <| zero_le_one.trans <| s.M_ge_one i)
    <| Finset.prod_nonneg fun i _=>zero_le_one.trans <| s.M_ge_one i

omit [DecidableEq ι] in
lemma coefficient_support (i:ι) (I:HeckeIdeal) (hI:s.coefficient i I≠0):
    𝒩 I≤max 0 (s.hi i)*s.P i:=by
  have hw:s.W i (𝒩 I/s.P i)≠0:=right_ne_zero_of_mul hI
  exact div_le_iff₀ (s.P_pos i) |>.mp <| s.support i hw |>.2.trans <| le_max_right _ _

end OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude
