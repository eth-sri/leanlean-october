module

public import OAI.NumberTheory.DirichletL.Moments.CommonAllocation
public import OAI.NumberTheory.DirichletL.Moments.FirstSectors
public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMassUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonAllocationBox
open scoped Classical
open CenteredMomentCommonAllocation CenteredMomentSupport CenteredMomentCommonSectors
open CenteredMomentFirstSectors IdealMobiusDivisorSum
variable {ι : Type*} [Fintype ι]

variable (S : ι → EisIdeals)

section
variable (C : EisIdeal) (B : ι → EisIdeal)

def sourceFiber :
    Finset (ι → EisIdeal) :=
  Fintype.piFinset S |>.filter fun v => ∀ i,supportExtract (v i) (primeSupport C)=B i

def residualBoxes (hB : ∀ i,B i≠0) : Finset (ι → EisIdeal) :=
  Fintype.piFinset fun i => residualPool (B i) (hB i) (S i) |>.filter <| IsCoprime C

end

variable (hS : ∀ i,∀ I∈S i,I≠0) (C : EisIdeal) (hC : C≠0) (B : ι → EisIdeal) (hB : ∀ i,B i≠0)
  (hBs : ∀ i,primeSupport (B i)⊆primeSupport C)
include hS hC hBs

theorem residualBoxes_image :
    (residualBoxes S C B hB).image (fun v i => B i*v i)=sourceFiber S C B := by
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have hui := Fintype.mem_piFinset.mp hu
    apply Finset.mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_residualPool (B i) (hB i) (S i) _ |>.mp (Finset.mem_filter.mp <| hui i).1
    · intro i
      have hp := Finset.mem_filter.mp <| hui i
      have hu0 := right_ne_zero_of_mul <| hS i _ <| mem_residualPool (B i) (hB i) (S i) _ |>.mp hp.1
      rw [supportExtract_mul _ _ (hB i) hu0,supportExtract_of_subset _ (hB i) _ <| hBs i,
        supportExtract_of_disjoint _ _ (IdealCoprimeSieveOperator.primeSupport_disjoint_iff hC hu0 |>.mpr hp.2).symm,mul_one]
  · intro hv
    obtain ⟨hv,hvB⟩ := Finset.mem_filter.mp hv
    have hvi := Fintype.mem_piFinset.mp hv
    let u := fun i => supportResidual (v i) <| primeSupport C
    have hi (i : ι) : B i*u i=v i := by
      rw [← hvB i]
      exact support_reconstruct _ (hS i _ <| hvi i) _
    refine Finset.mem_image.mpr ⟨u,?_,funext hi⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_filter.mpr
    constructor
    · simp [*]
    · exact residual_factor_coprime C (v i) hC

theorem sourceFiber_sum (F : (ι → EisIdeal) → ℂ) :
    (∑ v∈sourceFiber S C B,F v)=
      ∑ u∈residualBoxes S C B hB,F (fun i => B i*u i) := by
  rw [← residualBoxes_image S hS C hC B hB hBs,Finset.sum_image]
  intro u hu v hv he
  funext i
  exact mul_left_cancel₀ (hB i) <| congrFun he i

theorem sourceFiber_product_sum (hprod : ∏ i,B i=C)
    (a : EisIdeal) (F : (ι → EisIdeal) → ℂ) :
    (∑ v∈sourceFiber S C B,if (∏ i,v i)=C*a then F v else 0)=
      ∑ u∈residualBoxes S C B hB,if (∏ i,u i)=a then F fun i => B i*u i else 0 := by
  rw [sourceFiber_sum S hS C hC B hB hBs]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [Finset.prod_mul_distrib,hprod,mul_right_inj' hC]

end OAI.SevenEighths.CenteredMomentCommonAllocationBox

namespace OAI.SevenEighths.CenteredMomentCommonAllocationSum
open scoped Classical
open CenteredMomentCommonAllocation CenteredMomentCommonAllocationBox CenteredMomentSupport
open IdealMobiusDivisorSum
variable {ι : Type*} [Fintype ι]

section
variable (S : ι → EisIdeals)

section
variable (C : EisIdeal)

def allocationLabels : Finset (ι → EisIdeal) :=
  Fintype.piFinset S |>.image fun v i => supportExtract (v i) <| primeSupport C

def actualAllocations : Finset (ι → EisIdeal) :=
  allocationLabels S C |>.filter fun B => ∏ i,B i=C

theorem allocation_data (B : ι → EisIdeal) (hB : B∈allocationLabels S C) :
    (∀ i,B i≠0) ∧ (∀ i,primeSupport (B i)⊆primeSupport C) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hB
  refine ⟨fun i => supportExtract_ne_zero _ _,?_⟩
  intro i
  rw [supportExtract_support]
  exact Finset.inter_subset_right

theorem sum_source_fibers (F : (ι → EisIdeal) → ℂ) :
    (∑ v∈Fintype.piFinset S,F v)=∑ B∈allocationLabels S C,∑ v∈sourceFiber S C B,F v := by
  have hh := Finset.sum_fiberwise_of_maps_to (s:=Fintype.piFinset S) (t:=allocationLabels S C)
    (g:=fun v i => supportExtract (v i) <| primeSupport C)
    (fun v hv => Finset.mem_image.mpr ⟨v,hv,rfl⟩) F
  symm
  convert hh using 1
  apply Finset.sum_congr rfl
  intro B hB
  congr 1

end

section
variable (hS : ∀ i,∀ I∈S i,I≠0) (C a : EisIdeal) (hC : C≠0) (ha : a≠0) (hCa : IsCoprime C a)
  (F : (ι → EisIdeal) → ℂ)
include hC ha hCa

theorem sum_actual_allocations :
    (∑ v∈Fintype.piFinset S,if (∏ i,v i)=C*a then F v else 0)=
      ∑ B∈actualAllocations S C,
        ∑ v∈sourceFiber S C B,if (∏ i,v i)=C*a then F v else 0 := by
  rw [sum_source_fibers S C]
  symm
  apply Finset.sum_filter_of_ne
  intro B hB hn
  obtain ⟨v,hv,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have he := tuple_products v C a hC ha hCa (by
    by_contra hh
    exact hne <| ite_eq_right hh) |>.1
  simpa only [Finset.mem_filter.mp hv |>.2] using he

include hS in
theorem original_coefficient_allocated :
    (∑ v∈Fintype.piFinset S,if (∏ i,v i)=C*a then F v else 0)=
      ∑ B : actualAllocations S C,
        ∑ u∈residualBoxes S C B
          (allocation_data S C B (Finset.mem_filter.mp B.property).1).1,
          if (∏ i,u i)=a then F fun i => B.val i*u i else 0 := by
  rw [sum_actual_allocations S C a hC ha hCa F,
    ← Finset.sum_coe_sort (actualAllocations S C)
    fun B => ∑ v∈sourceFiber S C B,if (∏ i,v i)=C*a then F v else 0]
  apply Finset.sum_congr rfl
  intro B hB
  exact sourceFiber_product_sum S hS C hC B
    (allocation_data S C B (Finset.mem_filter.mp B.property).1).1
    (allocation_data S C B (Finset.mem_filter.mp B.property).1).2
    (Finset.mem_filter.mp B.property).2 a F

end

theorem actualAllocations_card (C : EisIdeal) (hC : C≠0) :
    (actualAllocations S C).card≤(idealDivisors C).card^Fintype.card ι := by
  let f (B : actualAllocations S C) : ι → idealDivisors C := fun i => ⟨B.val i,by
    apply mem_idealDivisors hC |>.mpr
    have hh := Finset.dvd_prod_of_mem B.val <| Finset.mem_univ i
    rw [Finset.mem_filter.mp B.property |>.2] at hh
    exact hh⟩
  simpa only [Fintype.card_coe,Fintype.card_fun] using Fintype.card_le_of_injective f <| by
    intro B D he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val <| congrFun he i

end

theorem actualAllocations_small_power [Nonempty ι] (ε : ℝ) (hε : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ (S : ι → EisIdeals) (C : EisIdeal),C≠0 →
      (actualAllocations S C |>.card:ℝ)≤D*𝒩 C^ε := by
  have hr : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let δ := ε/(Fintype.card ι:ℝ)
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ <| div_pos hε hr
  refine ⟨D^Fintype.card ι,pow_pos hD _,?_⟩
  intro S C hC
  exact le_trans
    (by exact_mod_cast actualAllocations_card S C hC)
    <| le_of_le_of_eq
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv C hC) _)
      <| by rw [mul_pow,← Real.rpow_mul_natCast <| Nat.cast_nonneg _,show δ*(Fintype.card ι:ℝ)=ε by dsimp only [δ];field_simp]

end OAI.SevenEighths.CenteredMomentCommonAllocationSum

namespace OAI.SevenEighths.CenteredMomentCommonProfile
open scoped Classical
open ActualEisensteinCubic CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

def liveIndices (B : Tuple ι) : Finset ι := Finset.univ.filter fun i => B (Sum.inl i)=1

variable (B u : Tuple ι)

def remainingTuple : Tuple <| liveIndices B :=
  Sum.elim (fun i => u <| Sum.inl i.val) fun j => u <| Sum.inr j

@[simp] theorem remainingTuple_slot (i : liveIndices B) :
    remainingTuple B u (Sum.inl i)=u (Sum.inl i.val) := rfl

@[simp] theorem remainingTuple_plain (j : Fin 2) :
    remainingTuple B u (Sum.inr j)=u (Sum.inr j) := rfl

section
variable (hf : ∀ i,B (Sum.inl i)≠1 → u (Sum.inl i)=1)
include hf

theorem remaining_product :
    finiteTupleProduct u=finiteTupleProduct (remainingTuple B u) := by
  simp only [finiteTupleProduct,Fintype.prod_sum_type,Fin.prod_univ_two,remainingTuple,
    Sum.elim_inl,Sum.elim_inr]
  rw [Finset.prod_coe_sort (liveIndices B) fun i => u <| Sum.inl i]
  congr 1
  symm
  apply Finset.prod_subset <| Finset.filter_subset _ _
  intro i hi hnot
  apply hf i
  intro hBi
  exact hnot <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,hBi⟩

theorem slot_profiles_split (β : ι → EisIdeal → ℂ) :
    (∏ i,β i (B (Sum.inl i)*u (Sum.inl i)))=
      (∏ i∈Finset.univ.filter fun i => B (Sum.inl i)≠1,β i (B <| Sum.inl i))*
        ∏ i : liveIndices B,β i.val (u <| Sum.inl i.val) := by
  rw [Finset.prod_coe_sort (liveIndices B) fun i => β i <| u <| Sum.inl i]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => B (Sum.inl i)=1)
    fun i => β i <| B (Sum.inl i)*u (Sum.inl i),mul_comm]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl
    intro i hi
    rw [hf i (Finset.mem_filter.mp hi).2,mul_one]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_filter.mp hi |>.2,one_mul]

end

theorem profile_common_allocation (C R s : EisIdeal)
    (hB : finiteTupleProduct B=C) (hsC : s∣C)
    (hf : ∀ i,B (Sum.inl i)≠1 → u (Sum.inl i)=1)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s (fun i => B i*u i)=
      (∏ i∈Finset.univ.filter fun i => B (Sum.inl i)≠1,
          ν i (B <| Sum.inl i)*Wslot i (𝒩 (B <| Sum.inl i)/P i))*
        (if IsCoprime C R then 1 else 0)*
        profileCoefficient R (fun i : liveIndices B => ν i.val) (fun i => Wslot i.val) (fun i => P i.val)
          W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1 (remainingTuple B u) := by
  have hprod : finiteTupleProduct (fun i => B i*u i)=C*finiteTupleProduct (remainingTuple B u) := by
    rw [finiteTupleProduct,Finset.prod_mul_distrib]
    change finiteTupleProduct B*finiteTupleProduct u=_
    rw [hB,remaining_product B u hf]
  have hdiv : s∣C*finiteTupleProduct (remainingTuple B u) := dvd_mul_of_dvd_left hsC _
  unfold profileCoefficient
  rw [slot_profiles_split B u hf fun i I => ν i I*Wslot i (𝒩 I/P i),hprod]
  simp only [hdiv,ite_true,one_dvd,mul_one,remainingTuple_slot,remainingTuple_plain,
    IsCoprime.mul_left_iff]
  rw [mul_assoc B₁,mul_assoc B₂]
  by_cases hC : IsCoprime C R <;>
    by_cases hu : IsCoprime (finiteTupleProduct <| remainingTuple B u) R <;>
    simp_all only [true_and,false_and,ite_true,ite_false,mul_zero,zero_mul,mul_one]
  ring

end OAI.SevenEighths.CenteredMomentCommonProfile
