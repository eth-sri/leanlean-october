module

public import OAI.NumberTheory.DirichletL.Moments.SourceAllocationEnergy
public import OAI.NumberTheory.DirichletL.Moments.SourceCommonMask
public import OAI.NumberTheory.DirichletL.Moments.SourceRow

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentLiveSupport
open scoped Classical
open CenteredMomentSourceLiveColumn CenteredMomentSourceLiveAllocation CenteredMomentRemainingBox
open CenteredMomentCommonProfile CenteredMomentAddedZeroUniform CenteredMomentSourceMass
open CenteredMomentCommonAllocationSum CenteredMomentFirstSectors CenteredMomentSourceCommonMask
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

section
variable (B : Tuple ι) (v : Tuple <| liveIndices B)

theorem restore_frozen :
    ∀ i,B (Sum.inl i)≠1 → restoreTuple B v (Sum.inl i)=1 := by
  intro i hi
  simp only [restoreTuple,Sum.elim_inl]
  rw [dite_eq_right <| by simpa [liveIndices] using hi]

theorem restore_product :
    finiteTupleProduct (restoreTuple B v)=finiteTupleProduct v := by
  rw [remaining_product B _ <| restore_frozen B v,remaining_restore]

end

variable (S : (ι ⊕ Fin 2) → EisIdeals) (hS : ∀ i,∀ I∈S i,I≠0)
  (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
include hp

theorem restored_original_mem (C : EisIdeal)
    (B : Tuple ι) (hB : ∀ i,B i≠0) (hlabel : B∈allocationLabels S C)
    (v : Tuple <| liveIndices B) (hv : v∈liveBox S B hB) :
    (fun i => B i*restoreTuple B v i)∈Fintype.piFinset S := by
  have hu := restore_mem B (fun i => residualPool (B i) (hB i) <| S i) (by
    intro i hi
    rw [mem_residualPool,mul_one]
    exact allocation_frozen_gate S hp C B hlabel i hi) v <| by simpa only [liveBox,Fintype.mem_piFinset] using hv
  apply Fintype.mem_piFinset.mpr
  intro i
  simp only [Fintype.mem_piFinset] at hu
  exact mem_residualPool _ _ _ _ |>.mp <| hu i

include hS in
theorem live_column_original_support
    (B : Tuple ι) (hB : ∀ i,B i≠0) (C R a : EisIdeal)
    (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (hne : finiteColumnCoefficient (liveBox S B hB)
      (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) a≠0) :
    C*a∈finiteColumns (Fintype.piFinset S) ∧ a≠0 ∧ IsCoprime C a := by
  obtain ⟨v,hv,hvn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hv,ha⟩ := Finset.mem_filter.mp hv
  have hm := profile_nonzero_masks (R*C) (fun i : liveIndices B => ν i.val)
    (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
    (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) 1 v hvn
  rw [ha,IsCoprime.mul_right_iff] at hm
  have hsrc := restored_original_mem S hp C B hB hlabel v hv
  have he : finiteTupleProduct (fun i => B i*restoreTuple B v i)=C*a := by
    rw [finiteTupleProduct,Finset.prod_mul_distrib]
    change finiteTupleProduct B*finiteTupleProduct (restoreTuple B v)=_
    rw [hprod,restore_product,ha]
  have hn : C*a≠0 := by
    rw [← he,finiteTupleProduct]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hS i _ <| Fintype.mem_piFinset.mp hsrc i
  exact ⟨Finset.mem_image.mpr ⟨_,hsrc,he⟩,right_ne_zero_of_mul hn,hm.1.2.symm⟩

end OAI.SevenEighths.CenteredMomentLiveSupport

namespace OAI.SevenEighths.CenteredMomentLiveDomain
open scoped Classical SchwartzMap
open CenteredMomentSourceLiveColumn CenteredMomentLiveSupport CenteredMomentSourceMass
open CenteredMomentAddedZeroUniform CenteredMomentCommonAllocationSum CenteredMomentFirstSectors
open CenteredMomentSourceRow CanonicalQuadraticSieve CenteredMomentGaussEnergy

theorem finite_column_mem {ι : Type*} [Fintype ι] (S : Finset <| Tuple ι)
    (β : Tuple ι → ℂ) (a : EisIdeal) (ha : finiteColumnCoefficient S β a≠0) : a∈finiteColumns S := by
  obtain ⟨v,hv,hvn⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_image.mpr ⟨v,hv,he⟩

theorem sum_same_support (S T : EisIdeals) (c f : EisIdeal → ℂ)
    (hST : ∀ I∈S,c I≠0 → I∈T) (hTS : ∀ I∈T,c I≠0 → I∈S) :
    (∑ I∈S,c I*f I)=∑ I∈T,c I*f I := by
  have hs : (∑ I∈S∩T,c I*f I)=∑ I∈S,c I*f I := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro I hI hn
    rw [show c I=0 by
      by_contra h
      exact hn <| Finset.mem_inter.mpr ⟨hI,hST I hI h⟩,zero_mul]
  exact hs.symm.trans <| by
    apply Finset.sum_subset Finset.inter_subset_right
    intro I hI hn
    have hc : c I=0 := by
      by_contra h
      exact hn <| Finset.mem_inter.mpr ⟨hTS I hI h,hI⟩
    rw [hc,zero_mul]

theorem supported_residualPool (C : EisIdeal) (hC : Supported C) (S : EisIdeals) :
    supportedColumns (residualPool C hC.1 S)=residualPool C hC.1 (supportedColumns S) := by
  ext I
  simp only [supportedColumns,Finset.mem_filter,mem_residualPool]
  rw [supported_mul_iff]
  tauto

def primaryGaussRow (I : EisIdeal) (z : Eis) : ℂ :=
  if hI : Supported I then
    gaussRow (CompletedGauss.primaryGenerator I)
      (by rw [primary_span_supported I hI];exact hI) z else 0

theorem source_gaussPolynomial (S : EisIdeals) (c : EisIdeal → ℂ) (z : Eis) :
    gaussPolynomial Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      (fun I : supportedColumns S => c I) z=
      ∑ I∈supportedColumns S,c I*primaryGaussRow I z := by
  unfold gaussPolynomial
  rw [← Finset.sum_coe_sort (supportedColumns S) fun I => c I*primaryGaussRow I z]
  apply Finset.sum_congr rfl
  intro I hI
  rw [primaryGaussRow,dite_eq_left (Finset.mem_filter.mp I.property).2]
  rfl

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

variable (S : (ι ⊕ Fin 2) → EisIdeals) (hS : ∀ i,∀ I∈S i,I≠0)
  (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I) (B : Tuple ι) (hB : ∀ i,B i≠0) (C R : EisIdeal)
  (hC : Supported C) (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C)
  (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ)
  (B₁ B₂ : EisIdeal) (f : EisIdeal → ℂ)
include hS hp hlabel hprod

theorem live_column_sum :
    let c := finiteColumnCoefficient (liveBox S B hB)
      <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    (∑ I∈supportedColumns <| residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S,c I*f I)=
      ∑ I∈supportedColumns <| finiteColumns <| liveBox S B hB,c I*f I := by
  dsimp only
  apply sum_same_support
  · intro I hI hn
    exact Finset.mem_filter.mpr ⟨finite_column_mem _ _ I hn,Finset.mem_filter.mp hI |>.2⟩
  · intro I hI hn
    exact Finset.mem_filter.mpr ⟨mem_residualPool C hC.1 _ I |>.mpr (live_column_original_support S hS hp B hB C R I hlabel hprod
      ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ hn).1,Finset.mem_filter.mp hI |>.2⟩

theorem live_gaussPolynomial (z : Eis) :
    let c := finiteColumnCoefficient (liveBox S B hB)
      <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
    let T := finiteColumns <| liveBox S B hB
    gaussPolynomial Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
      (fun I : supportedColumns Q => c I*f I) z=
      gaussPolynomial Finset.univ (sourceGenerator T) (sourceGenerator_supported T)
        (fun I : supportedColumns T => c I*f I) z := by
  let c := finiteColumnCoefficient (liveBox S B hB)
    <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
  let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
  let T := finiteColumns <| liveBox S B hB
  refine source_gaussPolynomial Q (fun I => c I*f I) z |>.trans ?_
  refine Eq.trans ?_ (source_gaussPolynomial T (fun I => c I*f I) z).symm
  simpa only [mul_assoc] using live_column_sum S hS hp B hB C R hC hlabel hprod ν Wslot P W₁ W₂
    X₁ X₂ Y₁ Y₂ B₁ B₂ fun I => f I*primaryGaussRow I z

theorem live_gaussEnergy (W : 𝒮ℂ) (K : ℝ) :
    let c := finiteColumnCoefficient (liveBox S B hB)
      <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
    let T := finiteColumns <| liveBox S B hB
    gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
      (fun I : supportedColumns Q => c I*f I) W K=
      gaussEnergy Finset.univ (sourceGenerator T) (sourceGenerator_supported T)
        (fun I : supportedColumns T => c I*f I) W K := by
  dsimp only
  unfold gaussEnergy
  apply tsum_congr
  intro z
  exact congrArg (fun x => ((‖x‖^2:ℝ):ℂ)*W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K))
    <| live_gaussPolynomial S hS hp B hB C R hC hlabel hprod ν Wslot P W₁ W₂
      X₁ X₂ Y₁ Y₂ B₁ B₂ f z

end OAI.SevenEighths.CenteredMomentLiveDomain
