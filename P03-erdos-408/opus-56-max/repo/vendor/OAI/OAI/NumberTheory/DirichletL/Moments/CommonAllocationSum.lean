module

public import OAI.NumberTheory.DirichletL.Moments.CommonAllocationBox

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentCommonAllocationSum

open CenteredMomentCommonAllocationBox CenteredMomentSupport IdealMobiusDivisorSum

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

section
variable (S : ι → Finset (Ideal O)) (C : Ideal O)

def allocationLabels  :=
  (Fintype.piFinset S).image (fun v i => supportExtract (v i) (primeSupport C))

def actualAllocations  :=
  (allocationLabels S C).filter (fun B => ∏ i,B i=C)

theorem allocation_data
    (B) (hB : B∈allocationLabels S C) :
    (∀ i,B i≠0) ∧ ∀ i,primeSupport (B i)⊆primeSupport C := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hB
  refine ⟨fun i => supportExtract_ne_zero _ _,?_⟩
  intro i
  rw [supportExtract_support]
  exact Finset.inter_subset_right

theorem sum_source_fibers
    (F : (ι → Ideal O) → ℂ) :
    ∑ v∈Fintype.piFinset S,F v =∑ B∈allocationLabels S C,∑ v∈sourceFiber S C B,F v := by
  symm
  convert Finset.sum_fiberwise_of_maps_to (s:=Fintype.piFinset S) (t:=allocationLabels S C)
        (g:=fun v i => supportExtract (v i) (primeSupport C))
        (fun v hv => Finset.mem_image.mpr ⟨v,hv,rfl⟩) F using 1
  apply Finset.sum_congr rfl
  intro B hB
  congr 1

theorem actualAllocations_card (hC : C≠0) :
    (actualAllocations S C).card≤(idealDivisors C).card^ Fintype.card ι := by
  let f (B : actualAllocations S C) : ι → idealDivisors C := fun i => ⟨B.val i,by
    apply (mem_idealDivisors hC).mpr
    have hh := Finset.dvd_prod_of_mem B.val (Finset.mem_univ i)
    rwa [(Finset.mem_filter.mp B.property).2] at hh⟩
  simpa  using Fintype.card_le_of_injective f (by
      intro B D he
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun he i))

end

theorem actualAllocations_small_power [Nonempty ι] (ε : ℝ) (hε : 0<ε) :
    ∃ D : ℝ,0<D ∧ ∀ (S : ι → Finset (Ideal O)) (C : Ideal O),C≠0 →
      (actualAllocations S C).card ≤D* Ideal.absNorm C ^ε := by
  let δ := ε/ Fintype.card ι
  have hδ : 0<δ := div_pos hε (by exact_mod_cast Fintype.card_pos)
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨D^ Fintype.card ι,pow_pos hD _,?_⟩
  intro S C hC
  calc
    _ ≤ _ := by exact_mod_cast actualAllocations_card S C hC
    _ ≤ _ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv C hC) _
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),show δ*(Fintype.card ι:ℝ)=ε by grind]
