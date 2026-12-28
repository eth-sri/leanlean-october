module

public import OAI.NumberTheory.DirichletL.Moments.DivisorRows

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDivisorRaw

open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentDivisorRectangle CenteredMomentHeckeSlots HeckeFamily

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (D : Ideal O) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

def frozenIndices  :=
  Finset.univ.filter (fun i => (selectedPrimes D Finset.univ a (Sum.inl i)).Nonempty)

def liveIndices  :=
  Finset.univ.filter (fun i => ¬(selectedPrimes D Finset.univ a (Sum.inl i)).Nonempty)

end

theorem split_slot_product {M } [CommMonoid M] (D)
    (a) (f : ι → M) :
    (∏ i∈frozenIndices D a,f i)* ∏ i∈liveIndices D a,f i =∏ i,f i :=
  Finset.prod_filter_mul_prod_filter_not _ _ _

theorem selected_live_slot (η) (m A z) (t)
    (D : Ideal O) (a)
    (i : ι) (hi : i ∈ liveIndices D a) (S) (β) :
    rowSlot η m A z S (fun I => if selectedSlot D a i∣I then β I else 0) t =
      rowSlot η m A z S β t := by
  simp only [selectedSlot, show selectedDivisor D Finset.univ a (Sum.inl i)=1 by simp only [selectedDivisor, Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2,Finset.prod_empty],one_dvd,ite_true]

variable (D : Ideal O) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

def selectedNorm  :=
  Ideal.absNorm (selectedPlain D a 0) *(Ideal.absNorm (selectedPlain D a 1):ℝ)

theorem selectedNorm_pos :
    0 < selectedNorm D a := by
  apply mul_pos <;> exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (selectedDivisor_ne_zero D Finset.univ a _))

def rawRemaining
    (T) (P : ι → ℝ)  := T/selectedNorm D a *∏ i∈liveIndices D a,P i

def formalReductionFactor
    (P : ι → ℝ)  := selectedNorm D a*∏ i∈frozenIndices D a,P i

theorem raw_scale_identity
    (T) (P) :
    rawRemaining D a T P*formalReductionFactor D a P=T*∏ i,P i := by
  unfold rawRemaining formalReductionFactor
  grind [split_slot_product, selectedNorm_pos]
