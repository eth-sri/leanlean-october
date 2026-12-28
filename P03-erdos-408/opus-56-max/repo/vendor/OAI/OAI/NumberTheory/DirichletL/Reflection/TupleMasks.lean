module

public import OAI.NumberTheory.DirichletL.Reflection.SlotChoices
public import OAI.NumberTheory.DirichletL.Reflection.OriginalMask

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic

noncomputable section

variable {σ φ : Type*} [Fintype σ] [DecidableEq σ]

variable (L : σ→Finset (Ideal Eis)) (T : Finset σ) (a : ∀ i : T,L i.val) (b : ∀ i : {i // i∉T},L i.val) (F : φ→Ideal Eis)

omit [Fintype σ] in
lemma slot_choice_fixed_split :
    (∀ j i,((slotChoiceSplit L T).symm (a,b) i).val≠F j) ↔
      (∀ j,∀ i,(a i).val≠F j) ∧ ∀ j,∀ i,(b i).val≠F j := by
  constructor
  · intro h
    constructor
    · intro j i
      simpa only [slotChoiceSplit_active] using h j i.val
    · intro j i
      simpa only [slotChoiceSplit_inactive] using h j i.val
  · rintro ⟨ha,hb⟩ j i
    by_cases hi : i∈T
    · rw [slotChoiceSplit_active L T a b ⟨i,hi⟩]
      grind
    · rw [slotChoiceSplit_inactive L T a b ⟨i,hi⟩]
      grind

lemma slot_choice_mask_split (K) :
    (IsCoprime K (∏ i,((slotChoiceSplit L T).symm (a,b) i).val) ∧
      ∀ j i,((slotChoiceSplit L T).symm (a,b) i).val≠F j) ↔
    (IsCoprime K (∏ i : {i // i∉T},(b i).val) ∧ ∀ j,∀ i,(b i).val≠F j) ∧
      IsCoprime K (∏ i : T,(a i).val) ∧ ∀ j,∀ i,(a i).val≠F j := by
  rw [slot_choice_coprime_split,slot_choice_fixed_split]
  tauto
