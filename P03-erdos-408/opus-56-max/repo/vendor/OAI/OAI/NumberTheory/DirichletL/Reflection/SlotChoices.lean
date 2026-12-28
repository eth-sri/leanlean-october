module

public import OAI.NumberTheory.DirichletL.Reflection.InactiveEnergy
public import OAI.NumberTheory.DirichletL.Reflection.TupleFamily

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (L : σ→Finset (Ideal Eis)) (T : Finset σ)

def slotChoiceSplit :
    (∀ i, L i)≃(∀ i : T, L i.val)× ∀ i : {i // i∉T}, L i.val :=
  Equiv.piEquivPiSubtypeProd (fun i => i∈T) (fun i => L i)

section
variable (a : ∀ i : T, L i.val) (b : ∀ i : {i // i∉T}, L i.val)

omit [Fintype σ] in
lemma slotChoiceSplit_active (i) :
    (slotChoiceSplit L T).symm (a,b) i.val=a i := by
  simp only [slotChoiceSplit,Equiv.piEquivPiSubtypeProd,Equiv.coe_fn_symm_mk,dite_eq_left i.property]

omit [Fintype σ] in
lemma slotChoiceSplit_inactive (i) :
    (slotChoiceSplit L T).symm (a,b) i.val=b i := by
  simp only [slotChoiceSplit,Equiv.piEquivPiSubtypeProd,Equiv.coe_fn_symm_mk,dite_eq_right i.property]

end

lemma slot_choice_inactive_weight
    (p : ∀ i, L i) :
    ∏ i∈ Finset.univ \T,(Ideal.absNorm (p i).val:ℂ)⁻¹ =
      ∏ i : {i // i∉T}, (Ideal.absNorm ((slotChoiceSplit L T p).2 i).val:ℂ)⁻¹ := Finset.prod_subtype (Finset.univ\T) (fun i => by simp)
    (fun i => (Ideal.absNorm (p i).val:ℂ)⁻¹)

lemma slot_choice_coprime_split
    (a b : ∀ i, L i.val) (K) :
    IsCoprime K (∏ i, ((slotChoiceSplit L T).symm (a,b) i).val) ↔
      IsCoprime K (∏ i : T, (a i).val) ∧ IsCoprime K (∏ i : {i // i∉T}, (b i).val) := by
  simp only [IsCoprime.prod_right_iff,Finset.mem_univ,forall_const]
  constructor
  · intro h
    constructor
    · intro i
      simpa only [slotChoiceSplit_active] using h i.val
    · intro i
      simpa only [slotChoiceSplit_inactive] using h i.val
  · rintro ⟨ha,hb⟩ i
    by_cases hi : i∈T
    · rw [slotChoiceSplit_active L T a b ⟨i,hi⟩]
      grind
    · rw [slotChoiceSplit_inactive L T a b ⟨i,hi⟩]
      grind
