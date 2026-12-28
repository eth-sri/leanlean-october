module

public import OAI.NumberTheory.DirichletL.Reflection.SupportedChoices
public import OAI.NumberTheory.DirichletL.Reflection.TupleFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma PrimeFamily.eq_of_ideal_eq {ι } (P Q : PrimeFamily ι) (h : P.ideal=Q.ideal) : P=Q := by
  cases P
  cases Q
  cases h
  rfl

variable (L : σ→Finset (Ideal Eis))

section
variable (hmax : ∀ i,∀ P∈L i,P.IsMaximal) (hgood : ∀ i,∀ P∈L i,ConcretePrimeRowBridge.goodLambda∉P)

def slotChoiceFamily
    (p : ∀ i,L i) : PrimeFamily σ where
  ideal i := (p i).val
  maximal i := hmax i _ (p i).property
  good i := hgood i _ (p i).property

omit [Fintype σ] in
lemma slotChoiceFamily_active
    (T : Finset σ) (a : ∀ i : T,L i.val) (b : ∀ i : {i // i∉T},L i.val) :
    (slotChoiceFamily L hmax hgood ((slotChoiceSplit L T).symm (a,b))).restrict T=
      slotChoiceFamily (fun i : T => L i.val) (fun i => hmax i.val) (fun i => hgood i.val) a := by
  apply PrimeFamily.eq_of_ideal_eq
  funext i
  exact congrArg Subtype.val (slotChoiceSplit_active L T a b i)

end

lemma slot_coefficient_split (T)
    (w : ∀ i,L i→ℂ) (a b : ∀ i,L i.val) :
    ∏ i,w i ((slotChoiceSplit L T).symm (a,b) i) =
      (∏ i : T,w i.val (a i))* ∏ i : {i // i∉T},w i.val (b i) := by
  have he := Fintype.prod_subtype_mul_prod_subtype (fun i => i∈T)
    (fun i => w i ((slotChoiceSplit L T).symm (a,b) i))
  simp only [slotChoiceSplit_active,slotChoiceSplit_inactive] at he
  refine he.symm.trans ?_
  congr 1
  apply Finset.prod_congr (by grind)
  simp

omit [DecidableEq σ] in
lemma slot_coefficient_norm (w : ∀ i,L i→ℂ)
    (hw : ∀ i P,‖w i P‖≤1) (p : ∀ i,L i) : ‖∏ i,w i (p i)‖≤1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hw i _)
