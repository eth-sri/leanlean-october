module

public import OAI.NumberTheory.DirichletL.Reflection.Canonical
public import OAI.NumberTheory.DirichletL.Descent.SlotProducts

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open InverseMoment

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (tuples : Finset (σ→Ideal Eis)) (hne : tuples.Nonempty)

section
variable (P : Ideal Eis)

def tupleRepresentative  :=
  if h : ∃ p∈tuples, slotTupleProduct p=P then h.choose else hne.choose

omit [DecidableEq σ] in
lemma tupleRepresentative_mem : tupleRepresentative tuples hne P∈tuples := by
  unfold tupleRepresentative
  split
  next h => exact h.choose_spec.1
  grind

omit [DecidableEq σ] in
lemma tupleRepresentative_product (hP : P∈tuples.image slotTupleProduct) :
    slotTupleProduct (tupleRepresentative tuples hne P)=P := by
  have h := Finset.mem_image.mp hP
  simp only [tupleRepresentative,dite_eq_left h]
  exact h.choose_spec.2

end

variable (hmax : ∀ p∈tuples, ∀ i, (p i).IsMaximal) (hgood : ∀ p∈tuples, ∀ i, λ₀∉p i) (P : Ideal Eis)

def tuplePrimeFamily : PrimeFamily σ where
  ideal := tupleRepresentative tuples hne P
  maximal := hmax _ (tupleRepresentative_mem tuples hne P)
  good := hgood _ (tupleRepresentative_mem tuples hne P)

omit [DecidableEq σ] in
lemma tuplePrimeFamily_product
    (hP : P∈tuples.image slotTupleProduct) :
    ∏ i, (tuplePrimeFamily tuples hne hmax hgood P).ideal i =P :=
  tupleRepresentative_product tuples hne P hP
