module

public import OAI.NumberTheory.DirichletL.Reflection.Canonical
public import OAI.NumberTheory.DirichletL.Descent.CommonMeasure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open InverseMoment
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (tuples : Finset (σ→EisIdeal)) (hne : tuples.Nonempty)

section
variable (P : EisIdeal)

def tupleRepresentative : σ→EisIdeal :=
  if h : ∃ p∈tuples, slotTupleProduct p=P then h.choose else hne.choose

omit [DecidableEq σ] in
lemma tupleRepresentative_mem : tupleRepresentative tuples hne P∈tuples := by
  unfold tupleRepresentative
  split
  next h => exact h.choose_spec.1
  next h => exact hne.choose_spec

omit [DecidableEq σ] in
lemma tupleRepresentative_product (hP : P∈tuples.image slotTupleProduct) :
    slotTupleProduct (tupleRepresentative tuples hne P)=P := by
  have h := Finset.mem_image.mp hP
  simp only [tupleRepresentative,dite_eq_left h]
  exact h.choose_spec.2

end

omit [DecidableEq σ] in
lemma tupleRepresentative_at_product
    (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal)))
    (p : σ→EisIdeal) (hp : p∈tuples) :
    tupleRepresentative tuples hne (slotTupleProduct p)=p := hinj (tupleRepresentative_mem tuples hne _) hp
    <| tupleRepresentative_product tuples hne _ <| Finset.mem_image.mpr ⟨p,hp,rfl⟩

variable (hmax : ∀ p∈tuples, ∀ i, p i |>.IsMaximal) (hgood : ∀ p∈tuples, ∀ i, λ₀∉p i)

def tuplePrimeFamily (P : EisIdeal) : PrimeFamily σ where
  ideal := tupleRepresentative tuples hne P
  maximal := hmax _ <| tupleRepresentative_mem tuples hne P
  good := hgood _ <| tupleRepresentative_mem tuples hne P

omit [DecidableEq σ] in
lemma tuplePrimeFamily_product (P : EisIdeal)
    (hP : P∈tuples.image slotTupleProduct) :
    (∏ i, (tuplePrimeFamily tuples hne hmax hgood P).ideal i)=P :=
  tupleRepresentative_product tuples hne P hP

omit [DecidableEq σ] in
lemma tuplePrimeFamily_at_product
    (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal)))
    (p : σ→EisIdeal) (hp : p∈tuples) :
    (tuplePrimeFamily tuples hne hmax hgood <| slotTupleProduct p).ideal=p :=
  tupleRepresentative_at_product tuples hne hinj p hp

end OAI.SevenEighths.InverseReflectedPhase
