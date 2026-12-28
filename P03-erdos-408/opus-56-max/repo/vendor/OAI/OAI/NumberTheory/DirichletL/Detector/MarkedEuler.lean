module

public import OAI.NumberTheory.DirichletL.Detector.MarkedValuations

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeEulerFinsupp

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id)

def excludedHighArray (η) (x w z) (a : HighIdeal)  :=
  markedIdealHighSummand S 1 η 1 x w z a.1.1 a.1.2 a.2.1 a.2.2

lemma excludedHighArray_one (hS : ∀P∈S,Prime P)
    (η) (x w z) : excludedHighArray S η x w z 1=1 := by
  simp only [excludedHighArray,Prod.fst_one,Prod.snd_one,markedIdealHighSummand,
    highIdealMask_unmarked_one S hS,bareIdealHighSummand_one,one_mul]

def excludedHighPrimeTerm (η) (x w z)
    (P : PrimeIdeal) (b : HighValuation)  :=
  excludedHighArray S η x w z ((P.val^b.1.1,P.val^b.1.2),(P.val^b.2.1,P.val^b.2.2))

variable (hS : ∀P∈S,Prime P)
include hS

lemma excludedHighArray_prod
    (η) (x w z) (v) :
    excludedHighArray S η x w z (highIdeals v)=v.prod (excludedHighPrimeTerm S η x w z) :=
  highArray_val_prod _ (excludedHighArray_one S hS η x w z) (by
      intro a b hc
      simp only [excludedHighArray,Prod.fst_mul,Prod.snd_mul,markedIdealHighSummand,
        highIdealMask_unmarked_mul S hS a b,
        bareIdealHighSummand_mul η x w z _ _ _ _ _ _ _ _ hc]
      ring) v

lemma markedHighArray_val (T)
    (η) (x w z) (v) :
    markedIdealHighSummand S (∏P∈T,P.val) η 1 x w z
      (highIdeals v).1.1 (highIdeals v).1.2 (highIdeals v).2.1 (highIdeals v).2.2=
        markedArray T completedValuationMark (excludedHighPrimeTerm S η x w z) v := by
  rw [markedIdealHighSummand_mark,markedArray,completedValuationMark_product]
  change _*excludedHighArray S η x w z (highIdeals v)=_
  rw [excludedHighArray_prod S hS]
