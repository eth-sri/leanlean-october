module

public import OAI.NumberTheory.DirichletL.Detector.MarkedEuler
public import OAI.NumberTheory.DirichletL.Detector.HighRowsLocal

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open ProbeEulerFinsupp ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id)

def excludedRowArray (η) (u) (x w z) (a : HighIdeal)  :=
  markedIdealHighSummand S 1 η u x w z a.1.1 a.1.2 a.2.1 a.2.2

lemma excludedRowArray_one (hS : ∀P∈S,Prime P)
    (η) (u) (x w z) : excludedRowArray S η u x w z 1=1 := by
  simp only [excludedRowArray,Prod.fst_one,Prod.snd_one,markedIdealHighSummand,
    highIdealMask_unmarked_one S hS,bareIdealHighSummand_row_one,one_mul]

def excludedRowPrimeTerm (η) (u) (x w z)
    (P : PrimeIdeal) (b : HighValuation)  :=
  excludedRowArray S η u x w z ((P.val^b.1.1,P.val^b.1.2),(P.val^b.2.1,P.val^b.2.2))

variable (hS : ∀P∈S,Prime P)
include hS

lemma excludedRowArray_prod
    (η) (u) (x w z) (v) :
    excludedRowArray S η u x w z (highIdeals v)=v.prod (excludedRowPrimeTerm S η u x w z) :=
  highArray_val_prod _ (excludedRowArray_one S hS η u x w z) (by
      intro a b hc
      simp only [excludedRowArray,Prod.fst_mul,Prod.snd_mul,markedIdealHighSummand,
        highIdealMask_unmarked_mul S hS a b,
        bareIdealHighSummand_row_mul η u x w z _ _ _ _ _ _ _ _ hc]
      ring) v

lemma markedRowArray_val (T)
    (η) (u) (x w z) (v) :
    markedIdealHighSummand S (∏P∈T,P.val) η u x w z
      (highIdeals v).1.1 (highIdeals v).1.2 (highIdeals v).2.1 (highIdeals v).2.2=
        markedArray T completedValuationMark (excludedRowPrimeTerm S η u x w z) v := by
  rw [markedIdealHighSummand_mark,markedArray,completedValuationMark_product]
  change _*excludedRowArray S η u x w z (highIdeals v)=_
  rw [excludedRowArray_prod S hS]
