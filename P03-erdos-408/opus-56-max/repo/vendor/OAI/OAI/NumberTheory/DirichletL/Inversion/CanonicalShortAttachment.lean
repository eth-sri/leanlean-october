module

public import OAI.NumberTheory.DirichletL.Descent.CompleteMarkedPool
public import OAI.NumberTheory.DirichletL.Descent.CompletionSplit
public import OAI.NumberTheory.DirichletL.Descent.ReopenedBins
public import OAI.NumberTheory.DirichletL.Inversion.ShortCanonicalNormalization

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseCanonicalShortAttachment

open ConcretePrimeRowBridge InverseMoment

universe u v

variable {σ : Type u}

section
variable (F : Finset (Ideal Eis))

def idealLists
    (lists : σ→Finset (primePool F)) (j : σ) : Finset (Ideal Eis) :=
  (lists j).image Subtype.val

section
variable (a : σ→primePool F→ℂ) (j : σ)

def transportCoeff (P : Ideal Eis)  :=
  if h:P∈primePool F then a j ⟨P,h⟩ else 0

@[simp] theorem transportCoeff_val (i : primePool F) :
    transportCoeff F a j i.val=a j i := by simp [transportCoeff]

end

def idealWeights
    (lists) (a)
    (j : σ) (P : idealLists F lists j)  := transportCoeff F a j P.val

end

lemma tuple_mark_product [Fintype σ] [DecidableEq σ]
    (lists : σ→Finset (Ideal Eis)) (w : ∀j,lists j→ℂ) (A) :
    tupleDivisibilityMark lists w A=
      ∏j,∑P:lists j,if P.val∣A then w j P else 0 := by
  unfold tupleDivisibilityMark
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [←Finset.prod_mul_distrib]
      simp
    _ = _ := (Fintype.prod_sum (fun j P=>if P.val∣A then w j P else 0)).symm

theorem indexed_mark_eq_tuple [DecidableEq σ]
    (F : Finset (Ideal Eis)) (slots : Finset σ) (lists)
    (a) (A) :
    indexedIdealMark (fun i:primePool F=>i.val) slots lists a A=
      tupleDivisibilityMark (fun j:slots=>idealLists F lists j.val)
        (fun j:slots=>idealWeights F lists a j.val) A := by
  rw [tuple_mark_product]
  unfold indexedIdealMark
  rw [←Finset.prod_coe_sort slots]
  apply Finset.prod_congr rfl
  intro j hj
  change _ = ∑P:idealLists F lists j.val,if P.val∣A then transportCoeff F a j.val P.val else 0
  rw [Finset.sum_coe_sort (idealLists F lists j.val) (fun P=>if P∣A then transportCoeff F a j.val P else 0)]
  change (∑i∈lists j.val,if i.val∣A then a j.val i else 0)=
    ∑P∈(lists j.val).image Subtype.val,if P∣A then transportCoeff F a j.val P else 0
  simp
