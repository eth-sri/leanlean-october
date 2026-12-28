module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceTuples

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (L : ι→Finset (Ideal O)) (J : Finset ι)

def assignedIdeal(x:Assigned L J)  :=
  ∏i:↥J,(x i).val

def remainingIdeal(y:Remaining L J)  :=
  ∏i:{i:ι // i∉J},(y i).val

variable (x : Assigned L J) (y : Remaining L J)

omit [Fintype ι] in
@[simp] theorem joinTuple_assigned(i:↥J) : joinTuple L J x y i.val=x i := by
  simp [joinTuple,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

omit [Fintype ι] in
@[simp] theorem joinTuple_remaining(i:{i:ι // i∉J}) : joinTuple L J x y i.val=y i := by
  simp [joinTuple,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]

omit [Fintype ι] in
theorem joinTuple_assigned_product :
    ∏i∈J,(joinTuple L J x y i).val =assignedIdeal L J x := by
  rw [←Finset.prod_coe_sort J (fun i=>(joinTuple L J x y i).val)]
  simp only [joinTuple_assigned,assignedIdeal]

theorem joinTuple_product :
    ∏i,(joinTuple L J x y i).val =assignedIdeal L J x*remainingIdeal L J y := by
  have he := (Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈J)
      (fun i=>(joinTuple L J x y i).val)).symm
  simp only [joinTuple_assigned,joinTuple_remaining] at he
  convert he using 1
  try simp only [assignedIdeal,remainingIdeal]
  congr 2
  ext i
  simp

theorem joinTuple_coefficient_product(coeff:ι→Ideal O→ℂ) :
    ∏i,coeff i (joinTuple L J x y i).val =
      (∏i:↥J,coeff i.val (x i).val)* ∏i:{i:ι // i∉J},coeff i.val (y i).val := by
  have he := (Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈J)
      (fun i=>coeff i (joinTuple L J x y i).val)).symm
  simp only [joinTuple_assigned,joinTuple_remaining] at he
  convert he using 1
  congr 2
  ext i
  simp
