module

public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapInputFourier
public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapFresh

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialOverlapSource

variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

variable (I : Finset σ) (y : σ→ι→ℝ) (q : ∀i∈I,ι)

def tupleCoordinate (i)  :=
  if hi:i∈I then y i (q i hi) else 1

omit [DecidableEq ι] in
theorem tupleCoordinate_product :
    ∏i∈I,tupleCoordinate I y q i =∏i∈I.attach,y i.val (q i.val i.property) := by
  rw [←Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [tupleCoordinate,dite_eq_left i.property]
