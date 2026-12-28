module

public import OAI.NumberTheory.DirichletL.Detector.TupleMellin
public import OAI.NumberTheory.DirichletL.Detector.TupleProducts

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ} (η : HeckeFamily.Character)

def tupleIndexedCoefficient (p : Fin K→O)
    (J) (x w : ℂ)  :=
  (-1)^J.card*(∏i∈J,(elementNorm (p i):ℂ)^(-w))*
    ∏i∈Finset.univ\J,star (HeckeFamily.elementCoeff η (p i))* elementNorm (p i) ^x

variable (S : Finset Id)

def indexedCompensatedHigh
    (p) (u) (x w z)  :=
  ∑J∈(Finset.univ:Finset (Fin K)).powerset,tupleIndexedCoefficient η p J x w*
    markedIdealHighSeries S (Ideal.span {∏i∈Finset.univ\J,p i}) η u x w z

lemma tupleSourceSeries_common_scale
    (C) (p) (hp : ∀i,p i≠0) (x w z) :
    tupleSourceSeries η S C p x w z=
      (∏i,(elementNorm (p i):ℂ)^(z-1))*
        ∑J∈(Finset.univ:Finset (Fin K)).powerset,tupleIndexedCoefficient η p J x w*
          sourceRowSeries η S C (Ideal.span {∏i∈Finset.univ\J,p i}) x w z := by
  unfold tupleSourceSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have he := tuple_source_scalar η p hp J x w z
  unfold tupleIndexedCoefficient
  grind
