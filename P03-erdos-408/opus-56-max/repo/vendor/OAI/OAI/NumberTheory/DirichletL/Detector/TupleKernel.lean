module

public import OAI.NumberTheory.DirichletL.Detector.TupleRows

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ} (η : HeckeFamily.Character)

section
variable (p : Fin K→O)

def tuplePhysicalScalar
    (J)  :=
  (-1)^J.card* (elementNorm (∏i∈J,p i)^(-(3/2:ℝ)):ℝ) *
    star (HeckeFamily.elementCoeff η (∏i∈Finset.univ\J,p i))

lemma tuple_scaled_coefficient
    (hp : ∀i,p i≠0) (J) (W0 W1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (x w z) :
    tuplePhysicalScalar η p J*
      sourceMellinWeight W0 W1 (X/elementNorm (∏i∈J,p i)) (Y/elementNorm (∏i∈J,p i))
        (Z*elementNorm (∏i∈Finset.univ\J,p i)) x w z=
    sourceMellinWeight W0 W1 X Y Z x w z*(∏i,(elementNorm (p i):ℂ)^(z-1))*
      tupleIndexedCoefficient η p J x w := by
  have ha := sourceMellinWeight_subset W0 W1 X Y Z (elementNorm (∏i∈J,p i))
    (elementNorm (∏i∈Finset.univ\J,p i)) hX hY hZ (tuple_norm_pos p hp J)
    (tuple_norm_pos p hp (Finset.univ\J))
    (star (HeckeFamily.elementCoeff η (∏i∈Finset.univ\J,p i))) x w z
  have hb := tuple_source_scalar η p hp J x w z
  unfold tuplePhysicalScalar tupleIndexedCoefficient
  grind

end

lemma compensatedRow_kernel_subsets (S)
    (p) (hp : ∀i,p i≠0) (u) (a) (W0 W1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (x w z) :
    sourceMellinWeight W0 W1 X Y Z x w z*(∏i,(elementNorm (p i):ℂ)^(z-1))*
      (a*indexedCompensatedHigh η S p u x w z)=
    ∑J∈(Finset.univ:Finset (Fin K)).powerset,tuplePhysicalScalar η p J*
      (a*markedIdealHighSeries S (Ideal.span {∏i∈Finset.univ\J,p i}) η u x w z *
        sourceMellinWeight W0 W1 (X/elementNorm (∏i∈J,p i)) (Y/elementNorm (∏i∈J,p i))
          (Z*elementNorm (∏i∈Finset.univ\J,p i)) x w z) := by
  unfold indexedCompensatedHigh
  simp only [Finset.mul_sum]
  grind [tuple_scaled_coefficient]
