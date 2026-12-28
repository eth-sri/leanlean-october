module

public import OAI.NumberTheory.DirichletL.Detector.RadialIdentity
public import OAI.NumberTheory.DirichletL.Detector.GaussianPhysicalTuple
public import OAI.NumberTheory.DirichletL.Detector.PhysicalNorms

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

variable {K : ℕ}

section
variable (p : Fin K→O)

lemma elementNorm_slotProduct (J) :
    elementNorm (slotProduct p J)=∏i∈J,elementNorm (p i) := by
  induction J using Finset.induction_on with
  | empty => simp [slotProduct,elementNorm_one]
  | @insert i J hi ih => simpa only [slotProduct,Finset.prod_insert hi,elementNorm_mul] using congrArg (fun x=>elementNorm (p i)*x) ih

section
variable (hp : ∀i,p i≠0) (J : Finset (Fin K))
include hp

lemma slotProduct_nonzero :
    slotProduct p J≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)

lemma slotProduct_norm_pos :
    0<elementNorm (slotProduct p J) := OAI.SevenEighths.ProbePhysical.elementNorm_pos _ (slotProduct_nonzero p hp J)

end

end

variable (η : HeckeFamily.Character)

def compensationSubsetCoefficient
    (p) (J : Finset (Fin K))  :=
  (-1)^J.card* (elementNorm (slotProduct p J)^(-(3/2:ℝ)):ℝ) *
    star (HeckeFamily.elementCoeff η (slotProduct p (Finset.univ\J)))

variable (C : CalibrationData) (W0 W1 : ℝ→ℂ)

section
variable (p : Fin K→O)

def compensationSubsetProbe (J) (X Y Z)  :=
  compensationSubsetCoefficient η p J*
    markedPhysicalProbe η C (Ideal.span {slotProduct p (Finset.univ\J)}) W0 W1
      (X/elementNorm (slotProduct p J)) (Y/elementNorm (slotProduct p J))
      (Z*elementNorm (slotProduct p (Finset.univ\J)))

lemma compensatedTuple_eq_subsets (X Y Z) :
    compensatedTuple η C W0 W1 p X Y Z=
      ∑J∈(Finset.univ : Finset (Fin K)).powerset,compensationSubsetProbe η C W0 W1 p J X Y Z := rfl

end

lemma compensatedPhysicalProbe_eq_subsets (slotPrimes)
    (W) (P) (X Y Z) :
    compensatedPhysicalProbe η C W0 W1 slotPrimes W P X Y Z=
      ∑J∈(Finset.univ : Finset (Fin K)).powerset,
        ∑p : (i : Fin K)→{a : O // a∈slotPrimes i},
          (∏i,W i (elementNorm (p i).val/P i))*
            compensationSubsetProbe η C W0 W1 (fun i=>(p i).val) J X Y Z := by
  unfold compensatedPhysicalProbe
  simp_rw [compensatedTuple_eq_subsets,Finset.mul_sum]
  exact Finset.sum_comm
