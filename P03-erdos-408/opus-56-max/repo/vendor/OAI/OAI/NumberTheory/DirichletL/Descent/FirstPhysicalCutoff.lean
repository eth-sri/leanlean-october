module

public import OAI.NumberTheory.DirichletL.Descent.FirstCutoffScale

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} (p : ι→O)

def firstPhysicalMultiplier (S : Finset ι)
    (v₁ v₂ : ι→ℕ) (ε₁ ε₂ : ι→Bool) (f : Ideal O) : O :=
  ConcretePrimeRowBridge.idealGenerator f ^2 * dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂

lemma firstPhysicalMultiplier_ne_zero (hp : ∀ i,p i≠0)
    [∀ i,(Ideal.span {p i}).IsMaximal]
    (S) (v₁ v₂) (ε₁ ε₂) (f) (hf : f≠0) :
    firstPhysicalMultiplier p S v₁ v₂ ε₁ ε₂ f≠0 :=
  mul_ne_zero (pow_ne_zero _ (ConcretePrimeRowBridge.idealGenerator_ne_zero f hf))
    (primeProduct_ne_zero p hp _ _)

lemma firstPhysicalMultiplier_row (S)
    (v₁ v₂) (ε₁ ε₂) (f) (h : O) :
    firstPhysicalMultiplier p S v₁ v₂ ε₁ ε₂ f*h =
      DescentWeightedCauchy.firstElementRowMap (dilationLabel p S (fun i=>v₁ i+v₂ i) ε₁ ε₂) (f,h) := by
  unfold firstPhysicalMultiplier DescentWeightedCauchy.firstElementRowMap
  ring
