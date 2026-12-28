module

public import OAI.NumberTheory.DirichletL.Descent.SecondSourceAttachment

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic

open scoped Classical

noncomputable section

variable {ι : Type*} [DecidableEq ι]

variable (p : ι → Eis) [∀ i,(Ideal.span {p i}).IsMaximal]

def secondVariableCutoff {Jo } (parent : SecondParentSource ι Jo) (R : Finset ι → Finset ι → ℝ)
    (G E)  :=
  childFrequencyBall (secondParentDivisor p parent*primeSubsetGenerator (fun i => Ideal.span {p i}) E) (R G E)
