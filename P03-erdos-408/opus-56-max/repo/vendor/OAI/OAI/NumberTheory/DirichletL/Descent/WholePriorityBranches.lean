module

public import OAI.NumberTheory.DirichletL.Descent.WholePriorityCollapse

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMoment

open SecondPassArithmetic InversePrioritySecondSource

variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ] {Jo:ℕ}

variable (p:ι→Eis) [∀i,(Ideal.span {p i}).IsMaximal]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def priorityZeroParent (extra:CubeCoordinates ι→Finset ι) (pool)
    (negative) (Ψ:Eis→*ℂ) (m) (slots assigned)
    (lists:σ→Finset ι) (a) (V) (X Y)
    (R) (y:SecondParentSource ι Jo) :=
  truncatedSecondZero p hg pool Ψ (secondParentPuncture p m y)
    (secondParentLabel p y) (secondParentDivisor p y)
    (InversePrincipalEnergy.markedRadial p (slots\assigned)
      (residualLists p negative (fun i=>lists i\extra y.cube) y) a ∅ V X)
    rowMajorant Y (secondVariableCutoff p y R)

def priorityTailParent (hp:∀i,p i≠0) (hinj:Function.Injective (fun i=>Ideal.span {p i}))
    (extra:CubeCoordinates ι→Finset ι) (pool)
    (negative) (Ψ:Eis→*ℂ) (m) (slots assigned)
    (lists:σ→Finset ι) (a) (V) (X Y)
    (R) (y:SecondParentSource ι Jo) :=
  secondSourceTail p hp hg hinj pool Ψ (secondParentPuncture p m y)
    (secondParentLabel p y) (secondParentDivisor p y)
    (InversePrincipalEnergy.markedRadial p (slots\assigned)
      (residualLists p negative (fun i=>lists i\extra y.cube) y) a ∅ V X)
    rowMajorant Y (secondVariableCutoff p y R)
