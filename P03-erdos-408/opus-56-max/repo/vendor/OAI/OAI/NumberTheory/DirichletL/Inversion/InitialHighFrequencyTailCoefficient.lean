module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailSource
public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailGeometry
public import OAI.NumberTheory.DirichletL.Descent.FirstWholeMarkedColumns

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialHighFrequencyTail

open FirstCauchyArithmetic SecondPassArithmetic InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialRayAttachment

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι] (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def originalCoefficient (Ψ) (j) (mark : Finset ι→ℂ)
    (x) (ρ)  :=
  initialBeta p Ψ j x.common * UniqueFactorizationMonoid.moebius (sourceIdeal p x.divisor) *
    supportMobius (fun i=>Ideal.span {p i}) x.overlap * secondRayCoefficient ρ *
  star (initialColumn p hp hcop hg (secondRayMinus Ψ ρ) j (∏ i∈x.common,p i)
    (divisor p x) x.frequency (fun A=>mark (x.common∪A)) (x.overlap∪x.left)) *
  initialColumn p hp hcop hg (secondRayPlus Ψ ρ) j (∏ i∈x.common,p i)
    (divisor p x) (-x.frequency) (fun A=>mark (x.common∪A)) (x.overlap∪x.right)
