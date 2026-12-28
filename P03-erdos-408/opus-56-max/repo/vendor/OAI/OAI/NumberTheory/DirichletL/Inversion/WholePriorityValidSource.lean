module

public import OAI.NumberTheory.DirichletL.Descent.WholeRetainedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseWholePriorityValidSource

open ActualEisensteinCubic SecondPassArithmetic InverseMoment InverseFirstPriorityParents InversePrioritySecondSource RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

variable {Jo : ℕ}

variable (p : ι→O) [∀ i,(Ideal.span {p i}).IsMaximal]

variable (hp : ∀ i,p i≠0) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

variable (hinj : Function.Injective (fun i=>Ideal.span {p i})) (pool : Finset ι) (b : CubeCoordinates ι) (C E extra : Finset ι)

def wholePriorityPoisson (negative)
    (Ψ) (m) (slots J) (lists : σ→Finset ι) (a)
    (om) (X t Y) (r : RayCharacter×RayCharacter) (core) (D)  :=
  firstFreshSecondPoisson p hp hg hinj pool D b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit negative
    (if negative then r.1 else r.2) Ψ m
    (fun U=>primeMark (slots\J)
      (fun i=>lists i\(extra∪((if negative then b.rightDivisor else b.leftDivisor)∪C) ∪D)) a U)
    om X (∏ i∈C,p i) (primeSubsetGenerator (fun i=>Ideal.span {p i}) E) core t Y

theorem parentPoisson_fixed_whole (D : Finset ι)
    (old : Fin Jo→SmoothMobiusCorrection.PrimeIdeal) (negative : Bool)
    (Ψ : O→*ℂ) (m : O) (slots J : Finset σ) (lists) (a)
    (om) (X t Y) (r) (core) :
    parentPoisson p hp hg hinj pool negative Ψ m slots J (fun i=>lists i\extra) a om X t Y r core
      (parent p (fixedPoint b C E old D)) =
    wholePriorityPoisson p hp hg hinj pool b C E extra negative Ψ m slots J lists a om X t Y r core D := by
  unfold parentPoisson wholePriorityPoisson
  rw [quotientSupport_parent p hinj,show residualLists p negative (fun i=>lists i\extra) (parent p (fixedPoint b C E old D)) = fun i=>lists i\(extra∪((if negative then b.rightDivisor else b.leftDivisor)∪C) ∪D) by
      funext i
      unfold residualLists
      rw [quotientSupport_parent p hinj]
      change (lists i\extra)\((if negative then b.rightDivisor else b.leftDivisor)∪C ∪D)=_
      grind]
  rfl
