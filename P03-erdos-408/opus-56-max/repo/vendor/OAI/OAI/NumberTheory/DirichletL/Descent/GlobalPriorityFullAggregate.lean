module

public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityFullBranches

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMoment

open SecondPassArithmetic RayFourExpansion InversePrioritySecondSource InverseFirstPriorityParents InverseMomentWholePriorityParents

local notation "O"=>ActualEisensteinCubic.O

variable {ι σ:Type}[DecidableEq ι][DecidableEq σ]{Jo:ℕ}

variable (p:ι→O)[∀i,(Ideal.span {p i}).IsMaximal](hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

variable (hp : ∀i,p i≠0) (hinj : Function.Injective (fun i=>Ideal.span {p i})) (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι) (original : Finset (Source ι Jo)) (w : Source ι Jo→ℂ) (negative : Bool) (Ψ : O→*ℂ) (m : O) (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)

def globalPriorityOriginalEnergy
    (om)(X t Y) :=
  32*512 * 2 ^slots.card*∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
    (∑x∈original,globalPriorityOuter p hg negative Ψ m ray core w x*
      (‖primeMark J lists a (wholeExtractedSupport (fun x=>extra x.cube) negative x)‖^2:ℝ)*
      parentPoisson p hp hg hinj pool negative Ψ m slots J (fun i=>lists i\extra x.cube)
        a om X t Y ray core (parent p x)).re

def globalPriorityTailAggregate
    (V)(X Y)(R) :=
  32*512 * 2 ^slots.card*∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
    ‖∑y∈wholeAssignedParents p (fun x=>extra x.cube) original negative J lists,
      coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) y*
      priorityTailParent p hg hp hinj extra pool negative
        (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
        m slots J lists a V X Y R y‖
