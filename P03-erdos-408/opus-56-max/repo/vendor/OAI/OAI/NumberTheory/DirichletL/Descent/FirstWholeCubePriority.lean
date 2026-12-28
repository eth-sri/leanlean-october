module

public import OAI.NumberTheory.DirichletL.Descent.FirstActualPriorityEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic RayFourExpansion

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι→O) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def firstWholePrioritySecondEnergy (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (F) (b : CubeCoordinates ι) (C extra) (negative : Bool)
    (Ψ : O→*ℂ) (m d : O) (slots) (lists) (a : σ→ι→ℂ)
    (selector : Finset ι→ℂ) (ω) (X t Y)  :=
  let A := extra∪((if negative then b.rightDivisor else b.leftDivisor)∪C)
  32*512 * 2 ^slots.card * ∑ r : RayCharacter×RayCharacter,∑ D∈F.powerset,
    ‖crossCoeff r.1 r.2‖*‖selector D‖ *∑ core : FirstCoreIndex,
      ‖firstCoreOuter p hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit negative Ψ m D core‖ *
      ∑ J∈slots.powerset,‖primeMark J lists a (A∪D)‖^2 *
        (firstFreshSecondPoisson p hp hg hinj F D b.support (fun i=>b.leftExponent i+b.rightExponent i)
          b.leftBit b.rightBit negative (if negative then r.1 else r.2) Ψ m
          (fun U=>primeMark (slots\J) (fun i=>lists i\(A∪D)) a U)
          ω X (∏i∈C,p i) d core t Y).re
