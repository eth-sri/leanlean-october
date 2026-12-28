module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileCells

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMomentFirstOriginalProfile

open InverseMoment ActualEisensteinCubic SecondPassArithmetic

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

variable (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]

variable (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))

variable (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def coefficient (Ψ) (m) (mark : (ι→₀ℕ)→Finset ι→ℂ) (negative)
    (x : OriginalIndex ι)  :=
  firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 negative Ψ m (divisorElement p x.1)
    (mark (if negative then x.1.1.rightExponent else x.1.1.leftExponent)) x.2

variable (β : Ideal O→(ι→₀ℕ)→ℂ) (R : CubeCoordinates ι→Finset ι→Ideal O→Finset ι→ℝ) (Ψ : O→*ℂ) (m : O)

def weight
    (x : OriginalIndex ι)  :=
  retainedCubeWeight p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m
    (divisorElement p x.1) (firstOriginalWeight p β R x.1) x.2

def sourceSummand
    (mark) (W) (Φ) (K)
    (x) (j)  :=
  weight p hp hcop hg β R Ψ m x *
    firstCommonWeight p hg (coefficient p hp hcop hg Ψ m mark true x)
      (coefficient p hp hcop hg Ψ m mark false x) x.2.2 j *
    firstNormProfile (fun y=>star (W y)) W Φ (fun _ _=>1) K
      (firstCommonNorms p (leftNorm p x) (rightNorm p x) (commonNorm p x) (activeNorm p x)
        (divisorElement p x.1) x.2.2 j)
