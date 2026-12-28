module

public import OAI.NumberTheory.DirichletL.Descent.FirstCanonicalEnergy
public import OAI.NumberTheory.DirichletL.Descent.FirstFamilySource

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic

open scoped SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def firstCanonicalCoefficient (b) (C)
    (negative) (Ψ : O→*ℂ) (m d : O) (H) (x : Ideal O×O)  :=
  firstBareCubeCoefficient p hp hg hcop b.support (fun i=>b.leftExponent i+b.rightExponent i)
    b.leftBit b.rightBit negative
    (canonicalCubeResidual p hg b C negative Ψ m (ConcretePrimeRowBridge.idealGenerator x.1) H) d

lemma first_unblocked_physical (F) (C₁ C₂)
    (W₁ W₂) (Φ) (A₁ A₂ C R K) (d h) :
    firstBlockedPhysicalRows p hg F (fun _=>1) C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h =
      firstPhysicalCommonRows p hg F C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h := by
  rw [firstPhysicalCommonRows_indexed]
  simp only [firstBlockedPhysicalRows,one_mul]
