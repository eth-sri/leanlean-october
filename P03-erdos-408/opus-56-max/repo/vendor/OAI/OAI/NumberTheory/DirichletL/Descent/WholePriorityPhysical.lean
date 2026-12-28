module

public import OAI.NumberTheory.DirichletL.Descent.WholePriorityParents
public import OAI.NumberTheory.DirichletL.Inversion.PrioritySecondSource

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseMomentWholePriorityPhysical

open ActualEisensteinCubic SecondPassArithmetic InverseMoment InversePrioritySecondSource InversePrincipalEnergy RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ] [Fintype κ]

variable {Jo : ℕ} (p : ι→O) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def fullPhysical (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (extra : CubeCoordinates ι→Finset ι) (pool)
    (negative) (Ψ : O→*ℂ) (m)
    (slots J) (lists : σ→Finset ι) (a)
    (V) (X Y) (r : RayCharacter×RayCharacter) (core)
    (R) (label)
    (y : SecondParentSource ι Jo)  :=
  let Ψ₀ := firstCoreTwist negative (if negative then r.1 else r.2) Ψ core
  let ll := fun i=>lists i\extra y.cube
  let H := markedRadial p (slots\J) (residualLists p negative ll y) a ∅ V X
  let K := secondVariableCutoff p y R
  truncatedSecondZero p hg pool Ψ₀ (secondParentPuncture p m y)
      (secondParentLabel p y) (secondParentDivisor p y) H rowMajorant Y K +
    ∑ ray : SecondRayIndex,∑ residual∈pool.powerset,∑ j : κ,
      Y *secondRayCoefficient ray *
        ∑ x∈(secondDyadicSector pool K residual label j).image (attachSecondExpansion y),
          retainedRow p hp hcop hg pool negative Ψ₀ m slots J ll a V X Y ray x +
    secondSourceTail p hp hg hinj pool Ψ₀ (secondParentPuncture p m y)
      (secondParentLabel p y) (secondParentDivisor p y) H rowMajorant Y K
