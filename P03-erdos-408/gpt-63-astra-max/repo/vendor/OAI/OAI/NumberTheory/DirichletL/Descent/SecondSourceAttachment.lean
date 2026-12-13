module

public import OAI.NumberTheory.DirichletL.Descent.SecondModeIntegral
public import OAI.NumberTheory.DirichletL.Descent.SecondWholeMass
public import OAI.NumberTheory.DirichletL.Descent.SecondBalancedSource
public import OAI.NumberTheory.DirichletL.Descent.SecondNormalizedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open InverseInitialArithmetic (sourceIdeal)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

@[ext] structure SecondParentSource (ι : Type*) (Jo : ℕ) where
  cube : CubeCoordinates ι
  firstCommon : Finset ι
  firstDivisor : Finset ι
  quotient : EisIdeal
  oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal

section
variable {Jo : ℕ}

def attachSecondExpansion (parent : SecondParentSource ι Jo)
    (x : SecondExpansionData ι) : MarkedSecondSource ι Jo 0 where
  cube := parent.cube
  firstCommon := parent.firstCommon
  firstDivisor := parent.firstDivisor
  second := x
  quotient := parent.quotient
  oldAssigned := parent.oldAssigned
  newAssigned := Fin.elim0

def secondParentOf (x : MarkedSecondSource ι Jo 0) : SecondParentSource ι Jo where
  cube := x.cube
  firstCommon := x.firstCommon
  firstDivisor := x.firstDivisor
  quotient := x.quotient
  oldAssigned := x.oldAssigned

omit [DecidableEq ι] in
theorem attachSecondExpansion_injective (parent : SecondParentSource ι Jo) :
    Function.Injective <| attachSecondExpansion parent := fun x y h => congrArg MarkedSecondSource.second h

omit [DecidableEq ι] in
theorem attachSecondExpansion_recover (x : MarkedSecondSource ι Jo 0) :
    attachSecondExpansion (secondParentOf x) x.second = x := by
  apply MarkedSecondSource.ext <;> try rfl
  funext i
  exact Fin.elim0 i

end
variable (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

section
variable {Jo : ℕ}

section
variable (parent : SecondParentSource ι Jo)

def secondParentLabel : Eis :=
  (∏ i∈parent.firstCommon,p i)*jLabel p parent.cube.support
    (fun i => parent.cube.leftExponent i+parent.cube.rightExponent i)
    parent.cube.leftBit parent.cube.rightBit

def secondParentDivisor : Eis :=
  primeSubsetGenerator (spans p) parent.firstDivisor

end

def secondParentPuncture (m : Eis) (parent : SecondParentSource ι Jo) : Eis :=
  m*ConcretePrimeRowBridge.idealGenerator parent.quotient*
    b0Label p parent.cube.support (fun i => parent.cube.leftExponent i+parent.cube.rightExponent i)
      parent.cube.leftBit parent.cube.rightBit*secondParentDivisor p parent

variable (parent : SecondParentSource ι Jo) (x : SecondExpansionData ι) (Ψ : Eis →* ℂ) (m : Eis)
  (z : SecondRayIndex)

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem attached_inherited_profile :
    secondInheritedProfile p (attachSecondExpansion parent x) Ψ m z =
      expansionProfileData p Ψ (secondParentPuncture p m parent)
        (secondParentLabel p parent) (secondParentDivisor p parent) z ∅ ∅ x := rfl

theorem attached_signed_weight :
    actualSecondSignedWeight p hp hcop hg Ψ
      (m*ConcretePrimeRowBridge.idealGenerator (attachSecondExpansion parent x).quotient) z
      (attachSecondExpansion parent x) =
    secondSignedSourceWeight p hp hcop hg Ψ (secondParentPuncture p m parent)
      (secondParentLabel p parent) (secondParentDivisor p parent) z x := rfl

end

theorem secondExpansionSource_attached
    (hinj : Function.Injective <| spans p)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    {Jo : ℕ} (parent : SecondParentSource ι Jo)
    (source : Finset <| SecondExpansionData ι) (hE : ∀ x∈source,x.divisor ⊆ x.sourceCommon)
    (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex)
    (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂ : σ → ι → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (X Y : ℝ) :
    secondExpansionSource p hp hcop hg pool Ψ (secondParentPuncture p m parent)
      (secondParentLabel p parent) (secondParentDivisor p parent) z source
      (fun U => primeMark slots₁ lists₁ a₁ U*W₁ (primeProductNorm p U/X))
      (fun U => primeMark slots₂ lists₂ a₂ U*W₂ (primeProductNorm p U/X)) Φ Y =
    (Y : ℂ)*secondRayCoefficient z *
      ∑ x∈source.image <| attachSecondExpansion parent,
        actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x *
          actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z)
            slots₁ slots₂ lists₁ lists₂ a₁ a₂ W₁ W₂ Φ Y X := by
  have he := secondExpansionSource_signed_profile p hp hcop hg hinj hpr pool Ψ
    (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent)
    z source hE ∅ ∅ slots₁ slots₂ lists₁ lists₂ a₁ a₂ W₁ W₂ Φ X Y
  simp only [Finset.empty_union] at he
  rw [he]
  congr 1
  rw [Finset.sum_image fun x hx y hy h => attachSecondExpansion_injective parent h]
  apply Finset.sum_congr rfl
  intro x hx
  rfl

end OAI.SevenEighths.InverseMoment
