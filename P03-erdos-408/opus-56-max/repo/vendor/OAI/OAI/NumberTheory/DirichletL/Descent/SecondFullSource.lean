module

public import OAI.NumberTheory.DirichletL.Descent.SecondParentRadial
public import OAI.NumberTheory.DirichletL.Descent.SecondCenterSector

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic RayFourExpansion

open scoped Classical SchwartzMap

open InverseInitialArithmetic (sourceIdeal)

open InversePrincipalEnergy InverseSecondPrincipalCaller

noncomputable section

variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ] [Fintype κ]
  (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

theorem first_parent_full_second_source
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i,ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    {Jo : ℕ} (parent : SecondParentSource ι Jo) (F D : Finset ι)
    (hq : parent.quotient = sourceIdeal p D)
    (negative) (χ) (Ψ : Eis →* ℂ) (m)
    (slots : Finset σ) (lists) (coeff)
    (hD : ∀ i∈slots,Disjoint (lists i) D)
    (om : 𝓢(ℝ,ℂ)) (a b : ℝ) (ha : 0<a) (hs : Function.support om⊆Set.Icc a b)
    (X height Y) (hX : 0<X) (hY : 0<Y) (core)
    (R) (label) :
    let Ψ₀ := firstCoreTwist negative χ Ψ core
    let V := principalWindow om a b ha hs negative height
    let H₀ := markedRadial p slots lists coeff ∅ V X
    let K := secondVariableCutoff p parent R
    firstFreshSecondPoisson p hp hg hinj F D parent.cube.support
      (fun i => parent.cube.leftExponent i+parent.cube.rightExponent i)
      parent.cube.leftBit parent.cube.rightBit negative χ Ψ m (primeMark slots lists coeff) om X
      (∏ i∈parent.firstCommon,p i) (secondParentDivisor p parent) core height Y =
    truncatedSecondZero p hg F Ψ₀ (secondParentPuncture p m parent)
      (secondParentLabel p parent) (secondParentDivisor p parent) H₀ rowMajorant Y K +
    ∑ ray : SecondRayIndex,∑ residual∈F.powerset,∑ j : κ,
      (Y : ℂ)*secondRayCoefficient ray *
        ∑ x∈(secondDyadicSector F K residual label j).image (attachSecondExpansion parent),
          actualSecondSignedWeight p hp hcop hg Ψ₀ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
            actualSecondProfileRow p hp hcop hg F (secondInheritedProfile p x Ψ₀ m ray)
              slots slots lists lists coeff coeff V V rowMajorant Y X +
    secondSourceTail p hp hg hinj F Ψ₀ (secondParentPuncture p m parent)
      (secondParentLabel p parent) (secondParentDivisor p parent) H₀ rowMajorant Y K := by
  intro Ψ₀ V H₀ K
  have hret := show truncatedSecondSource p hp hg hinj F Ψ₀ (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent) (fun U => primeMark slots lists coeff U*V (OAI.FirstPassCubeLabels.primeProductNorm p U/X)) rowMajorant Y (secondVariableCutoff p parent R) = truncatedSecondZero p hg F Ψ₀ (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent) (fun U => primeMark slots lists coeff U*V (OAI.FirstPassCubeLabels.primeProductNorm p U/X)) rowMajorant Y (secondVariableCutoff p parent R) + ∑ z : SecondRayIndex,∑ residual∈F.powerset,∑ j : κ, (Y : ℂ)*secondRayCoefficient z * ∑ x∈(secondDyadicSector F (secondVariableCutoff p parent R) residual label j).image (attachSecondExpansion parent), actualSecondSignedWeight p hp hcop hg Ψ₀ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x * actualSecondProfileRow p hp hcop hg F (secondInheritedProfile p x Ψ₀ m z) slots slots lists lists coeff coeff V V rowMajorant Y X by
      rw [truncatedSecondSource_eq_zero_add_dyadic p hp hcop hg hinj hc hpr
        F Ψ₀ (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent)
        (fun U => primeMark slots lists coeff U*V _) rowMajorant Y (secondVariableCutoff p parent R) label]
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro residual hresidual
      apply Finset.sum_congr rfl
      intro j hj
      have he := show secondExpansionSource p hp hcop hg F Ψ₀ (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent) z (OAI.SecondPassArithmetic.secondDyadicSector F (OAI.SevenEighths.InverseMoment.secondVariableCutoff p parent R) residual label j) (fun U => primeMark slots lists coeff (∅ ∪ U) * V (OAI.FirstPassCubeLabels.primeProductNorm p U/X)) (fun U => primeMark slots lists coeff (∅ ∪ U) * V (OAI.FirstPassCubeLabels.primeProductNorm p U/X)) rowMajorant Y = (Y : ℂ)*secondRayCoefficient z * ∑ x ∈ OAI.SecondPassArithmetic.secondDyadicSector F (OAI.SevenEighths.InverseMoment.secondVariableCutoff p parent R) residual label j, secondSignedSourceWeight p hp hcop hg Ψ₀ (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent) z x * actualSecondProfileRow p hp hcop hg F (expansionProfileData p Ψ₀ (secondParentPuncture p m parent) (secondParentLabel p parent) (secondParentDivisor p parent) z (∅) (∅) x) slots slots lists lists coeff coeff V V rowMajorant Y X by
          rw [secondExpansionSource_marked_profile p hp hcop hg hinj hpr (hE := (fun x hx => (show x.sourceCommon ⊆ F ∧ x.divisor ⊆ x.sourceCommon ∧ x.overlap ⊆ F ∧ x.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p (attachSecondExpansion parent x)) (R x.sourceCommon x.divisor) by
              obtain ⟨hx,hlabel⟩ := Finset.mem_filter.mp hx
              obtain ⟨hx,hresidual⟩ := Finset.mem_filter.mp hx
              exact (mem_secondExpansionPool _ _ _).mp hx).2.1))]
          simp only [expansionProfileWeight_eq_signed,Finset.mul_sum,mul_assoc]
      simp only [Finset.empty_union] at he
      rw [he]
      congr 1
      rw [Finset.sum_image (fun x hx y hy h => attachSecondExpansion_injective parent h)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [attached_inherited_profile,attached_signed_weight]
  rw [←show H₀= fun U=>primeMark slots lists coeff U*V _ by
      funext U
      simp only [H₀,markedRadial,Finset.empty_union]] at hret
  calc
    _ = _ :=
      first_fresh_parent_radial_truncated p hp hg hinj hc parent F D hq negative χ Ψ m
        slots lists coeff hD om a b ha hs X height Y hX hY core K
    _ = _ := congrArg (fun v=>v + secondSourceTail p hp hg hinj F Ψ₀ (secondParentPuncture p m parent)
        (secondParentLabel p parent) (secondParentDivisor p parent) H₀ rowMajorant Y K) hret
