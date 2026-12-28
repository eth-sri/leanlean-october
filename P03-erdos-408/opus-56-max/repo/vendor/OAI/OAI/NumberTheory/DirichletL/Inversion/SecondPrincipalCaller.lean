module

public import OAI.NumberTheory.DirichletL.Descent.FirstToSecond
public import OAI.NumberTheory.DirichletL.Descent.PrincipalChild

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseSecondPrincipalCaller

open FirstPassCubeLabels SecondPassArithmetic FourierBridge SecondPassIntegration CompletedHeight InverseMoment InversePrincipalEnergy

section
variable (om : 𝓢(ℝ,ℂ)) (a b : ℝ) (ha : 0<a) (hs : Function.support om ⊆ Set.Icc a b)

section
variable (negative : Bool) (t : ℝ)

def principalWindow  :=
  if negative then conjugateProfile (uniformTwistedSchwartz om a b ha hs (om.smooth ⊤) t)
  else uniformTwistedSchwartz om a b ha hs (om.smooth ⊤) t

section
variable (x : ℝ)

theorem principalWindow_apply :
    principalWindow om a b ha hs negative t x =
      if negative then normTwistedSource (fun y => star (om y)) (-t) x
      else normTwistedSource om t x := by
  cases negative <;> simp only [principalWindow,Bool.false_eq_true,ite_false,ite_true,
    conjugateProfile_apply,uniformTwistedSchwartz_apply,normTwistedSource,
    star_mul,logPhase_conjugate,mul_comm]

theorem principalWindow_norm :
    ‖principalWindow om a b ha hs negative t x‖=‖om x‖ := by
  rw [principalWindow_apply]
  cases negative <;> simp [normTwistedSource,logPhase_norm]

end

theorem principalWindow_support :
    Function.support (principalWindow om a b ha hs negative t) = Function.support om := by
  ext x
  change _≠0 ↔ _≠0
  rw [←norm_ne_zero_iff,principalWindow_norm,norm_ne_zero_iff]

theorem principalWindow_seminorm_zero :
    SchwartzMap.seminorm ℝ 0 0 (principalWindow om a b ha hs negative t)=
      SchwartzMap.seminorm ℝ 0 0 om := by
  apply le_antisymm
  · apply SchwartzMap.seminorm_le_bound ℝ 0 0 _ (apply_nonneg _ _)
    intro x
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,principalWindow_norm]
      using SchwartzMap.norm_le_seminorm ℝ om x
  · apply SchwartzMap.seminorm_le_bound ℝ 0 0 _ (apply_nonneg _ _)
    intro x
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,principalWindow_norm]
      using SchwartzMap.norm_le_seminorm ℝ (principalWindow om a b ha hs negative t) x

end

theorem principalWindow_upper (M) (hb : b≤Real.exp M)
    (negative) (t x) (hx : principalWindow om a b ha hs negative t x≠0) :
    x≤Real.exp M := by
  have hmem : x∈Function.support om := by
    rwa [←principalWindow_support om a b ha hs negative t]
  grind

end

section

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι→Eis) (hp : ∀ i,p i≠0)

include hp in

theorem firstCoreTest_markedRadial (slots : Finset σ) (lists)
    (coeff) (D U) (hDU : Disjoint D U)
    (hD : ∀ i∈slots,Disjoint (lists i) D)
    (om : 𝓢(ℝ,ℂ)) (a b) (ha : 0<a) (hs : Function.support om⊆Set.Icc a b)
    (negative) (X t) (hX : 0<X) :
    firstCoreTest (primeMark slots lists coeff) (fun u=>om (Real.exp u))
      (columnLog p (primeProductNorm p D*X)) negative (-t) D U =
    markedRadial p slots lists coeff ∅ (principalWindow om a b ha hs negative t) X U := by
  simp only [firstCoreTest, show primeMark slots lists coeff (D∪U)=primeMark slots lists coeff U by
      unfold primeMark
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      have hh := Finset.disjoint_left.mp (hD i hi) hk
      grind,
    show columnLog p (primeProductNorm p D*X) (D∪U)=Real.log (primeProductNorm p U/X) by
        unfold columnLog
        rw [primeProductNorm_union p D U hDU,
          mul_div_mul_left _ _ (primeProductNorm_pos p hp D).ne'],show ∀ y : ℝ,logPhase (-t) (-y)=logPhase t y by
        intro y
        unfold logPhase
        simp,
    Real.exp_log (div_pos (primeProductNorm_pos p hp U) hX),
    markedRadial,Finset.empty_union,principalWindow]
  cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    conjugateProfile_apply,uniformTwistedSchwartz_apply,normTwistedSource,star_mul] <;> ring

variable [∀ i,(Ideal.span {p i}).IsMaximal]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

variable (hinj : Function.Injective (fun i=>Ideal.span {p i}))
include hinj

theorem secondInputCoefficient_overlap_zero
    (Ψ : Eis→*ℂ) (m c d : Eis) (H) (D U)
    (hDU : ¬Disjoint D U) :
    secondInputCoefficient p hg Ψ (m*∏ i∈D,p i) c d H U=0 := by
  rw [secondInputCoefficient_fixed_mask (p := p) (hg := hg),commonProduct_mask p hg hinj]
  grind

include hp in

theorem firstCoreTest_coefficient
    (slots : Finset σ) (lists) (coeff) (D U)
    (hD : ∀ i∈slots,Disjoint (lists i) D)
    (om : 𝓢(ℝ,ℂ)) (a b) (ha : 0<a) (hs : Function.support om⊆Set.Icc a b)
    (negative) (X t) (hX : 0<X) (Ψ : Eis→*ℂ) (m c d : Eis) :
    secondInputCoefficient p hg Ψ (m*∏ i∈D,p i) c d
      (firstCoreTest (primeMark slots lists coeff) (fun u=>om (Real.exp u))
        (columnLog p (primeProductNorm p D*X)) negative (-t) D) U =
    secondInputCoefficient p hg Ψ (m*∏ i∈D,p i) c d
      (markedRadial p slots lists coeff ∅ (principalWindow om a b ha hs negative t) X) U := by
  by_cases hd : Disjoint D U
  · unfold secondInputCoefficient
    grind [firstCoreTest_markedRadial]
  grind [secondInputCoefficient_overlap_zero]
