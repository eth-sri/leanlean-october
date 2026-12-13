module

public import OAI.NumberTheory.DirichletL.Detector.SixthMask
public import OAI.NumberTheory.DirichletL.Detector.RawArithmetic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve HeckeInverseAmplification
open CubicEisenstein

lemma bareIdealHighCoefficient_sixth (η : HeckeFamily.Character)
    (p : FreeRow×HeckeInverseAmplification.NonzeroIdeal) (hL : Supported p.2.val)
    (I J K : EisIdeal) :
    bareIdealHighCoefficient η (sixthFrequencyEquiv p).val I J K 1=
      bareIdealHighCoefficient η p.1.val I J K p.2.val := by
  rw [sixthFrequencyEquiv_primary p hL]
  unfold bareIdealHighCoefficient
  by_cases h : Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K
  · simp only [h.1,h.2.1,h.2.2.1,h.2.2.2,hL,supported_one_ideal,and_self,dite_eq_left]
    congr 1
    simp only [primaryGenerator_one,one_pow,mul_one]
  grind

lemma rawHighCoefficient_sixth (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (hprime : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S)
    (D : EisIdeal) (η : HeckeFamily.Character) (x w z : ℂ)
    (p : FreeRow×HeckeInverseAmplification.NonzeroIdeal) (I J K : EisIdeal) :
    fullHighCoefficient S D η
      (fun H=>star <| calibrationForSet S hS |>.residueMonoid H.val) x w z
      (rawHighEmbedding (sixthFrequencyEquiv p,((I,J),K)))=
    star (calibrationForSet S hS |>.residueMonoid p.1.val)*
      frequencyWeight z ⟨p.1.val,p.1.property.1⟩*
      markedIdealHighSummand S D η p.1.val x w z I J K p.2.val := by
  have hOne := fun P hP=> hprime P hP |>.not_dvd_one
  change star (calibrationForSet S hS |>.residueMonoid (sixthFrequencyEquiv p).val)*
    frequencyWeight z (sixthFrequencyEquiv p)*
      markedIdealHighSummand S D η (sixthFrequencyEquiv p).val x w z I J K 1=_
  rw [sixthFrequencyWeight]
  rw [sixthFrequencyEquiv_apply,calibration_sixth_frequency_mask]
  by_cases hL : ∀P∈S,¬P∣p.2.val
  · have hs := supported_of_source_exclusions S hbad p.2.val p.2.property hL
    have hb := bareIdealHighCoefficient_sixth η p hs I J K
    rw [sixthFrequencyEquiv_apply] at hb
    simp only [ite_eq_left hL,mul_one,markedIdealHighSummand,highIdealMask,ite_eq_left hOne,
      bareIdealHighSummand,hb]
    have hw1 : fullIdealWeight (6*z) (1:EisIdeal)=1 := IdealEuler.normWeight (6*z) |>.map_one
    rw [hw1]
    ring
  · simp only [ite_eq_right hL,mul_zero,zero_mul,markedIdealHighSummand,highIdealMask]

end
open scoped Classical
open CanonicalQuadraticSieve HeckeInverseAmplification

abbrev SixthInnerIndex := HeckeInverseAmplification.NonzeroIdeal×(EisIdeal×EisIdeal)×EisIdeal

def sixthRawEquiv : FreeRow×SixthInnerIndex ≃ RawHighIndex :=
  Equiv.prodAssoc _ _ _ |>.symm.trans
    <| Equiv.prodCongr sixthFrequencyEquiv <| Equiv.refl _

def nonzeroLastEquiv : SixthInnerIndex ≃ {p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal // p.2.2≠0} where
  toFun p := ⟨(p.2.1,(p.2.2,p.1.val)),p.1.property⟩
  invFun p := (⟨p.val.2.2,p.property⟩,(p.val.1,p.val.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : EisIdeals)

section
variable (D : EisIdeal) (η : HeckeFamily.Character) (u : Eis) (x w z : ℂ)

lemma markedIdealHighSummand_last_zero (I J K : EisIdeal) :
    markedIdealHighSummand S D η u x w z I J K 0=0 := by
  have hz : ¬(Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported (0:EisIdeal)) :=
    fun h=>h.2.2.2.2.1 rfl
  simp only [markedIdealHighSummand,bareIdealHighSummand,bareIdealHighCoefficient,
    dite_eq_right hz,zero_mul,mul_zero]

lemma markedIdealHighSeries_eq_sixth_inner :
    markedIdealHighSeries S D η u x w z=
      ∑'p : SixthInnerIndex,markedIdealHighSummand S D η u x w z p.2.1.1 p.2.1.2 p.2.2 p.1.val := by
  have he := nonzeroLastEquiv.tsum_eq fun p=>
    markedIdealHighSummand S D η u x w z p.val.1.1 p.val.1.2 p.val.2.1 p.val.2.2
  change (∑'p : SixthInnerIndex,markedIdealHighSummand S D η u x w z p.2.1.1 p.2.1.2 p.2.2 p.1.val)=_ at he
  rw [he]
  unfold markedIdealHighSeries
  symm
  apply tsum_subtype_eq_of_support_subset
    (f:=fun p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal=>markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2)
    (s:={p : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal | p.2.2≠0})
  intro p hp hz
  apply hp
  change markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2=0
  rw [hz,markedIdealHighSummand_last_zero]

end

theorem rawArithmeticSeries_eq_sixth_high (hS : ∀P∈S,P.IsMaximal)
    (hprime : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S)
    (D : EisIdeal) (η : HeckeFamily.Character) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1<z.re) :
    rawArithmeticSeries S D η (calibrationForSet S hS) x w z=
      ∑'u : FreeRow,star (calibrationForSet S hS |>.residueMonoid u.val)*
        frequencyWeight z ⟨u.val,u.property.1⟩*markedIdealHighSeries S D η u.val x w z := by
  let mask : NonzeroFrequency→ℂ := fun H=>star <| calibrationForSet S hS |>.residueMonoid H.val
  have hm (H : NonzeroFrequency) : ‖mask H‖≤1 := by
    simpa only [mask,norm_star] using calibrationForSet S hS |>.residueMonoid_norm_le_one H.val
  have hs := fullHighSummand_summable S D η x w z hx hw hz mask hm |>.comp_injective
    rawHighEmbedding_injective
  have ht : Summable fun p : FreeRow×SixthInnerIndex=>
      fullHighCoefficient S D η (fun H=>star <| calibrationForSet S hS |>.residueMonoid H.val) x w z
        <| rawHighEmbedding <| sixthRawEquiv p := hs.comp_injective sixthRawEquiv.injective
  unfold rawArithmeticSeries
  rw [←sixthRawEquiv.tsum_eq]
  rw [ht.tsum_prod]
  apply tsum_congr
  intro u
  rw [markedIdealHighSeries_eq_sixth_inner,←tsum_mul_left]
  apply tsum_congr
  intro p
  exact rawHighCoefficient_sixth S hS hprime hbad D η x w z (u,p.1) p.2.1.1 p.2.1.2 p.2.2

end OAI.SevenEighths.ProbePhysical
