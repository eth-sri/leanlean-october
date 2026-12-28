module

public import OAI.NumberTheory.DirichletL.Detector.SixthArray

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve HeckeInverseAmplification

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

abbrev SixthInnerIndex := HeckeInverseAmplification.NonzeroIdeal× (Id×Id)×Id

def sixthRawEquiv : FreeRow×SixthInnerIndex ≃ RawHighIndex :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr sixthFrequencyEquiv (Equiv.refl _))

def nonzeroLastEquiv : SixthInnerIndex ≃ {p : (Id×Id)× Id×Id // p.2.2≠0} where
  toFun p := ⟨(p.2.1,(p.2.2,p.1.val)),p.1.property⟩
  invFun p := (⟨p.val.2.2,p.property⟩,(p.val.1,p.val.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : Finset Id)

section
variable (D : Id) (η : HeckeFamily.Character) (u : O) (x w z : ℂ)

lemma markedIdealHighSummand_last_zero (I J K) :
    markedIdealHighSummand S D η u x w z I J K 0=0 := by
  simp only [markedIdealHighSummand,bareIdealHighSummand,bareIdealHighCoefficient,
    dite_eq_right (show ¬(Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported (0:Id)) from fun h=>h.2.2.2.2.1 rfl),zero_mul,mul_zero]

lemma markedIdealHighSeries_eq_sixth_inner :
    markedIdealHighSeries S D η u x w z=
      ∑'p : SixthInnerIndex,markedIdealHighSummand S D η u x w z p.2.1.1 p.2.1.2 p.2.2 p.1.val := by
  have he := nonzeroLastEquiv.tsum_eq (fun p=>
    markedIdealHighSummand S D η u x w z p.val.1.1 p.val.1.2 p.val.2.1 p.val.2.2)
  change ∑'p : SixthInnerIndex,markedIdealHighSummand S D η u x w z p.2.1.1 p.2.1.2 p.2.2 p.1.val =_ at he
  rw [he]
  unfold markedIdealHighSeries
  symm
  apply tsum_subtype_eq_of_support_subset
    (f:=fun p=>markedIdealHighSummand S D η u x w z p.1.1 p.1.2 p.2.1 p.2.2)
    (s:={p : (Id×Id)× Id×Id | p.2.2≠0})
  intro p hp hz
  apply hp
  grind [markedIdealHighSummand_last_zero]

end

theorem rawArithmeticSeries_eq_sixth_high (hS : ∀P∈S,P.IsMaximal)
    (hprime : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S)
    (D) (η) (x w z)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1<z.re) :
    rawArithmeticSeries S D η (calibrationForSet S hS) x w z=
      ∑'u : FreeRow,star ((calibrationForSet S hS).residueMonoid u.val)*
        frequencyWeight z ⟨u.val,u.property.1⟩*markedIdealHighSeries S D η u.val x w z := by
  let mask : NonzeroFrequency→ℂ := fun H=>star ((calibrationForSet S hS).residueMonoid H.val)
  have hm (H : NonzeroFrequency) : ‖mask H‖≤1 := by
    simpa only [mask,norm_star] using (calibrationForSet S hS).residueMonoid_norm_le_one H.val
  have ht : Summable (fun p=>
      fullHighCoefficient S D η (fun H=>star ((calibrationForSet S hS).residueMonoid H.val)) x w z
        (rawHighEmbedding (sixthRawEquiv p))) := ((fullHighSummand_summable S D η x w z hx hw hz mask hm).comp_injective
              rawHighEmbedding_injective).comp_injective sixthRawEquiv.injective
  unfold rawArithmeticSeries
  rw [←sixthRawEquiv.tsum_eq, ht.tsum_prod]
  apply tsum_congr
  intro u
  rw [markedIdealHighSeries_eq_sixth_inner,←tsum_mul_left]
  apply tsum_congr
  intro p
  change star ((calibrationForSet S hS).residueMonoid (sixthFrequencyEquiv (u,p.1)).val)*
    frequencyWeight z (sixthFrequencyEquiv (u,p.1))*
      markedIdealHighSummand S D η (sixthFrequencyEquiv (u,p.1)).val x w z p.2.1.1 p.2.1.2 p.2.2 1=_
  rw [sixthFrequencyWeight, sixthFrequencyEquiv_apply,calibration_sixth_frequency_mask]
  by_cases hL : ∀P∈S,¬P∣(u,p.1).2.val
  · have hb := show bareIdealHighCoefficient η (sixthFrequencyEquiv (u,p.1)).val p.2.1.1 p.2.1.2 p.2.2 1= bareIdealHighCoefficient η (u,p.1).1.val p.2.1.1 p.2.1.2 p.2.2 (u,p.1).2.val by
      have hL := (supported_of_source_exclusions S hbad (u,p.1).2.val (u,p.1).2.property hL)
      rw [show (sixthFrequencyEquiv (u,p.1)).val=(u,p.1).1.val* CompletedGauss.primaryGenerator (u,p.1).2.val ^6 by
          rw [sixthFrequencyEquiv_apply, show OAI.ConcretePrimeRowBridge.idealGenerator (u,p.1).2.val ^6= CompletedGauss.primaryGenerator (u,p.1).2.val ^6 by
              have he : Ideal.span {OAI.ConcretePrimeRowBridge.idealGenerator (u,p.1).2.val}=Ideal.span {CompletedGauss.primaryGenerator (u,p.1).2.val} :=
                (OAI.ConcretePrimeRowBridge.span_idealGenerator (u,p.1).2.val).trans
                  (CompletedGauss.primaryGenerator_spec (u,p.1).2.val
                    (supported_primaryGenerator_ne_zero (u,p.1).2.val hL)).1.symm
              obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
              have hh := congrArg (fun a=>a^6) hu
              simpa only [mul_pow,CanonicalUnitEuler.unit_pow_six,mul_one] using hh]]
      unfold bareIdealHighCoefficient
      by_cases h : Squarefree p.2.1.1 ∧ Supported p.2.1.1 ∧ Supported p.2.1.2 ∧ Supported p.2.2
      · simp only [h.1,h.2.1,h.2.2.1,h.2.2.2,hL,supported_one_ideal,and_self,dite_eq_left]
        congr 1
        simp only [OAI.CompletedGauss.primaryGenerator_one,one_pow,mul_one]
      grind
    rw [sixthFrequencyEquiv_apply] at hb
    simp only [ite_eq_left hL,mul_one,markedIdealHighSummand,highIdealMask,ite_eq_left (fun P hP=> (hprime P hP).not_dvd_one),
      bareIdealHighSummand,hb]
    have hw1 : OAI.CubicEisenstein.fullIdealWeight (6*z) 1=1 := (IdealEuler.normWeight (6*z)).map_one
    grind
  · simp only [ite_eq_right hL,mul_zero,zero_mul,markedIdealHighSummand,highIdealMask]
