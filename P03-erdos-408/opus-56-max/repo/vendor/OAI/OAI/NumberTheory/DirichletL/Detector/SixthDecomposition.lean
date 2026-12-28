module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRows
public import OAI.NumberTheory.DirichletL.CenteredExceptionalCount
public import OAI.NumberTheory.DirichletL.Detector.HighAbsolute

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open HeckeInverseAmplification CenteredExceptionalCount ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem sixthRow_surjective (H : NonzeroFrequency) :
    ∃p : FreeRow×HeckeInverseAmplification.NonzeroIdeal,rowMap p=H.val := by
  let I : Id := Ideal.span {H.val}
  have hI := Ideal.span_singleton_eq_bot.not.mpr H.property
  let J : Id := sixthQuotient I
  have hJ := sixthQuotient_ne_zero I
  let a := idealGenerator J
  have hspan := span_idealGenerator J
  obtain ⟨u,hu⟩ := show a^6∣H.val by
      apply Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp
      rw [←Ideal.span_singleton_pow,hspan]
      change J^6∣I
      rw [←sixth_normal_form I hI]
      exact dvd_mul_left _ _
  refine ⟨(⟨u,by grind,by
      rw [show Ideal.span {u}=sixthRemainder I by
          apply mul_right_cancel₀ (pow_ne_zero 6 hJ)
          exact (show Ideal.span {u}*J^6=I by
              rw [←hspan,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]
              exact congrArg (fun b : O=>Ideal.span {b}) (by grind)).trans (sixth_normal_form I hI).symm]
      exact sixthRemainder_valuation_lt I⟩,⟨J,hJ⟩),?_⟩
  change u*a^6=H.val
  grind

def sixthFrequencyEquiv : FreeRow×HeckeInverseAmplification.NonzeroIdeal ≃ NonzeroFrequency :=
  Equiv.ofBijective (fun p=>⟨rowMap p,rowMap_ne_zero p⟩) ⟨
    fun p q h=>rowMap_injective (congrArg Subtype.val h),
    fun H=>by obtain ⟨p,hp⟩ := sixthRow_surjective H;grind⟩

lemma sixthFrequencyEquiv_apply (p) :
    (sixthFrequencyEquiv p).val=p.1.val* idealGenerator p.2.val ^6 := rfl
