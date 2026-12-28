module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRelativePrime

@[expose] public noncomputable section

namespace OAI

open scoped Classical ComplexConjugate

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeFamily CanonicalRowCompletion CenteredMomentHeckeSlots CenteredMomentWholeSlotDeletion CenteredMomentPrimeSlot HeckeDetectorRelativePrime

def physicalSlotCoefficient (η : Character) (W : ℝ→ℂ) (D) (z : ℂ) (P)  :=
  idealCoeff η.inverse P*conj (W (P.absNorm /D)* (P.absNorm /D:ℝ) ^(z-1))

theorem physical_slot_conj (M : Ideal O) (H)
    (η) (m u : O) (hmLam : ConcretePrimeRowBridge.goodLambda∣m)
    (hMm : M≤Ideal.span {m}) (W) (b D) (z) (hD : 0<D)
    (hη : ∀P∈primePool M H b D,W (P.absNorm /D)≠0→IsCoprime P η.modulus) :
    normalizedSlot η m 1 u (primePool M H b D) (physicalSlotCoefficient η W D z) 0 D=
      conj (HeckePrimeRow.canonicalPrimeAmplitude M H u W b D z) := by
  unfold normalizedSlot rowSlot HeckePrimeRow.canonicalPrimeAmplitude
  rw [←sqrt_inverse_cpow D hD,map_mul]
  simp only [map_inv₀,Complex.conj_ofReal,Complex.ofReal_zero,one_mul,mul_zero,Complex.cpow_zero,mul_one,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro P hP
  obtain ⟨_,hp,hclass⟩ := Finset.mem_filter.mp hP
  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  rw [idealRowHom_argument_mul,idealRowHom_prime_sixth_mask m P (HeckePrimeRow.identityClass_prime_good M H m hmLam hMm P hclass),ite_eq_left (HeckePrimeRow.identityClass_coprime_larger M H hclass hMm),one_mul]
  by_cases hw : W (P.absNorm/D)=0
  · simp only [physicalSlotCoefficient,hw,zero_mul,map_zero,mul_zero,zero_mul]
  · have hn := idealCoeff_ne_zero_of_coprime η P hp.ne_zero (hη P hP hw)
    simp only [physicalSlotCoefficient,HeckeDetectorRelativePrime.idealCoeff_inverse,map_mul,starRingEnd_self_apply]
    field_simp
