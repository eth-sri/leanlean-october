module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawInitialGates
public import OAI.NumberTheory.DirichletL.Inversion.InitialProfileBounds

public section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawConjugateGates

open CanonicalRowCompletion HeckeFamily HeckeInverseAmplification InverseInitialConjugateEnergy InverseInitialRayAttachment InverseInitialExcludedPeriod CanonicalCoefficientClass DetectorDictionaryInverseRawInitialGates InverseInitialExcludedPool InverseInitialExcludedOverlap InverseMoment

section
variable (η : Ideal O→*ℂ)

theorem conjugate_element_apply(x:O):
    elementCharacter (conjugateIdealCharacter η) x=star (elementCharacter η x):=rfl

theorem conjugate_element_factors(Q:Ideal O)
    (h:FactorsModulo Q (elementCharacter η)):
    FactorsModulo Q (elementCharacter (conjugateIdealCharacter η)):=by
  intro x y hxy
  exact congrArg star (h x y hxy)

theorem conjugate_element_norm(x:O):
    ‖elementCharacter (conjugateIdealCharacter η) x‖=‖elementCharacter η x‖:=by
  rw [conjugate_element_apply,norm_star]

end

section
variable (data : RowData)

theorem raw_conjugate_base_gates:
    deletedPeriod (basePeriod data)≠0 ∧
    reflectionExcludedPrimes (deletedPeriod (basePeriod data))=excluded data ∧
    (∀x,‖elementCharacter (conjugateIdealCharacter
      (idealCoeff (deletedBase data)).toMonoidHom) x‖≤1) ∧
    FactorsModulo (fixedBaseConductor (deletedPeriod (basePeriod data)))
      (elementCharacter (conjugateIdealCharacter (idealCoeff (deletedBase data)).toMonoidHom)):=by
  obtain ⟨hq,he,hn,hp⟩:=show deletedPeriod (basePeriod data)≠0 ∧ reflectionExcludedPrimes (deletedPeriod (basePeriod data))=excluded data ∧ (∀x,‖elementCharacter (idealCoeff (deletedBase data)).toMonoidHom x‖≤1) ∧ FactorsModulo (fixedBaseConductor (deletedPeriod (basePeriod data))) (elementCharacter (idealCoeff (deletedBase data)).toMonoidHom) from deleted_physical_base_gates (OAI.SevenEighths.InverseInitialDetectorSource.baseCharacter data) (basePeriod data)
      (Nat.ne_of_gt (Character.period_pos _)) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Character.period_mem _)))
  grind [conjugate_element_factors, conjugate_element_norm]

theorem raw_conjugate_zero_outside(I:Ideal O)
    (hI:¬outside (excluded data) I):
    conjugateIdealCharacter (idealCoeff (deletedBase data)).toMonoidHom I=0:=by
  change star (idealCoeff (deletedBase data) I)=0
  rw [show idealCoeff (deletedBase data) I=0 from
    deleted_zero_outside (InverseInitialDetectorSource.baseCharacter data)
      (excluded data) (reflectionExcludedPrimes_prime (basePeriod data)) I hI,star_zero]

end

theorem childLogTest_conjugate (W)(θ):
    (fun x=>star (childLogTest W θ x))=childLogTest (fun x=>star (W x)) (-θ) :=by
  funext x
  simp only [childLogTest,star_mul,SecondPassIntegration.logPhase_conjugate]
  ring
