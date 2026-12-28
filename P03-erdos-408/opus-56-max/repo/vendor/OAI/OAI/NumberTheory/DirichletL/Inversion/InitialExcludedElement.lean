module

public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedPeriod
public import OAI.NumberTheory.DirichletL.Inversion.InitialRayAttachment

public section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialExcludedPeriod

open CanonicalRowCompletion CanonicalQuadraticSieve CanonicalCoefficientClass HeckeFamily InverseInitialRayAttachment

local notation "O"=>ActualEisensteinCubic.O

variable (χ : Character)

theorem elementCharacter_eq_elementHom(hproper:χ.modulus≠⊤):
    elementCharacter (idealCoeff χ).toMonoidHom=HeckeRowClosure.elementHom χ := by
  let:Nontrivial (O⧸χ.modulus):=Ideal.Quotient.nontrivial_iff.mpr hproper
  ext z
  change idealCoeff χ (Ideal.span {z})=elementCoeff χ z
  by_cases hz:z=0
  · subst z
    simp only [Ideal.span_singleton_zero,←Ideal.zero_eq_bot,
      elementCoeff,map_zero,MulChar.map_zero]
  · exact idealCoeff_span χ hz

variable (q : ℕ)

theorem deleted_physical_element_eq:
    elementCharacter (idealCoeff
      (χ.excludePrimes (reflectionExcludedPrimes q) (reflectionExcludedPrimes_prime q))).toMonoidHom=
      HeckeRowClosure.elementHom
        (χ.excludePrimes (reflectionExcludedPrimes q) (reflectionExcludedPrimes_prime q)) :=
  elementCharacter_eq_elementHom _ (by
      intro he
      exact twoIdeal_maximal.ne_top (top_le_iff.mp (he ▸ by
          exact Ideal.mul_le_right.trans (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun P=>P) (reflectionExcludedPrimes_bad q (by simp [fixedBadPrimes])))))))

theorem deleted_physical_base_gates(hq:q≠0)
    (hperiod:Ideal.span {(q:O)}≤χ.modulus):
    deletedPeriod q≠0 ∧ reflectionExcludedPrimes (deletedPeriod q)=reflectionExcludedPrimes q ∧
    (∀x,‖elementCharacter (idealCoeff
      (χ.excludePrimes (reflectionExcludedPrimes q) (reflectionExcludedPrimes_prime q))).toMonoidHom x‖≤1) ∧
    FactorsModulo (fixedBaseConductor (deletedPeriod q))
      (elementCharacter (idealCoeff
        (χ.excludePrimes (reflectionExcludedPrimes q) (reflectionExcludedPrimes_prime q))).toMonoidHom) := by
  rw [deleted_physical_element_eq]
  exact ⟨deletedPeriod_ne_zero q hq,by
              ext P
              rw [excluded_mem_iff _ (deletedPeriod_ne_zero q hq),excluded_mem_iff q hq,
                deleted_reflection_ideal]
              constructor
              · rintro ⟨hp,hd⟩
                exact ⟨hp,hp.dvd_of_dvd_pow hd⟩
              · rintro ⟨hp,hd⟩
                exact ⟨hp,hd.trans (dvd_pow_self _ (by decide))⟩,
      HeckeRowClosure.elementHom_norm _,by
          intro x y hxy
          apply HeckeRowClosure.elementHom_periodic
          exact deleted_period_le_modulus χ q hq hperiod (Ideal.mul_le_left hxy)⟩
