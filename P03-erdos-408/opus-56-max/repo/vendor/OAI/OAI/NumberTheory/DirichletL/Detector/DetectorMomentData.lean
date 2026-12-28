module

public import OAI.NumberTheory.DirichletL.PrimeRows.Moments
public import OAI.NumberTheory.DirichletL.PrimeRows.CanonicalRayCube

@[expose] public noncomputable section

namespace OAI

open scoped ComplexConjugate

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

theorem momentData_product_raw (χ) (u) (I) :
    idealCoeff ((momentData χ).character (momentElement u)) I=
      idealCoeff (χ.product (rawRow u)) I := by
  have he : idealCoeff ((momentData χ).character (momentElement u))=
      idealCoeff (χ.product (rawRow u)) := by
    apply hom_eq_of_primes
    intro P
    rw [momentData_coeff,idealCoeff_product,rawRow_coeff,fixedSourcePrincipal_prime]
    simp
  grind

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

def sourceMomentData (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P) (η : Character) :
    Sum Bool (RayQuotient.Characters M H)→RowData :=
  Sum.elim (fun b=>if b then momentData (fixedSourcePrincipal S hS)
    else momentData (η.inverse.excludePrimes S hS))
    (fun θ=>momentData (HeckeRayQuotient.character M H hH θ).inverse)

def sourceMomentReverse : Sum Bool (RayQuotient.Characters M H)→Bool :=
  Sum.elim (fun b=>!b) (fun _=>true)

theorem source_family_moment_coeff (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (η)
    (u) (j : Sum Bool (RayQuotient.Characters M H)) (I) :
    idealCoeff (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j) I=
      if sourceMomentReverse M H j then
        conj (idealCoeff ((sourceMomentData M H hH S hS η j).character (momentElement u)) I)
      else idealCoeff ((sourceMomentData M H hH S hS η j).character (momentElement u)) I := by
  rcases j with b|θ
  · cases b
    · simpa [sourceMomentReverse,sourceMomentData] using by
        have he : idealCoeff ((targetRow η u).excludePrimes S hS)=
            idealCoeff (((momentData (η.inverse.excludePrimes S hS)).character
              (momentElement u)).inverse) := by
          apply hom_eq_of_primes
          intro P
          rw [idealCoeff_inverse_conj]
          change idealCoeff ((η.product (rawRow u).inverse).excludePrimes S hS) P.val=_
          rw [target_inverseRow_coeff S hS hbad]
          by_cases hP : P.val∈S
          · rw [ite_eq_left hP,momentData_coeff,excludedTarget_prime,ite_eq_left hP,zero_mul,map_zero]
          · rw [ite_eq_right hP,momentData_prime_outside S hS hbad _ u P hP,
              excludedTarget_prime,ite_eq_right hP,idealCoeff_inverse_conj,map_mul]
            simp
        simpa only [idealCoeff_inverse_conj] using congrArg (fun F : Ideal O→*₀ℂ => F I) he
    · simpa [sourceMomentReverse,sourceMomentData] using by
        have he : idealCoeff (rowCharacter S hS u)=
            idealCoeff ((momentData (fixedSourcePrincipal S hS)).character (momentElement u)) := by
          apply hom_eq_of_primes
          intro P
          change idealCoeff ((rawRow u).excludePrimes S hS) P.val=_
          rw [excludedTarget_prime]
          by_cases hP : P.val∈S
          · rw [ite_eq_left hP,momentData_coeff,fixedSourcePrincipal_prime,ite_eq_left hP,zero_mul]
          · rw [ite_eq_right hP,rawRow_prime_outside S hS hbad u P hP,
              momentData_prime_outside S hS hbad _ u P hP,
              fixedSourcePrincipal_prime,ite_eq_right hP,one_mul]
        grind
  · exact show idealCoeff ((rawRow u).inverse.product (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ)) I= conj (idealCoeff ((momentData (OAI.SevenEighths.HeckeRayQuotient.character M H hH θ).inverse).character (momentElement u)) I) by
      rw [momentData_product_raw,idealCoeff_product,idealCoeff_product,
        idealCoeff_inverse_conj,idealCoeff_inverse_conj,map_mul]
      simp only [starRingEnd_self_apply]
      ring
