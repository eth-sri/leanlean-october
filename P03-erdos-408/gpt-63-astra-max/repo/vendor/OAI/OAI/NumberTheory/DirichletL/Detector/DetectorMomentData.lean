module

public import OAI.NumberTheory.DirichletL.PrimeRows.Moments
public import OAI.NumberTheory.DirichletL.PrimeRows.CubeCommonProfile

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification ProbePhysical

section
variable (χ : Character) (u : FreeRow) (I : HeckeIdeal)

theorem momentData_product_raw :
    idealCoeff (momentData χ |>.character <| momentElement u) I=
      idealCoeff (χ.product <| rawRow u) I := by
  have he : idealCoeff (momentData χ |>.character <| momentElement u)=
      idealCoeff (χ.product <| rawRow u) := by
    apply hom_eq_of_primes
    intro P
    rw [momentData_coeff,idealCoeff_product,rawRow_coeff,fixedSourcePrincipal_prime]
    simp
  grind

theorem inverse_row_twist_moment_coeff :
    idealCoeff (rawRow u |>.inverse.product χ) I=
      conj (idealCoeff (momentData χ.inverse |>.character <| momentElement u) I) := by
  rw [momentData_product_raw,idealCoeff_product,idealCoeff_product,
    idealCoeff_inverse_conj,idealCoeff_inverse_conj,map_mul]
  simp only [starRingEnd_self_apply]
  ring

end
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

def sourceMomentData (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (η : Character) :
    Sum Bool (RayQuotient.Characters M H)→RowData :=
  Sum.elim (fun b=>if b then momentData <| fixedSourcePrincipal S hS
    else momentData <| η.inverse.excludePrimes S hS)
    fun θ=>momentData (HeckeRayQuotient.character M H hH θ).inverse

def sourceMomentReverse : Sum Bool (RayQuotient.Characters M H)→Bool :=
  Sum.elim (fun b=>!b) fun _=>true

theorem source_family_moment_coeff (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (η : Character)
    (u : FreeRow) (j : Sum Bool <| RayQuotient.Characters M H) (I : HeckeIdeal) :
    idealCoeff (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j) I=
      if sourceMomentReverse M H j then
        conj <| idealCoeff (sourceMomentData M H hH S hS η j |>.character <| momentElement u) I
      else idealCoeff (sourceMomentData M H hH S hS η j |>.character <| momentElement u) I := by
  rcases j with b|θ
  · cases b
    · exact denominator_moment_coeff S hS hbad η u I
    · exact numerator_moment_coeff S hS hbad u I
  · apply inverse_row_twist_moment_coeff

end OAI.SevenEighths.ProbeHighRowFamily
