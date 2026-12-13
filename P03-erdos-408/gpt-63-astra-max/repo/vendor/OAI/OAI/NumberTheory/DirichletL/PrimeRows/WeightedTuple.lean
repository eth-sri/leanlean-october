module

public import OAI.NumberTheory.DirichletL.PrimeRows.TupleFactor

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical

variable {K : ℕ} (S : HeckeIdeals)

theorem tupleOutside (P : Fin K→PrimeIdeal)
    (hPS : ∀i,(P i).val∉S) : ∀Q∈Finset.univ.image P,Q.val∉S := by
  grind

variable (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal) (η : Character) (u : FreeRow)
  (P : Fin K→PrimeIdeal) (hP : Function.Injective P) (hPS : ∀i,(P i).val∉S) (W : Fin K→ℝ→ℂ)
  (Y : Fin K→ℝ) (x w z : ℂ)

def calibratedTupleValue : ℂ :=
  star (calibrationForSet S hmax |>.residueMonoid u.val)*
  (∏i,W i ((P i |>.val.absNorm:ℝ)/Y i)*(P i |>.val.absNorm:ℂ)^(z-1))*
  physicalCompensatedRow S hS (Finset.univ.image P) (tupleOutside S P hPS) η u x w z

include hP in
theorem calibratedTupleValue_factor :
    calibratedTupleValue S hS hmax η u P hPS W Y x w z=
      star (calibrationForSet S hmax |>.residueMonoid u.val)*
        (LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
          HeckeOrigin.continued (rowCharacter S hS.prime u) w*
          HeckeReciprocal.reciprocal (targetRow η u |>.excludePrimes S hS.prime) x)*
      (continuedCorrection (markExclusions S <| Finset.univ.image P)
        (markedSourceExclusions S hS <| Finset.univ.image P) η u x w z*
        ∏i,W i ((P i |>.val.absNorm:ℝ)/Y i)*(P i |>.val.absNorm:ℂ)^(z-1)*
          continuedCompensatedLocal η u (P i) (outside_prime_supported S hS.bad (P i) <| hPS i) x w z
            (star (idealCoeff η (P i).val)*(P i |>.val.absNorm:ℂ)^x)
            ((P i |>.val.absNorm:ℂ)^(-w))) := by
  unfold calibratedTupleValue
  rw [physicalCompensatedRow_indexed S hS P hP hPS]
  simp only [Finset.prod_mul_distrib]
  ring

end OAI.SevenEighths.ProbeHighRowFamily
