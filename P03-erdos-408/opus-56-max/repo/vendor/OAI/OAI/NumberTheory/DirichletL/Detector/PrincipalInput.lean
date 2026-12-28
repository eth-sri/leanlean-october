module

public import OAI.NumberTheory.DirichletL.Detector.PrincipalSplit
public import OAI.NumberTheory.DirichletL.Detector.FiniteProductBounds

public section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss PrincipalMellinResidues ProbeFiniteProductBounds

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma principalTuple_source_integrand {K : ℕ} (η : HeckeFamily.Character)
    (S : Finset Id) (hS : SourceExclusions S) (P : Fin K→PrimeIdeal)
    (hP : Function.Injective P) (hPS : ∀i,(P i).val∉S)
    (W0 W1) (X Y Z) (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    sourceMellinWeight W0 W1 X Y Z x w z*
      (∏i,(elementNorm (primaryGenerator (P i).val):ℂ)^(z-1))*
      indexedCompensatedHigh η S (fun i=>primaryGenerator (P i).val) 1 x w z=
    sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) x
      (globalClosedCorrection η S x) (slotMultiplier η Finset.univ (fun i=>{P i}) (fun _ _=>1) x) w z*
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
      HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) w := by
  have hnorm (i : Fin K) : elementNorm (primaryGenerator (P i).val) =(Ideal.absNorm (P i).val:ℂ) := by
    rw [primaryTuple_norm (P i) (outside_prime_supported S hS.bad (P i) (hPS i))]
    norm_cast
  rw [show indexedCompensatedHigh η S (fun i=>primaryGenerator (P i).val) 1 x w z= HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) (6*z)* HeckeFamily.LFunction (fixedSourcePrincipal S hS.prime) w / HeckeFamily.LFunction (η.excludePrimes S hS.prime) x*globalClosedCorrection η S x w z * ∏i,OAI.SevenEighths.ProbeLocal.compensatedReplacement (OAI.SevenEighths.ProbeEuler.coordV (Ideal.absNorm (P i).val) z) (OAI.SevenEighths.ProbeEuler.coordW (Ideal.absNorm (P i).val) 1 w) (OAI.SevenEighths.ProbeEuler.coordD (Ideal.absNorm (P i).val) (HeckeFamily.idealCoeff η (P i).val) 1 x) (idealMarkedClosed η (P i) x w z) (star (HeckeFamily.idealCoeff η (P i).val)*(Ideal.absNorm (P i).val:ℂ)^x) ((Ideal.absNorm (P i).val:ℂ)^(-w))/idealClosedCorrection η (P i) x w z by
      have hs (i : Fin K) : OAI.CanonicalQuadraticSieve.Supported (P i).val := outside_prime_supported S hS.bad (P i) (hPS i)
      rw [indexedCompensatedHigh_principal η S P hP hs, spectralCompensatedHigh_continued S hS (Finset.univ.image P) (by grind) η x w z _ _ hx hw hz,
        Finset.prod_image hP.injOn]]
  unfold sourceMultiplier sourceMellinWeight
  simp only [hnorm,slotMultiplier,Finset.sum_singleton,one_mul,localMultiplier,
    Complex.ofReal_natCast,Finset.prod_mul_distrib]
  ring
