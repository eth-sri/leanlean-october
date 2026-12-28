module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedFourCoefficients
public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularMajorant

public section

namespace OAI.SevenEighths.CenteredMomentEnergyCanonicalAmplifiedColumn

open HeckeFamily ConcretePrimeRowBridge CenteredMomentFirstAmplifiedFourCoefficients

local notation "O"=>HeckeFamily.O

lemma main_coefficients_nonneg (q Z K ell deficit paid saving r)
    (hq:0≤q)(hZ:0≤Z)(hK:0≤K):∀j,0≤mainPowers q Z K ell deficit paid saving r j :=by
  intro j
  fin_cases j <;> simp only [mainPowers,Matrix.cons_val,Fin.reduceFinMk] <;> positivity

lemma error_coefficients_nonneg (p)(k)(q Z K deficit paid saving r)
    (hq:0≤q)(hZ:0≤Z)(hK:0≤K):∀j,0≤errorPowers p k q Z K deficit paid saving r j :=by
  intro j
  fin_cases j <;> simp only [errorPowers,Matrix.cons_val,Fin.reduceFinMk] <;> positivity
