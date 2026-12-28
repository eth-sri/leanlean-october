module

public import OAI.NumberTheory.DirichletL.Moments.SecondChildProfile

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondHeightFamily

open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentSourceRow CenteredMomentHeckeColumnWindow CenteredMomentHeckeExpansion ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

def fixedBadMask : O := goodLambda*2

theorem fixedBadMask_ne_zero : fixedBadMask≠0 :=
  mul_ne_zero PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero (by norm_num)

theorem fixedBadMask_coprime (n : O) (hn : Supported (Ideal.span {n})) :
    IsCoprime fixedBadMask n := (PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mpr
        ((supported_span_iff n).mp hn).1).mul_left ((negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
              (by simpa  using ((supported_span_iff n).mp hn).2)).of_isCoprime_of_dvd_left ⟨-1,by ring⟩)

theorem heightCoeff_eq_fixed_rowWeight (τ) (t)
    (I : Ideal O) (hI : Supported I) :
    heightCoeff τ t I=rowWeight τ fixedBadMask 1 1 t I := by
  have hs := idealRowHom_sixth_mask fixedBadMask I hI
  rw [ite_eq_left (show IsCoprime (Ideal.span {fixedBadMask}) I by
      rw [←primary_span_supported I hI,Ideal.isCoprime_span_singleton_iff]
      exact fixedBadMask_coprime _ ((supported_span_primaryGenerator_iff I).mpr hI)).symm] at hs
  change idealCoeff τ I* Ideal.absNorm I ^(Complex.I*t)=
    idealCoeff τ I*idealRowHom (fixedBadMask^6*(1*1)) I * Ideal.absNorm I ^(Complex.I*t)
  grind
