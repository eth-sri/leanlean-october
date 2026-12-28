module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalDictionary

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss CanonicalRowCompletion

noncomputable section

section
variable (R Q Q₀ : Ideal Eis)

lemma poolPrimeFamily_pairwise :
    Pairwise (Function.onFun IsCoprime (poolPrimeFamily R Q Q₀).ideal) := by
  intro P T hPT
  exact Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne hPT)

section
variable (P : FreeReflection.pool R Q Q₀)

lemma poolPrimeFamily_period :
    IsCoprime Q₀ ((poolPrimeFamily R Q Q₀).ideal P) := by
  apply (maximal_coprime_of_not_dvd _ _ ?_).symm
  intro h
  exact FreeReflection.pool_free R Q Q₀ P (Ideal.dvd_iff_le.mp h)

lemma poolPrimeFamily_odd :
    ringChar (Eis⧸(poolPrimeFamily R Q Q₀).ideal P)≠2 := FreeReflection.pool_odd R Q Q₀ P

end

end

variable (R I Q Q₀ : Ideal Eis) (hR : R≠0) (hI : I≠0) (hQ : Q≠0) (hpow : rowPowerfulPart R=rowPowerfulPart I) (hmask : rowMaskPart R Q=rowMaskPart I Q) (P : FreeReflection.pool R Q Q₀)
include hR hI hQ hpow hmask

lemma poolPrimeFamily_fiber_row_coprime :
    IsCoprime ((poolPrimeFamily R Q Q₀).ideal P) (rowResidualPart I Q) := by
  apply maximal_coprime_of_not_dvd
  exact FreeReflection.pool_nonresidual I Q Q₀
    (nonresidualPoolEquiv R I Q Q₀ hR hI hQ hpow hmask P)

lemma poolPrimeFamily_fiber_divides :
    (poolPrimeFamily R Q Q₀).ideal P∣I*Q :=
  FreeReflection.pool_divides I Q Q₀ hI hQ (nonresidualPoolEquiv R I Q Q₀ hR hI hQ hpow hmask P)
