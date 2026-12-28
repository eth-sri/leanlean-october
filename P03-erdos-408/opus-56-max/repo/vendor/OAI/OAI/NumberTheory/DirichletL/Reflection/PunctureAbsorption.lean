module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedTuples

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CanonicalQuadraticSieve CanonicalRowCompletion

open scoped Classical

noncomputable section

theorem rowTwist_absorb_puncture (Ψ) (m B f z : Eis)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (hΨzero : ∀ n,¬IsCoprime B n → Ψ n=0) :
    rowTwist Ψ (m*B) f z=rowTwist Ψ m f z := by
  ext n
  by_cases hn : Supported (Ideal.span {n})
  · rw [rowTwist_extract_sixth_mask Ψ (m*B) f z n hn,rowTwist_extract_sixth_mask Ψ m f z n hn]
    by_cases hb : IsCoprime B n
    · change Ψ n*(if IsCoprime (m*B) n then 1 else 0)*_=
        Ψ n*(if IsCoprime m n then 1 else 0)*_
      simp only [IsCoprime.mul_left_iff,hb,and_true]
    grind
  · rw [rowTwist_zero_of_not_supported Ψ (m*B) f z n
        (dvd_mul_of_dvd_left hmLam B) (dvd_mul_of_dvd_left hm2 B) hn,
      rowTwist_zero_of_not_supported Ψ m f z n hmLam hm2 hn]
