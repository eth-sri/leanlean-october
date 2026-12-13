module

public import ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic

@[expose] public section

noncomputable section

namespace HilbertRamification.Dedekind

open Algebra NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

theorem ringOfIntegers_under_ne_bot
    {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
    [Algebra E F] (P : Ideal (𝓞 F)) [P.IsMaximal] :
    P.under (𝓞 E) ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField (M := P.under (𝓞 E)) inferInstance
    (RingOfIntegers.not_isField E)

abbrev basePrime (P : Ideal (𝓞 L)) : Ideal (𝓞 K) := P.under (𝓞 K)

instance basePrime_isPrime (P : Ideal (𝓞 L)) [P.IsPrime] : (basePrime (K := K) P).IsPrime :=
  inferInstance

end HilbertRamification.Dedekind

end
