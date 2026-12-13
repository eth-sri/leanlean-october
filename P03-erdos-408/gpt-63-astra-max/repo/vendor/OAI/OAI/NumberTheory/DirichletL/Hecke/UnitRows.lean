module

public import OAI.NumberTheory.DirichletL.Hecke.FiniteDeletion

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeUnitRows
open scoped Classical
open HeckeFamily CanonicalUnitEuler CanonicalRowCompletion CanonicalQuadraticSieve
local notation "ω" => HeckeFamily.omega

theorem supported_unit_thirty_six (n : HeckeO) (hn : Supported ⟮n⟯) :
    IsUnit <| Ideal.Quotient.mk ⟮(36 : HeckeO)⟯ n := by
  have hs := supported_span_iff n |>.mp hn
  have hneg2 := negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
    <| by simpa only [neg_dvd] using hs.2
  have h9 := ShortDraftCRT.nine_coprime_of_not_lambda_dvd n hs.1 |>.symm
  rw [IdealCharacter.isUnit_mk_iff_isCoprime, Ideal.isCoprime_span_singleton_iff]
  convert (hneg2.of_isCoprime_of_dvd_left ⟨-1, by ring⟩ |>.symm.pow_right : IsCoprime n ((2 : HeckeO)^2)).mul_right h9 using 1 ; norm_num

theorem unitSupplement_unit (u v : HeckeOˣ) : unitSupplement u (v : HeckeO) = 1 := by
  have hspan : (⟮(v : HeckeO)⟯ : HeckeIdeal) = 1 := by
    simpa only [Ideal.one_eq_top] using Ideal.span_singleton_eq_top.mpr v.isUnit
  have hs : Supported (1 : HeckeIdeal) := ⟨one_ne_zero, by
    intro P hP
    rw [UniqueFactorizationMonoid.normalizedFactors_one] at hP
    exact False.elim <| Multiset.notMem_zero P hP⟩
  change (if Supported ⟮(v : HeckeO)⟯ then idealRowHom (u : HeckeO) ⟮(v : HeckeO)⟯ else 0) = 1
  rw [hspan, ite_eq_left hs, map_one]

variable (u : HeckeOˣ)

theorem unitSupplement_factorsModulo :
    CanonicalCoefficientClass.FactorsModulo ⟮(36 : HeckeO)⟯ <| unitSupplement u :=
  unitSupplement_periodic u

def character : Character :=
  HeckeRowClosure.rowCharacter ⟮(36 : HeckeO)⟯
    (Ideal.span_singleton_eq_bot.not.mpr <| by norm_num) (unitSupplement u)
    (unitSupplement_factorsModulo u) <| unitSupplement_unit u

theorem elementCoeff_character (n : HeckeO) :
    elementCoeff (character u) n = unitSupplement u n := by
  rw [character, HeckeRowClosure.elementCoeff_rowCharacter]
  split_ifs with hn
  · rfl
  · change 0 = if Supported ⟮n⟯ then _ else 0
    rw [ite_eq_right fun hs => hn <| supported_unit_thirty_six n hs]

end OAI.SevenEighths.HeckeUnitRows
