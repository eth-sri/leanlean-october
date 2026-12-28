module

public import OAI.NumberTheory.DirichletL.Hecke.RowClosure
public import OAI.NumberTheory.DirichletL.Hecke.FiniteDeletion

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeUnitRows

open HeckeFamily CanonicalUnitEuler CanonicalRowCompletion CanonicalQuadraticSieve

local notation "O" => HeckeFamily.O

theorem supported_unit_thirty_six (n : O) (hn : Supported (Ideal.span {n})) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(36 : O)}) n) := by
  have hs := (supported_span_iff n).mp hn
  have hneg2 : IsCoprime (-2) n := negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
    (by simpa  using hs.2)
  have h9 := (ShortDraftCRT.nine_coprime_of_not_lambda_dvd n hs.1).symm
  rw [IdealCharacter.isUnit_mk_iff_isCoprime, Ideal.isCoprime_span_singleton_iff]
  convert (((hneg2.of_isCoprime_of_dvd_left ⟨-1, by ring⟩).symm).pow_right : IsCoprime n ((2 : O)^2)).mul_right h9 using 1 ; norm_num

variable (u : Oˣ)

theorem unitSupplement_unit (v : Oˣ) : unitSupplement u (v : O) = 1 := by
  have hspan : Ideal.span {(v : O)} = 1 := by
    simp
  have hs : Supported 1 := ⟨one_ne_zero, by
    intro P hP
    rw [UniqueFactorizationMonoid.normalizedFactors_one] at hP
    grind⟩
  change (if Supported (Ideal.span {(v : O)}) then idealRowHom u (Ideal.span {(v : O)}) else 0) = 1
  grind

theorem unitSupplement_factorsModulo :
    CanonicalCoefficientClass.FactorsModulo (Ideal.span {(36 : O)}) (unitSupplement u) :=
  unitSupplement_periodic u

def character : Character :=
  HeckeRowClosure.rowCharacter (Ideal.span {(36 : O)})
    (Ideal.span_singleton_eq_bot.not.mpr (by norm_num)) (unitSupplement u)
    (unitSupplement_factorsModulo u) (unitSupplement_unit u)

theorem elementCoeff_character (n) :
    elementCoeff (character u) n = unitSupplement u n := by
  rw [character, HeckeRowClosure.elementCoeff_rowCharacter]
  split_ifs with hn
  · rfl
  · change 0 = if Supported (Ideal.span {n}) then _ else 0
    grind [supported_unit_thirty_six]
