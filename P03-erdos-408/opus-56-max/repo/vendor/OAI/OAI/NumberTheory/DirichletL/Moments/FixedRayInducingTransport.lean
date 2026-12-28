module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalPair
public import OAI.NumberTheory.DirichletL.Moments.FixedRowMask

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentFixedRayInducingTransport

open HeckeFamily CenteredExceptionalProfile CanonicalRowCompletion ConcretePrimeRowBridge CenteredMomentExceptionalPair CenteredMomentFixedRowMask

local notation "O" => HeckeFamily.O

theorem modulus_unit_iff (ν : Character) (n) :
    IsUnit (Ideal.Quotient.mk ν.modulus n) ↔
      IsCoprime n (idealGenerator ν.modulus) := by
  rw [IdealCharacter.isUnit_mk_iff_isCoprime]
  conv_lhs => rw [←span_idealGenerator ν.modulus]
  rw [Ideal.isCoprime_span_singleton_iff]

variable (η ν : Character)

theorem elementCoeff_product_inverse_mask (n) :
    elementCoeff ((η.product ν).product ν.inverse) n =
      if IsCoprime n (idealGenerator ν.modulus) then elementCoeff η n else 0 := by
  rw [elementCoeff_product,elementCoeff_product,elementCoeff_inverse]
  by_cases hn : IsCoprime n (idealGenerator ν.modulus)
  · have hv : elementCoeff ν n ≠ 0 :=
      MulChar.apply_ne_zero_iff.mpr ((modulus_unit_iff ν n).mpr hn)
    grind
  · have hv : elementCoeff ν n = 0 :=
      MulChar.map_nonunit ν.residue (fun hu=>hn ((modulus_unit_iff ν n).mp hu))
    grind

variable (Q : Ideal O) (m A z : O) (hν : Q ≤ ν.modulus)
include hν

theorem fixedInducingRow_product_of
    (h : FixedInducingRow η Q m A z) :
    FixedInducingRow (η.product ν) Q m A z :=
  fixedInducingRow_of_product η (η.product ν) ν Q m A z z hν
    (by
        intro n
        change elementCoeff (η.product ν) n * idealRowHom (m^6*1^4*(A * z)) (Ideal.span {n}) =
          elementCoeff η n * idealRowHom (m^6*1^4*(A * z)) (Ideal.span {n}) * elementCoeff ν n
        rw [elementCoeff_product]
        ring) h

variable (hm : m≠0) (hA : A≠0) (hz : z≠0) (hmLam : goodLambda ∣ m) (hm2 : (2:O) ∣ m)
include hm hA hz hmLam hm2

theorem fixedInducingRow_product_iff :
    FixedInducingRow (η.product ν) Q m A z ↔ FixedInducingRow η Q m A z := by
  constructor
  · intro h
    obtain ⟨χ,ψ,hprim,hind,hQ,hrow⟩ := fixedInducingRow_product_of _ ν.inverse Q m A z hν h
    apply (fixedInducingRow_mul_mask_iff η Q m (idealGenerator ν.modulus) A z
      hm (idealGenerator_ne_zero ν.modulus ν.modulus_ne_bot) hA hz hmLam hm2).mp
    exact ⟨χ,ψ,hprim,hind,hQ,fun n=>(hrow n).trans
      (by
          rw [row_mask_mul η m (idealGenerator ν.modulus) A z n hmLam hm2]
          change elementCoeff ((η.product ν).product ν.inverse) n *
            idealRowHom (m^6*1^4*(A*z)) (Ideal.span {n}) = _
          rw [elementCoeff_product_inverse_mask]
          split_ifs
          · rfl
          simp)⟩
  · exact fixedInducingRow_product_of η ν Q m A z hν

theorem not_fixedInducingRow_product_iff :
    ¬FixedInducingRow (η.product ν) Q m A z ↔ ¬FixedInducingRow η Q m A z :=
  by grind [fixedInducingRow_product_iff]
