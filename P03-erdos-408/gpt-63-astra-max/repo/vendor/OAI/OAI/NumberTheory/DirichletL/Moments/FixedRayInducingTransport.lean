module

public import OAI.NumberTheory.DirichletL.Hecke.MaskDescent

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFixedRowMask
open scoped Classical
open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CanonicalRowCompletion
open CanonicalQuadraticSieve ConcretePrimeRowBridge

theorem row_mask_mul (η : Character) (m r A z n : HeckeO)
    (hmLam : goodLambda ∣ m) (hm2 : (2:HeckeO) ∣ m) :
    rowTwist (elementHom η) (m*r) 1 (A*z) n =
      if IsCoprime n r then rowTwist (elementHom η) m 1 (A*z) n else 0 := by
  by_cases hs : Supported ⟮n⟯
  · rw [rowTwist_extract_sixth_mask _ _ _ _ _ hs,
      rowTwist_extract_sixth_mask _ _ _ _ _ hs]
    change elementHom η n * (if IsCoprime (m*r) n then (1:ℂ) else 0) * _ = _
    rw [IsCoprime.mul_left_iff]
    by_cases hm : IsCoprime m n <;> by_cases hr : IsCoprime n r <;>
      simp [coprimalityMask,hm,hr,show IsCoprime r n ↔ IsCoprime n r from isCoprime_comm]
  · rw [rowTwist_zero_of_not_supported _ _ _ _ _
        (hmLam.trans <| dvd_mul_right _ _) (hm2.trans <| dvd_mul_right _ _) hs,
      rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hs]
    split_ifs <;> rfl

theorem fixedInducingRow_mul_mask_iff (η : Character) (Q : HeckeIdeal)
    (m r A z : HeckeO) (hm : m ≠ 0) (hr : r ≠ 0) (hA : A ≠ 0) (hz : z ≠ 0)
    (hmLam : goodLambda ∣ m) (hm2 : (2:HeckeO) ∣ m) :
    FixedInducingRow η Q (m*r) A z ↔ FixedInducingRow η Q m A z := by
  obtain ⟨χ,hχ⟩ := exists_row_character η m 1 (A*z) hm one_ne_zero
    (mul_ne_zero hA hz) hmLam hm2
  obtain ⟨χ',hχ'⟩ := exists_row_character η (m*r) 1 (A*z) (mul_ne_zero hm hr)
    one_ne_zero (mul_ne_zero hA hz) (hmLam.trans <| dvd_mul_right _ _)
      <| hm2.trans <| dvd_mul_right _ _
  have hmask (n : HeckeO) : elementCoeff χ' n =
      if IsCoprime n r then elementCoeff χ n else 0 := by
    rw [hχ' n,hχ n,row_mask_mul η m r A z n hmLam hm2]
  have transport (ρ : Character) (mask : HeckeO)
      (hρ : ∀ n,elementCoeff ρ n=rowTwist (elementHom η) mask 1 (A*z) n) :
      FixedInducingRow η Q mask A z ↔
        ∃ ψ : Character, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
          Q ≤ ψ.modulus ∧ InducedBy ρ ψ := by
    constructor
    · rintro ⟨ρ₀,ψ,hprim,hind,hQ,hρ₀⟩
      exact ⟨ψ,hprim,hQ,CenteredMomentHeckeVolume.inducedBy_of_elementCoeff_eq
        ρ₀ ρ ψ (fun n => hρ n |>.trans (hρ₀ n).symm) hind⟩
    · rintro ⟨ψ,hprim,hQ,hind⟩
      exact ⟨ρ,ψ,hprim,hind,hQ,hρ⟩
  rw [transport χ' (m*r) hχ',transport χ m hχ]
  exact HeckeMaskDescent.fixed_inducing_mask_iff χ χ' r hr hmask Q

end OAI.SevenEighths.CenteredMomentFixedRowMask

namespace OAI.SevenEighths.CenteredMomentFixedRayInducingTransport
open scoped Classical
open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CanonicalRowCompletion
open ConcretePrimeRowBridge CenteredMomentExceptionalPair CenteredMomentFixedRowMask

theorem modulus_generator_ne_zero (ν : Character) :
    idealGenerator ν.modulus ≠ 0 :=
  idealGenerator_ne_zero ν.modulus ν.modulus_ne_bot

theorem modulus_unit_iff (ν : Character) (n : HeckeO) :
    IsUnit (Ideal.Quotient.mk ν.modulus n) ↔
      IsCoprime n (idealGenerator ν.modulus) := by
  rw [IdealCharacter.isUnit_mk_iff_isCoprime]
  conv_lhs => rw [←span_idealGenerator ν.modulus]
  rw [Ideal.isCoprime_span_singleton_iff]

variable (η ν : Character)

theorem elementCoeff_product_inverse_mask (n : HeckeO) :
    elementCoeff (η.product ν |>.product ν.inverse) n =
      if IsCoprime n <| idealGenerator ν.modulus then elementCoeff η n else 0 := by
  rw [elementCoeff_product,elementCoeff_product,elementCoeff_inverse]
  by_cases hn : IsCoprime n (idealGenerator ν.modulus)
  · have hv : elementCoeff ν n ≠ 0 :=
      MulChar.apply_ne_zero_iff.mpr <| modulus_unit_iff ν n |>.mpr hn
    grind
  · have hv : elementCoeff ν n = 0 :=
      MulChar.map_nonunit ν.residue fun hu=>hn <| modulus_unit_iff ν n |>.mp hu
    simp only [hn,ite_false,hv,mul_zero,zero_mul]

theorem rowTwist_product (m f z n : HeckeO) :
    rowTwist (elementHom <| η.product ν) m f z n =
      rowTwist (elementHom η) m f z n * elementCoeff ν n := by
  change elementCoeff (η.product ν) n * idealRowHom (m^6*f^4*z) ⟮n⟯ =
    elementCoeff η n * idealRowHom (m^6*f^4*z) ⟮n⟯ * elementCoeff ν n
  rw [elementCoeff_product]
  ring

theorem rowTwist_product_inverse_mask (m A z n : HeckeO)
    (hmLam : goodLambda ∣ m) (hm2 : (2:HeckeO) ∣ m) :
    rowTwist (elementHom <| η.product ν |>.product ν.inverse) m 1 (A*z) n =
      rowTwist (elementHom η) (m*idealGenerator ν.modulus) 1 (A*z) n := by
  rw [row_mask_mul η m (idealGenerator ν.modulus) A z n hmLam hm2]
  change elementCoeff (η.product ν |>.product ν.inverse) n *
    idealRowHom (m^6*1^4*(A*z)) ⟮n⟯ = _
  rw [elementCoeff_product_inverse_mask]
  split_ifs
  · rfl
  · exact zero_mul _

variable (Q : HeckeIdeal) (m A z : HeckeO) (hν : Q ≤ ν.modulus)
include hν

theorem fixedInducingRow_product_of (h : FixedInducingRow η Q m A z) :
    FixedInducingRow (η.product ν) Q m A z :=
  fixedInducingRow_of_product η (η.product ν) ν Q m A z z hν
    (rowTwist_product η ν m 1 <| A*z) h

variable (hm : m≠0) (hA : A≠0) (hz : z≠0) (hmLam : goodLambda ∣ m) (hm2 : (2:HeckeO) ∣ m)
include hm hA hz hmLam hm2

theorem fixedInducingRow_product_iff :
    FixedInducingRow (η.product ν) Q m A z ↔ FixedInducingRow η Q m A z := by
  constructor
  · intro h
    obtain ⟨χ,ψ,hprim,hind,hQ,hrow⟩ := (fixedInducingRow_product_of (η.product ν) ν.inverse Q m A z hν h)
    apply fixedInducingRow_mul_mask_iff η Q m (idealGenerator ν.modulus) A z
      hm (modulus_generator_ne_zero ν) hA hz hmLam hm2 |>.mp
    exact ⟨χ,ψ,hprim,hind,hQ,fun n=>hrow n |>.trans
      <| rowTwist_product_inverse_mask η ν m A z n hmLam hm2⟩
  · apply fixedInducingRow_product_of <;> assumption

theorem not_fixedInducingRow_product_iff :
    (¬FixedInducingRow (η.product ν) Q m A z) ↔ ¬FixedInducingRow η Q m A z :=
  not_congr <| fixedInducingRow_product_iff η ν Q m A z hν hm hA hz hmLam hm2

end OAI.SevenEighths.CenteredMomentFixedRayInducingTransport
