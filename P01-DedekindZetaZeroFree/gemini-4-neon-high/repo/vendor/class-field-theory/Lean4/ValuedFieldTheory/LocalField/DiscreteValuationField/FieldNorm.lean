module

public import Mathlib.SetTheory.Cardinal.Finite
public import ValuedFieldTheory.LocalField.NormUnits
public import ValuedFieldTheory.LocalField.DiscreteValuationField.Norm.Quotients
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace LocalFieldTheory.DiscreteValuationField

noncomputable section

universe u v

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

def fieldNormSubgroup : Subgroup Kˣ := (normUnits K L).range

@[reducible] def valuedFieldNorm
    (vK : MultiplicativeIntegerValuation Kˣ) (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula : ∀ x : Lˣ, vK.val (normUnits K L x) = (residueDegree : ℤ) * vL.val x) :
    ValuedNorm vK vL where
  toHom := normUnits K L
  residueDegree := residueDegree
  valuation_formula := hformula

theorem valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
    (vK : MultiplicativeIntegerValuation Kˣ) (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula : ∀ x : Lˣ, vK.val (normUnits K L x) = (residueDegree : ℤ) * vL.val x) :
    (valuedFieldNorm K L vK vL residueDegree hformula).normSubgroup =
      fieldNormSubgroup K L := rfl

def fieldNormQuotientEquivZMod
    (vK : MultiplicativeIntegerValuation Kˣ) (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula : ∀ x : Lˣ, vK.val (normUnits K L x) = (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    Kˣ ⧸ fieldNormSubgroup K L ≃* Multiplicative (ZMod residueDegree) :=
  let N := valuedFieldNorm K L vK vL residueDegree hformula
  have hnorm : N.normSubgroup = fieldNormSubgroup K L :=
    valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup K L vK vL residueDegree hformula
  (QuotientGroup.quotientMulEquivOfEq hnorm.symm).trans
    (N.normQuotientEquivZMod hϖK hϖL (hnorm ▸ hzero))

end
end LocalFieldTheory.DiscreteValuationField
