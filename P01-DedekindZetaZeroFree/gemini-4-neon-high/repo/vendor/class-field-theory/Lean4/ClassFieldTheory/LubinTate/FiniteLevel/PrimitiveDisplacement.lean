module

public import ClassFieldTheory.LubinTate.FiniteLevel.CompletedIterates
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveAction
public import ClassFieldTheory.LubinTate.FiniteLevel.LevelAutomorphisms
public import ValuedFieldTheory.Valuation.DiscreteValuationField.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.Invariant.Basic
public import ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Degree
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Uniqueness
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

noncomputable section
open scoped Polynomial PowerSeries
universe u v
namespace LubinTate
open LocalFieldTheory.DiscreteValuationField LocalFieldTheory.DiscreteValuationField.CompleteDVF ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K] {F : LocalField.{u, v} K} {π : F.valuationSubring}

local instance : UniformSpace F.valuationSubring := ⊥
local instance (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal
local instance (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (show IsAdic (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal from rfl).isAdicComplete_iff.mp
    (standardLubinTateLevelCompleteDVF hπ n).isAdicComplete |>.1
local instance (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (show IsAdic (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal from rfl).isAdicComplete_iff.mp
    (standardLubinTateLevelCompleteDVF hπ n).isAdicComplete |>.2
local instance (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra F.valuationSubring (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (standardLubinTateLevelCoefficientHom hπ n).toAlgebra

theorem standardLubinTateEndomorphismValue_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n k : ℕ) :
    standardLubinTateEndomorphismValue hπ n (π ^ k) =
      standardLubinTatePrimitivePointIterateInteger hπ n k :=
  standardLubinTateEndomorphismEvalAt_uniformizer_pow hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) k

theorem standardLubinTatePrimitivePointIterateInteger_hasEval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n k : ℕ) :
    PowerSeries.HasEval (standardLubinTatePrimitivePointIterateInteger hπ n k) := by
  rw [← standardLubinTateEndomorphismValue_uniformizer_pow hπ n k]
  exact standardLubinTateEndomorphismValue_hasEval hπ n (π ^ k)

end LubinTate
end
