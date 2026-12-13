module

public import ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.PrimeContractions
public import ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.OrbitCardinality
public import ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic
public import ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import ValuedFieldTheory.Valuation.AbsoluteValue.Theory.Core
public import ValuedFieldTheory.Valuation.Completion.DegreeNormTrace
public import ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
public import ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
public import ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import ValuedFieldTheory.Valuation.AbsoluteValue.ValuationSubring
public import ValuedFieldTheory.Valuation.Completion.FiniteLocalization
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.Core
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormula
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaCoefficients
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaExtension
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaIntegralClosure
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.RamificationInvariants
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.UniqueValuationSubring
public import ValuedFieldTheory.Ramification.HilbertRamification.DecompositionGroup
public import ValuedFieldTheory.Valuation.DiscreteValuationField.ResidueField
public import ValuedFieldTheory.Valuation.Henselian.IrreduciblePolynomialBounds
public import ValuedFieldTheory.Valuation.AbsoluteValue.Completeness

@[expose] public section

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Dedekind-domain decomposition and inertia

Decomposition groups, inertia groups, fixed fields, and tower formulas for
primes in finite Galois extensions of Dedekind domains.
-/
