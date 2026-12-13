module

public import ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationAddVal
public import ValuedFieldTheory.Valuation.DiscreteValuationField.Basic
public import ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Degree
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Uniqueness
public import ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.ResidueQuotient
public import ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.TeichmullerDecomposition
public import ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationIdeal
public import ValuedFieldTheory.Valuation.DiscreteValuationField.AddVal
public import ValuedFieldTheory.Valuation.HenselLemma
public import ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
public import ClassFieldTheory.LubinTate.FiniteLevel.ChangedUniformizer
public import ClassFieldTheory.LubinTate.FiniteLevel.CompletedEvaluation
public import ClassFieldTheory.LubinTate.FiniteLevel.CompletedIterates
public import ClassFieldTheory.LubinTate.FiniteLevel.DivisionPolynomial
public import ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameters
public import ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.Core
public import ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
public import ClassFieldTheory.LubinTate.FiniteLevel.LevelAbelian
public import ClassFieldTheory.LubinTate.FiniteLevel.LevelAutomorphisms
public import ValuedFieldTheory.LocalField.DiscreteValuationField.Basic
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.IdealQuotients
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramified
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.GaloisIntegerRing
public import ValuedFieldTheory.Ramification.GaloisValuation.IntermediateFieldRestriction
public import ValuedFieldTheory.Valuation.LocalRingEquiv
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteIntegralClosure
public import ClassFieldTheory.LubinTate.FiniteLevel.NormSubgroup
public import ClassFieldTheory.LubinTate.FiniteLevel.NormUniformizer
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveAction
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveDisplacement
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveEisenstein
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveRoot
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveTorsion
public import ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveUniformizer

@[expose] public section

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/































set_option autoImplicit false

/-!
# General finite-level Lubin--Tate theory

Public aggregate for the characteristic-independent standard division
polynomials, primitive torsion fields, analytic formal-module action, explicit
finite Galois parameterization, integral-closure valuation, ramification
filtrations and their Herbrand formula, level-field tower, and the norm of a
primitive uniformizer.  It also exports stability of a standard level under
a principal-unit change of its defining uniformizer.
-/
