module

public import ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.All
public import ClassFieldTheory.LubinTate.EqualCharacteristic.Existence.All
public import ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.All
public import ClassFieldTheory.LubinTate.EqualCharacteristic.FormalModule.All
public import ClassFieldTheory.LubinTate.EqualCharacteristic.Frobenius.All
public import ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.All
public import ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.All
public import ValuedFieldTheory.LocalField.DiscreteValuationField.Basic
public import ValuedFieldTheory.Valuation.DiscreteValuationField.AddVal
public import ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.Core
public import ValuedFieldTheory.Valuation.HenselLemma
public import ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
public import ValuedFieldTheory.Valuation.DiscreteValuationField.Basic
public import ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationAddVal
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteIntegralClosure
public import ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Uniqueness
public import ValuedFieldTheory.LocalField.DiscreteValuationField.IwasawaPrincipalUnits
public import ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.All

@[expose] public section

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Equal-characteristic Lubin--Tate theory

Public aggregate for the equal-characteristic Lubin--Tate construction.  It
includes the Laurent-series model, finite and completed Lubin--Tate levels,
and the Frobenius and theta constructions.  The local-class-field-theory
norm-subgroup calculation and its transport live in
`LocalClassFieldTheory.LubinTateApplication`.

Each mathematical stage has a reader-facing aggregate below
`LubinTate.EqualCharacteristic`; declarations remain in the matching
namespace.
-/
