module

public import ValuedFieldTheory.LocalField.DiscreteValuationField.IwasawaPrincipalUnits
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.IdealQuotients
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuationExactSequence
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormQuotient
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormSubgroupFunctoriality
public import ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnitTopology

@[expose] public section

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Reusable Lubin--Tate norm calculations in equal characteristic

Public aggregate for higher-unit norms, containment of the standard subgroup
in the finite-level norm subgroup, and the corresponding finite quotient
calculation.  The exact norm-subgroup equality, which uses finite local
reciprocity, is exported by
`LocalClassFieldTheory.LubinTateApplication`.
-/
