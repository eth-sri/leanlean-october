/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.CappedLifting

/-! # Literal row splice at a grade cut

Retain all proper boundary rows, including higher-grade and long rows. The
full-scope rows already constructed on the smaller grade cut are transported
across their exact lower domains; their source values are not renormalized.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.GradeCutLayerRows

open Transform Value ExtOrd

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} (D : CellScheme A) (sem : Semantics D)

theorem cast_respects {B C : Finset ι × ℕ} (h : B = C)
    {p} (hr : RespectsSemanticsBelow sem B p) :
    RespectsSemanticsBelow sem C fun d => p ⟨d.1, h.symm ▸ d.2⟩ := by
  aesop

end VaughtConjecture.Knight.GradeCutLayerRows
