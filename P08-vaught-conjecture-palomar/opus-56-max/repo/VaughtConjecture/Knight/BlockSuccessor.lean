/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.BlockStages
public import VaughtConjecture.Knight.StableLift
public import VaughtConjecture.Knight.Rank

/-! # Successor stages and the next block

This arithmetic bridge is independent of terminal defects and occurrence supply.
-/

@[expose] public section

namespace VaughtConjecture.Knight
open Value

/-- Successor block stages are next blocks. -/
theorem blockStage_succ_eq_nextBlock (ρ) :
    blockStage (ρ + 1) = (blockStage ρ).nextBlock := by
  apply Subtype.ext
  have h := blockLevel_succ ρ
  assumption

/-- Models at a successor block are determined by their reduct one block below. -/
theorem KnightRealization.eq_of_reduct_eq_blockStage {M : Type*} {ξ : Ordinal.{0}}
    {N N' : KnightRealization (blockStage (ξ + 1)) M} (hN : N.IsModel) (hN' : N'.IsModel)
    (h : N.reduct (blockStage_le_succ ξ) = N'.reduct (blockStage_le_succ ξ)) : N = N' := by
  have key {β : LimitStage} (he : β = (blockStage ξ).nextBlock) (hle : blockStage ξ ≤ β)
      {N N' : KnightRealization β M} (hN : N.IsModel) (hN' : N'.IsModel)
      (h : N.reduct hle = N'.reduct hle) : N = N' := by
    subst he
    exact eq_of_reduct_eq hN hN' h
  exact key (blockStage_succ_eq_nextBlock ξ) _ hN hN' h
end VaughtConjecture.Knight
