/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Terminal
public import VaughtConjecture.Knight.Directedness
public import VaughtConjecture.Knight.FiniteOffset
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Value
public import VaughtConjecture.Knight.Type
public import VaughtConjecture.Knight.TopGradeDichotomy

/-! # Elementary grade bounds at finite characteristic

These bounds use the coinitial top-grade characterization only. Historical
anchor-threshold and profile-code consequences remain in `AnchorThresholdBoundary`,
which reexports these declarations without changing their names or statements.
-/

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower StageType KnightRealization Value ExtOrd

universe w

variable {M : Type w} {α : LimitStage} {R : KnightRealization α M}

/-- A constant tail above every context bounds the top grade of every context. -/
theorem topGrade_le_of_isCoinitial {K}
    (hcoin : KnightRealization.IsCoinitial {x : R.LabelledExt | x.type.topGrade = K})
    (x : R.LabelledExt) : x.type.topGrade ≤ K := by
  obtain ⟨y, hxy, hy⟩ := hcoin x
  exact (LabelledExt.topGrade_mono hxy).trans_eq (hy (le_refl y))

end VaughtConjecture.Knight
