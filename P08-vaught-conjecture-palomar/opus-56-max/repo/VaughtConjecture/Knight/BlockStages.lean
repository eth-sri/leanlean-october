/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Tower

/-! # The block schedule, without stopping-rank machinery

Elementary stage arithmetic used by both receiving and the later rank analysis. -/

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower Value

/-! ### The canonical block schedule -/

/-- The canonical block levels as limit stages: `blockStage ξ := ⟨blockLevel ξ, _⟩` with
`blockLevel ξ = ω + ω·ξ` (`Knight/Value.lean`).  The stage schedule of the Knight stopping rank:
block `ξ` runs from its terminal level `blockStage ξ` to its failed target `blockStage (ξ + 1)`. -/
noncomputable def blockStage (ξ : Ordinal.{0}) : LimitStage :=
  ⟨blockLevel ξ, isSuccLimit_blockLevel ξ⟩

theorem blockStage_strictMono : StrictMono blockStage :=
  fun _ _ h => Subtype.mk_lt_mk.mpr (blockLevel_strictMono h)

theorem blockStage_mono : Monotone blockStage := blockStage_strictMono.monotone

/-- The base stage is `ω`: sources of the Knight rank are models of `S^ω`. -/
theorem blockStage_zero : blockStage 0 = ⟨Ordinal.omega0, Ordinal.isSuccLimit_omega0⟩ :=
  Subtype.ext blockLevel_zero

namespace KnightRealization

/-- The base-source stage bound. -/
theorem blockStage_zero_le (ξ) : blockStage 0 ≤ blockStage ξ :=
  blockStage_mono (by simp)

/-- Terminal stage to failed target of the same block. -/
theorem blockStage_le_succ (ξ) : blockStage ξ ≤ blockStage (ξ + 1) :=
  blockStage_mono (by simp)

end KnightRealization

end VaughtConjecture.Knight
