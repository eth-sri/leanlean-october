/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.SetTheory.Ordinal.Family

/-!
# Small ordinal facts

Neutral helpers about countable ordinals, used by the Scott refinement count, the Borel
`BFEquiv` analysis, and the ranked-thinness package, together with the comparison of
`WellFounded.rank` along a relation homomorphism (`rank_le_rank_of_relHom`, not necessarily
injective) used for tree heights. Nothing here is specific to infinitary logic, descriptive set
theory, or any one of those consumers.  It also records the greatest attainable stage
(`exists_forall_iff_le_of_bounded_of_isSuccLimit_closed`): a downward-closed property of ordinals
holding at `0`, closed at successor limits and bounded, holds exactly up to a last, attained
stage, with a convenience form below `ω₁`.

Both shapes of the countability statement are provided: `Set.Countable (Set.Iio β)` and the
`Countable` *instance* on the coercion, since consumers need one or the other and converting
at each site is noise.

The greatest-attainable-stage lemma was offered for upstreaming by a consumer of this library.
-/

@[expose] public section

universe u

namespace InfinitaryLogic

/-- For `β < ω₁`, the ordinals below `β` form a countable **type**. -/
theorem countable_Iio_of_lt_omega1 (β : Ordinal.{0}) (hβ : β < Ordinal.omega 1) :
    Countable (Set.Iio β) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  calc Cardinal.mk _
      = Cardinal.lift.{1} β.card := Cardinal.mk_Iio_ordinal β
    _ ≤ Cardinal.lift.{1} Cardinal.aleph0 := Cardinal.lift_le.mpr (by
    have hlt := Cardinal.lt_omega_iff_card_lt.mp hβ
    simp_all)
    _ = Cardinal.aleph0 := by simp

/-- The same fact as a `Set.Countable`. -/
theorem setCountable_Iio_of_lt_omega1 (β : Ordinal.{0}) (hβ : β < Ordinal.omega 1) :
    Set.Countable (Set.Iio β) :=
  Set.countable_coe_iff.mp (countable_Iio_of_lt_omega1 β hβ)

/-! ## The greatest attainable stage -/

/-! ## Rank is monotone along relation homomorphisms -/

end InfinitaryLogic
