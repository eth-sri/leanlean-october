/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Value

/-! # Finite-cut observations

Capping at an ordinal and strict truncation record exactly the same information:
the literal value below the cutoff, and one common value at or above it. Their
kernels coincide (`min_eq_min_iff_truncExt_eq`). Observing a lower cutoff commutes
with higher truncation, so capped agreement is both preserved and reflected by
stage reduction.

These are scalar order identities, including cutoff zero. No visibility, limit
stage or lawfulness premise is used. In particular, this file does **not** assert
that a section capped at an arbitrary cutoff remains lawful.
-/

@[expose] public section

namespace VaughtConjecture.Knight.Value
open ExtOrd

/-- Truncation does not change an observation at or below its cutoff. -/
theorem min_truncExt_of_le {α γ}
    (hγ : γ ≤ ofOrd α) (x) :
    min (truncExt α x) γ = min x γ := by
  grind [lt_or_ge, truncExt_id_of_lt, truncExt_eq_top_of_ge]

/-- Capping and strict truncation have the same equality kernel. -/
theorem min_eq_min_iff_truncExt_eq {α x y} :
    min x (ofOrd α) = min y (ofOrd α) ↔ truncExt α x = truncExt α y := by
  constructor
  · intro h
    have h' := congrArg (truncExt α) h
    grind [truncExt_min, truncExt_ofOrd_of_le]
  intro h
  simpa [min_truncExt_of_le] using congrArg (fun z => min z (ofOrd α)) h

end VaughtConjecture.Knight.Value
