/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SourcePrefixRows

/-! # Installing one common-prefix controller layer

On an actual finite cell scheme, replace the rows at one maximal full-scope
grade by common-prefix rows. All other rows stay literal. The input profiles
are lawful only on the already constructed lower domains. The new-controller
incidences and their availability are constructed here, not input assumptions.

This is the row-installation half of the coupled grade induction. Existence
of the supported, grid-compatible selected lower profiles is still separate;
no full source-prefix extension or bountifulness theorem is claimed here.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.SourcePrefixLayer

open Transform Value ExtOrd SourcePrefixRows

variable {ι X : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A} {k : ℕ}

abbrev Controller (D : CellScheme A) (k) := {c : Cell D // D.cell c = (A, k)}

end VaughtConjecture.Knight.SourcePrefixLayer
