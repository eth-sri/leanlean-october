/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorFields
public import VaughtConjecture.Knight.PositiveNormalization

/-! # The synchronized source-profile family and its normalization (the source-family adapter)

The **source profiles** are the specialization of the receiving family of
`Knight/CappedDonorReceiving.lean` in which the two-component state is one field vector: the
persistent value of every *present* field is the `1`-visible rounding of its numerical value
(`Synchronized`), while the persistent values of *future* fields are retained as they are.  Such
a state is determined by its single source vector `State.sourceProfile` (numerical values at
present fields, persistent values at future fields): `persistent = R₁ ∘ sourceProfile`
(`Synchronized`, `synchronized_iff`).

This is a specialization of the source family only.  Arbitrary physical sections are **not**
required to satisfy it (a positive persistent shadow with a bottom numerical owner at an inactive
controller is a legitimate physical section but not a source profile); nothing here extracts a
source profile from a physical section, and no positive-continuability filtering is imposed.

* **Resynchronization** (`resync`): recompute the present persistent fields from the numerical
  values, retain the future ones.  It preserves admissibility (`Admissible.resync`) and makes any
  admissible state synchronized (`resync_synchronized`); when the numerical fields agree with a
  synchronized state below a permissible cap, the cap receipts of every persistent field survive
  resynchronization (`resync_capReceipts`).
* **Both same-grade fibres on source profiles** (`exists_private_lift_sync`,
  `exists_request_lift_sync`): the general fibres followed by resynchronization — the lifted
  state is admissible and synchronized, retains the prescription literally and the other section
  below the cap, and carries **complete cap receipts** for every persistent field, present or
  future.  At bottom cap the general fibres already resynchronize (`offState`).
* **Normalization preservation** (`mapState`, `Admissible.map`, `Synchronized.map`): applying a
  bottom-reflecting normalized witness `σ` with suppressor `gTop K`, `K` at least the grades
  currently present and at least `1` (the arity form `K ≥ J` is `Admissible.map_of_arity`), to
  every field —
  the shape of the incoming normalization maps (`FiniteOrbitEmbedding.interpolate`,
  `SourceBlockPadding.pad`; `Admissible.interpolate`, `Admissible.pad`) — preserves admissibility
  and synchronization.  The selector commutes with such maps (`cut_map`, `sel_map`), so the
  numerical relation is preserved exactly; supports are preserved because `σ` reflects bottom. -/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd AmalgamationPlan

namespace CappedDonor

namespace Ref

variable {I : Type*} [Fintype I] {nP N J : ℕ} {P : SemScheme (nP + 1)} {C : SemScheme J}

/-! ## The source profile and synchronization -/

/-! ## Resynchronization -/

/-! ## Both same-grade fibres on source profiles -/

/-! ## Normalization preservation -/

section Map

variable {K : ℕ} {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop K) σ)

include hσ

theorem map_comm {k : ℕ} (hk : k ≤ K) (x : ExtOrd) {i : ℕ} (hi : i ≤ k) :
    σ (extVisibilityReplace x k i) = extVisibilityReplace (σ x) k i :=
  hσ.clause5 x k (by rw [gTop_of_le hk]; exact le_top) i hi

theorem selfVis_map {k : ℕ} (hk : k ≤ K) {x : ExtOrd} (h : SelfVis k x) : SelfVis k (σ x) := by
  change extVisibilityReplace (σ x) k k = σ x
  rw [← map_comm hσ hk x le_rfl, h]

end Map

end Ref

end CappedDonor

end VaughtConjecture.Knight
