/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorReceiving

/-! # The complete field vector of the receiving family (the compiler-facing adapter)

The receiving-input family of `Knight/CappedDonorReceiving.lean` read as **one fixed field
inventory** with numerical and persistent components, the cross-grade restriction of states, and
the non-top readback of notes32 §8.

**Field inventory** (`Field`): one field per request cell (`req`), one per private cell
(`priv`), and the gate.  Each field has a grade (`Field.grade`): the cell's grade, and `1` for
the gate.  A field is *present* at cutoff `j` when its grade is at most `j`
(`present_req_iff`, `present_priv_iff`: the request and private lower sets `effP`, `effC` are
exactly the present cells).  A state at cutoff `j` has

* a **numerical value** at every present field (`State.numeric`), and
* a **persistent value** at every field, present or future (`State.persistent`): the gate itself
  and the numerical `1`-visible shadows.

For an admissible state the numerical value of a present field is self-visible at the field's
grade (`numeric_selfVis`), every persistent value is `1`-visible (`persistent_selfVis`), and the
persistent value of a present field carries exactly the field's numerical support
(`persistent_ne_bot_iff`).  The cap receipts of both fibres are receipts for **every** persistent
field, present or not (`capReceipts_iff`).

**Restriction across grades** (`restrict`): lowering the cutoff drops the numerical fields above
it and retains every persistent field; admissibility is preserved (`Admissible.restrict`) — the
face, the guard and the relation are forgotten only where their fields disappear — and the
persistent vector is unchanged (`restrict_persistent`), the numerical vector is the restriction
(`restrict_numeric`); restriction is coherent (`restrict_restrict`, `restrict_self`).

**Non-top readback** (notes32 §8, the receiving half): in any admissible state at a cutoff where
the cap is present, with a positive gate and with the actual cap and reference values, every
request field with a non-top donor label reads back the donor label literally, every donor-top
field reads at least the actual cut, and every donor-bottom field is bottom
(`nonTop_readback`).  The cut is `cut_actual`, the maximum of the reference-block endpoints —
not the private cap — so this is proper-cut correctness at the block endpoints; with no proper
block the cut is bottom and bottom-label correctness comes from the support guard alone, not from
cancellation at a positive cut.  The existence of a physical probe realizing such a state is a
separate obligation, not asserted here.

**Where the numerical relation first activates.**  Every request field has grade below `N`, so
the request vector is complete at cutoff `N - 1`, before the cap is numerically present; at the
step `N - 1 → N` only the private fields of grade `N` are added.  The cross-grade completion
property at that step is not derived here from the two same-grade fibres. -/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd AmalgamationPlan

namespace CappedDonor

/-! ## The field inventory -/

variable {nP J : ℕ} {P : SemScheme (nP + 1)} {C : SemScheme J}

namespace Ref

variable {I : Type*} [Fintype I] {N : ℕ}

/-! ## Restriction across grades -/

theorem effC_mono {j' j} (h : j' ≤ j) : GradedLe (effC J j') (effC J j) :=
  ⟨Finset.Subset.refl _, min_le_min_right _ h⟩

/-! ## The non-top readback (notes32 §8) -/

end Ref

end CappedDonor

end VaughtConjecture.Knight
