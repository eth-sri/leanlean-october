/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.BlockInterpolation

/-! # Finite interpolation preserving an entire faithful prefix

Two normalized witnesses agreeing at a grade-visible source cut can be joined,
keeping the first witness on the entire closed prefix. No extra visibility grade
is required: the cut itself belongs to the retained side. Combining this with
source-only interpolation gives an exact finite test for retaining an old prefix
while satisfying new literal source reads. It constructs witnesses, not rows.
-/

@[expose] public section

namespace VaughtConjecture.Knight.SharpWitnessComposition

open Transform Value ExtOrd

/-- Bounded replacements do not bring an input above a visible cut back to the prefix. -/
theorem replace_gt_visible_cut {m k i a x}
    (ha : SelfVis m a) (hk : k ≤ m) (hx : a < x) :
    a < extVisibilityReplace x k i := by
  rcases a.cases with rfl | rfl | ⟨b, rfl⟩
  · grind [extVisibilityReplace_ne_bot, ne_of_gt]
  · simp_all
  rcases x.cases with rfl | rfl | ⟨c, rfl⟩
  · assumption
  · assumption
  rw [extVisibilityReplace_ofOrd, ofOrd_lt_ofOrd]
  exact visReplace_gt_of_gt (hk.trans (selfVis_ofOrd_iff.mp ha)) (ofOrd_lt_ofOrd.mp hx)

/-- The entire closed prefix is invariant under bounded replacements. -/
theorem replace_le_visible_cut_iff {m k i a x}
    (ha : SelfVis m a) (hk : k ≤ m) (hi : i ≤ k) :
    extVisibilityReplace x k i ≤ a ↔ x ≤ a := by
  constructor
  · intro h
    by_contra
    exact not_lt_of_ge h (by grind [replace_gt_visible_cut])
  intro h
  exact (evr_mono h hi).trans_eq
    (evr_eq_self_of_selfVis (selfVis_mono ha hk) i)

end VaughtConjecture.Knight.SharpWitnessComposition
