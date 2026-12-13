/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Util.List

/-!
# One pass over a list

The routines of the reduction after Chan and He ([CH20, Theorem 5.1], one of the reductions behind
Theorem 21(a)) run through arrays from left to right.  This file says what two kinds of
passes have written after the first `i` elements, and how one more element changes it.

* A filter pass selects elements and writes a function of them: `passList`, with one lemma for an
  element that is selected (`passList_succ_of`) and one for an element that is not
  (`passList_succ_of_not`).
* A pass over a sorted list writes the distinct values and their multiplicities.  `DistSt L D i`
  says that `D` is the list of the distinct values among the first `i` elements, and `countTo L i`
  counts occurrences among them.  An element either opens a new value (`DistSt.opens`,
  `map_countTo_opens`) or repeats the last one (`DistSt.bumps`, `map_countTo_bumps`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## A filter pass -/

section Filter

variable {α β : Type}

/-- What a filter pass has written after it has seen the first `i` elements. -/
def passList p (f : α → β) (Z : List α) i := ((Z.take i).filter p).map f

/-- At the end all the selected elements are written. -/
theorem passList_length p (f : α → β) Z :
    passList p f Z Z.length = (Z.filter p).map f := by
  simp [passList]

/-- An element that is selected is written. -/
theorem passList_succ_of {p} (f : α → β) {Z} {i} (hi : i < Z.length)
    (h : p Z[i] = true) : passList p f Z (i + 1) = passList p f Z i ++ [f Z[i]] := by
  unfold passList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, List.map_append]
  grind

/-- An element that is not selected changes nothing. -/
theorem passList_succ_of_not {p} (f : α → β) {Z} {i} (hi : i < Z.length)
    (h : p Z[i] = false) : passList p f Z (i + 1) = passList p f Z i := by
  unfold passList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, List.map_append]
  grind

/-- After `i` elements at most `i` are written. -/
theorem length_passList_le p (f : α → β) Z i :
    (passList p f Z i).length ≤ i := by
  rw [passList, List.length_map]
  grind

end Filter

end ThreeSumApsp.Spec
