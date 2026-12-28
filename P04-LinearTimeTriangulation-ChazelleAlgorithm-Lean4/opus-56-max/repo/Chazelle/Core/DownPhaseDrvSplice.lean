module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildCmp

/-!
# Down-phase driver, S-M1 and S-M2: arcs as gaps of the event list, and splicing

* **S-M1** (`buildNF_arc`): for `K > 0`, arc `j` of `buildNF M Q L E` is the gap of `E` after
  the event at index `gapStarts j` (from the event `E[m]` to the event `E[m + 1]`), and the arcs
  are listed in the order of `E` (`seq = range`).
* **S-M2** (`splice_ok`): appending chords `L₂` to `L` and merging (by the comparator `codeLe`) a
  sorted list `E₂` of the new event codes `2|L| …` into the sorted list `E` gives a sorted
  permutation of all event codes of `L ++ L₂`, a valid input of `BuildNFSortedSpec`.  The old codes
  name the same walk positions in `L ++ L₂` (`wposOf_append`).

Design: `docs/design-downphase-driver.md` §4.2 (g).
-/

namespace Chazelle.Core.DownDrv

@[expose] public section

open BuildNF (wposOf tieBit buildNF arcRec arcList)

variable {j c c' : ℕ}

variable {M : Model} {Q : Polygon} {L L₂ : List (ℕ × ℕ × ℕ)} {E E₂ : List ℕ}

/-! ## S-M1 -/

section
variable (hK : 0 < L.length)
include hK

/-- **The arcs of `buildNF` are the gaps of the event list, in order.** -/
theorem buildNF_arcs :
    (buildNF M Q L E).arcs = (M.gapStarts Q L E).map (arcRec M Q L E) := by
  grind [arcList, buildNF]

/-- Arc `j` runs from the event at `gapStarts j` to the next event. -/
theorem buildNF_arc (hj : j < (M.gapStarts Q L E).length) :
    (buildNF M Q L E).arcs.getD j ⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩ =
      { reg := (arcRec M Q L E ((M.gapStarts Q L E).getD j 0)).reg,
        s := wposOf L (E.getD ((M.gapStarts Q L E).getD j 0) 0),
        e := wposOf L (E.getD (((M.gapStarts Q L E).getD j 0 + 1) % E.length) 0) } := by
  grind [arcRec, buildNF_arcs]

end

/-- The arc sequence of `buildNF` is the identity order. -/
theorem buildNF_seq : (buildNF M Q L E).seq = List.range (buildNF M Q L E).arcs.length := rfl

/-! ## S-M2 -/

section
variable (hc : c < 2 * L.length)
include hc

theorem getD_append_left :
    (L ++ L₂).getD (c / 2) (0, 0, 0) = L.getD (c / 2) (0, 0, 0) := by
  grind

/-- **Old event codes name the same walk positions after appending chords.** -/
theorem wposOf_append : wposOf (L ++ L₂) c = wposOf L c := by
  grind [wposOf, BuildRegions.crec]

theorem codeLe_append (hc' : c' < 2 * L.length) :
    M.codeLe Q (L ++ L₂) c c' ↔ M.codeLe Q L c c' := by
  grind [wposOf_append, tieBit, Core.Model.codeLe]

end

open Classical in
/-- The comparator as a Boolean function. -/
noncomputable def codeLeB (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (M.codeLe Q L a b)

attribute [grind =] codeLeB

/-- **The spliced event list.** -/
noncomputable def splice (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E E₂ : List ℕ) :
    List ℕ :=
  List.merge E E₂ (codeLeB M Q L)

/-- **S-M2: splicing gives a valid sorted event list for the extended chord list.** -/
theorem splice_ok (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (M.codeLe Q L))
    (hperm₂ : E₂.Perm ((List.range (2 * L₂.length)).map (2 * L.length + ·)))
    (hsort₂ : E₂.Pairwise (M.codeLe Q (L ++ L₂))) :
    (splice M Q (L ++ L₂) E E₂).Perm (List.range (2 * (L ++ L₂).length)) ∧
      (splice M Q (L ++ L₂) E E₂).Pairwise (M.codeLe Q (L ++ L₂)) := by
  constructor
  · refine (List.merge_perm_append (le := codeLeB M Q (L ++ L₂))).trans ?_
    rw [List.length_append, Nat.mul_add, List.range_add]
    grind
  · exact (List.pairwise_merge
        (by grind [Core.Model.codeLe])
        (by grind [Core.Model.codeLe])
        E E₂ (by
          refine hsort.imp_of_mem fun {a b} ha hb hab => ?_
          grind [codeLe_append]) (auto hsort₂.imp)).imp (by grind)
