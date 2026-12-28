module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildStack
public import Chazelle.Chain.Sides

/-!
# WP-C (BuildNF): the sorted attachment events form a parenthesis word

`BuildNF` sorts the `2K` attachment events of the chords by key, ties broken by the tie rule.  An
event is a triple `(i, k, o)`: the chord index, the key of this end, the key of the other end.
The **tie rule**: at equal keys, the event whose other end is cyclically *farther* along the walk
comes first (`cycDist n k o`, the distance from `k` to `o` going up the walk, cyclically).

## Results

* `sideInArc_iff_cycDist`: for three distinct keys in `[0, n)`, `x` is strictly between `k` and
  `y` iff `x` is cyclically closer to `k` than `y`.  With `Model.TieDown`/`Model.TieUp`
  (`Chazelle.Core.FactsTie`) this identifies the tie rule with the direction rule used by the
  machine (at a vertex whose leaving edge goes down, the west chord's event comes first; up: the
  east chord's).
* `noCross_of_sorted`: if the chords do not cross (the geometric `WalkAx.no_cross`), distinct
  chords have distinct key pairs, and the event list is sorted by key and the tie rule, then the
  chord word of the event list is a parenthesis word (`BuildStack.NoCross`, `BuildStack.Twice`),
  so the stack pass of `Chazelle.Core.NFBuildStack` applies.
-/

namespace Chazelle.Core.BuildSort

@[expose] public section

open List
open Chazelle.Chain (sideInArc)

variable {n k x y : ℝ}

/-- The cyclic distance from the key `k` up to the key `x` on a walk of length `n`. -/
noncomputable def cycDist (n k x : ℝ) : ℝ := if k < x then x - k else x - k + n

/-- **Cyclic betweenness is comparison of cyclic distances.** -/
theorem sideInArc_iff_cycDist (_hk : 0 ≤ k ∧ k < n) (hx : 0 ≤ x ∧ x < n)
    (hy : 0 ≤ y ∧ y < n) (hkx : k ≠ x) (hky : k ≠ y) :
    sideInArc k y x ↔ cycDist n k x < cycDist n k y := by
  grind [sideInArc, cycDist]

/-- An attachment event: chord index, key of this end, key of the other end. -/
abbrev Ev := ℕ × ℝ × ℝ

/-- **The sort order of events**: by key, and at equal keys the event whose other end is
cyclically farther first. -/
def EvLe (n : ℝ) (e f : Ev) : Prop :=
  e.2.1 < f.2.1 ∨ (e.2.1 = f.2.1 ∧ cycDist n f.2.1 f.2.2 ≤ cycDist n e.2.1 e.2.2)

/-- The chord index occurs in the chord word as often as its events in the list. -/
theorem count_map_fst (L : List Ev) (i : ℕ) :
    (L.map Prod.fst).count i = (L.filter fun e => e.1 == i).length := by
  rw [count_eq_countP, countP_map, countP_eq_length_filter]
  rfl

/-- **The two events of a chord**: in a list where every event's partner (other end first) is
present and every chord has exactly two events, two events of one chord at two positions are
partners. -/
theorem partner_of_sublist {L : List Ev} (hkey : ∀ e ∈ L, e.2.1 ≠ e.2.2)
    (hpair : ∀ e ∈ L, (e.1, e.2.2, e.2.1) ∈ L)
    (htwice : ∀ e ∈ L, (L.map Prod.fst).count e.1 = 2) {e₁ e₂ : Ev} (h : [e₁, e₂] <+ L)
    (hi : e₁.1 = e₂.1) : e₂ = (e₁.1, e₁.2.2, e₁.2.1) := by
  grind [count_map_fst]

/-- **The sorted events form a parenthesis word.** -/
theorem noCross_of_sorted {L : List Ev}
    (hkey : ∀ e ∈ L, 0 ≤ e.2.1 ∧ e.2.1 < n ∧ 0 ≤ e.2.2 ∧ e.2.2 < n ∧ e.2.1 ≠ e.2.2)
    (hpair : ∀ e ∈ L, (e.1, e.2.2, e.2.1) ∈ L)
    (htwice : ∀ e ∈ L, (L.map Prod.fst).count e.1 = 2)
    (hcross : ∀ e ∈ L, ∀ f ∈ L, e.1 ≠ f.1 →
      ¬ (sideInArc e.2.1 e.2.2 f.2.1 ∧ sideInArc e.2.2 e.2.1 f.2.2))
    (hsame : ∀ e ∈ L, ∀ f ∈ L, e.2 = f.2 → e.1 = f.1)
    (hsorted : L.Pairwise (EvLe n)) :
    BuildStack.NoCross (L.map Prod.fst) ∧ BuildStack.Twice (L.map Prod.fst) := by
  refine ⟨fun i j hij hsub => ?_, fun x hx => ?_⟩
  · obtain ⟨l', hl', hmap⟩ := sublist_map_iff.1 hsub
    rcases l' with _ | ⟨e₁, _ | ⟨f₁, _ | ⟨e₂, _ | ⟨f₂, _ | ⟨g, l'⟩⟩⟩⟩⟩ <;> simp at hmap
    obtain ⟨h1⟩ := hmap
    have hmem : ∀ e ∈ [e₁, f₁, e₂, f₂], e ∈ L := fun e he => hl'.subset he
    have he₂ : e₂ = (e₁.1, e₁.2.2, e₁.2.1) := auto partner_of_sublist _ hpair htwice
      ((by simp : [e₁, e₂] <+ [e₁, f₁, e₂, f₂]).trans hl')
    have hf₂ : f₂ = (f₁.1, f₁.2.2, f₁.2.1) := auto partner_of_sublist _ hpair htwice
      ((by simp : [f₁, f₂] <+ [e₁, f₁, e₂, f₂]).trans hl')
    -- the order
    grind [sideInArc, EvLe, cycDist]
  grind
