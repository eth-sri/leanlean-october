module

public import Chazelle.Auto
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Basic
public import Mathlib.Data.List.GetD

/-!
# WP-C (BuildNF): the stack pass over a parenthesis word

`BuildNF` sorts the `2K` attachment events of the chords along the walk; reading the sorted events
as chord indices gives a word `w` in which every chord occurs twice.  The tie fact
(`Chazelle.Core.FactsTie`) and the absence of crossings (`WalkAx.no_cross`) make `w` a
**parenthesis word**: no pattern `i … j … i … j` with `i ≠ j` (`NoCross`).  This file is the
abstract algorithm run on `w`:

* `step st x`: pop if `x` is on top of the stack, push otherwise; `run u` folds it over `u`;
* `openList u`: the chords open after the prefix `u` (exactly one occurrence), latest first.

## Results

* `run_eq_openList`: on every prefix of a parenthesis word, the stack is `openList` of the prefix
  (so a closing event always finds its chord on top: the pass never pops a wrong chord);
* `run_eq_nil`: after the whole word the stack is empty;
* `openList_snoc_open`, `openList_snoc_close`: an opening event pushes, a closing one pops;
* `label_eq_iff`: two gaps of the word (after the prefixes of lengths `m` and `m'`) get the same
  label (top of the stack, `none` for the root region) iff every chord is open at both or at
  neither — i.e. iff no chord separates them.  Together with the cut structure (two non-cut
  positions face the same region iff no chord separates their keys) this identifies the regions
  of the submap with the labels.
-/

namespace Chazelle.Core.BuildStack

@[expose] public section

open List

variable {u rest w v u' : List ℕ} {x i j m m' : ℕ}

/-- One step of the stack pass: pop if `x` is on top, push otherwise. -/
def step (st : List ℕ) (x : ℕ) : List ℕ := if st.head? = some x then st.tail else x :: st

/-- The stack after reading `u`. -/
def run (u : List ℕ) : List ℕ := u.foldl step []

/-- The chords open after `u` (exactly one occurrence in `u`), the latest opened first. -/
def openList (u : List ℕ) : List ℕ := u.reverse.filter fun x => decide (u.count x = 1)

/-- Every letter of `w` occurs exactly twice. -/
def Twice (w : List ℕ) : Prop := ∀ x ∈ w, w.count x = 2

/-- **A parenthesis word**: no pattern `i … j … i … j` with `i ≠ j`. -/
def NoCross (w : List ℕ) : Prop := ∀ i j, i ≠ j → ¬ [i, j, i, j] <+ w

/-- The label of the gap after the first `m` letters: the innermost open chord (`none`: the root
region). -/
def label (w : List ℕ) (m : ℕ) : Option ℕ := (run (w.take m)).head?

theorem run_snoc (u : List ℕ) (x : ℕ) : run (u ++ [x]) = step (run u) x := by
  grind [run]

theorem mem_openList : x ∈ openList u ↔ u.count x = 1 := by
  grind [openList]

/-- **An opening event pushes.** -/
theorem openList_snoc_open (hx : u.count x = 0) :
    openList (u ++ [x]) = x :: openList u := by
  unfold openList
  rw [reverse_append, reverse_singleton, singleton_append, filter_cons,
    auto ite_eq_left]
  congr 1
  apply filter_congr
  grind

/-- **A closing event pops**: if `x` occurs once in `u` and is the latest open chord, reading it
again removes it. -/
theorem openList_snoc_close (hx : u.count x = 1)
    (hlist : openList u = x :: rest) : openList (u ++ [x]) = rest := by
  have hxu : x ∈ u.reverse := by grind
  obtain ⟨a, b, hab⟩ := List.append_of_mem hxu
  have hcnt : u.reverse.count x = 1 := by grind
  rw [hab, count_append, count_cons_self] at hcnt
  have hxa : x ∉ a := by grind
  have hxb : x ∉ b := by grind
  unfold openList at hlist ⊢
  rw [hab, filter_append, filter_cons, auto ite_eq_left] at hlist
  -- the part before `x` contributes nothing
  have ha : a.filter (fun y => decide (u.count y = 1)) = [] := by
    rcases hfa : a.filter (fun y => decide (u.count y = 1)) with _ | ⟨z, zs⟩
    · rfl
    · exfalso
      rw [hfa, cons_append, cons.injEq] at hlist
      have hz : z ∈ a := mem_of_mem_filter (by rw [hfa]; grind)
      grind
  rw [ha, nil_append, cons.injEq] at hlist
  rw [reverse_append, reverse_singleton, singleton_append, filter_cons,
    auto ite_eq_right, hab, filter_append, filter_cons,
    auto ite_eq_right, ← hlist.2]
  have hcongr : ∀ l : List ℕ, x ∉ l →
      l.filter (fun y => decide ((u ++ [x]).count y = 1)) =
        l.filter (fun y => decide (u.count y = 1)) := by
    intro l hl
    apply filter_congr
    grind
  grind

section
variable (htw : Twice w) (hnc : NoCross w)
include htw hnc

/-- The latest open chord of a prefix, when the next letter closes a chord: in a parenthesis
word, it is that chord. -/
theorem head_openList
    (hw : w = u ++ [x] ++ v) (hx : u.count x = 1) : ∃ rest, openList u = x :: rest := by
  have hxo := mem_openList.2 hx
  rcases hlist : openList u with _ | ⟨y, rest⟩
  · grind
  · refine ⟨rest, ?_⟩
    by_contra hne
    have hy1 : u.count y = 1 := auto mem_openList.1
    -- `x` then `y` in `u`
    have h1' : [x, y] <+ u := by simpa using (show [y, x] <+ u.reverse by
                                     have : [y, x] <+ openList u := by
                                       grind
                                     exact this.trans filter_sublist).reverse
    -- `y` occurs again after the current `x`
    have hyw := auto htw y
    exact hnc x y (Ne.symm (by grind)) (by rw [hw, append_assoc]; exact auto h1'.append)

/-- **The stack is the list of open chords** on every prefix of a parenthesis word. -/
theorem run_eq_openList :
    ∀ {u : List ℕ}, u <+: w → run u = openList u := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton u x ih =>
    intro hu
    obtain ⟨v, hv⟩ := hu
    rw [run_snoc, ih ⟨[x] ++ v, by rw [← hv, append_assoc]⟩]
    have hxw := auto htw x
    have hcx : u.count x ≤ 1 := by
      grind
    rcases Nat.lt_or_ge (u.count x) 1 with h0 | h1
    all_goals grind [openList_snoc_open, step, head_openList, openList_snoc_close, openList]

/-- **The stack is empty at the end** of a parenthesis word. -/
theorem run_eq_nil : run w = [] := by
  rw [run_eq_openList htw hnc (prefix_refl w)]
  unfold openList
  rw [filter_eq_nil_iff]
  intro x hx
  rw [mem_reverse] at hx
  simp [htw x hx]

/-- The label of a gap is the head of the open list. -/
theorem label_eq (m : ℕ) :
    label w m = (openList (w.take m)).head? := by
  grind [run_eq_openList, label]

end

/-- Equal open sets give equal open lists (for two prefixes of one word). -/
theorem openList_eq_of_prefix (h : u <+: u')
    (hiff : ∀ i, (u.count i = 1 ↔ u'.count i = 1)) : openList u = openList u' := by
  obtain ⟨v, rfl⟩ := h
  unfold openList
  rw [reverse_append, filter_append, show v.reverse.filter (fun x => decide ((u ++ v).count x = 1)) = [] by
      rw [filter_eq_nil_iff]
      grind, nil_append]
  grind

/-- If `j` is open after `u` and below the latest open chord `i`, then `j` occurs before `i` in
`u`. -/
theorem sublist_of_openList (h : openList u = i :: rest)
    (hj : j ∈ rest) : [j, i] <+ u := by
  have : [i, j] <+ u.reverse := by
    have : [i, j] <+ openList u := by grind
    exact this.trans filter_sublist
  grind

section
variable (htw : Twice w) (hnc : NoCross w)
include htw hnc

/-- One direction of `label_eq_iff`, for a chord open at `m` but not at `m'`. -/
theorem label_ne_aux
    (hj : (w.take m).count j = 1) (hj' : (w.take m').count j ≠ 1) :
    (openList (w.take m)).head? ≠ (openList (w.take m')).head? := by
  intro heq
  have hjo := mem_openList.2 hj
  rcases hl : openList (w.take m) with _ | ⟨i, rest⟩
  · grind
  rw [hl] at heq
  rcases hl' : openList (w.take m') with _ | ⟨i'⟩
  · grind
  rw [hl', head?_cons, head?_cons, Option.some.injEq] at heq
  subst heq
  have hi' : (w.take m').count i = 1 := auto mem_openList.1
  have hsub := sublist_of_openList hl (show j ∈ rest by
      grind)
  have hi1 : (w.take m).count i = 1 := auto mem_openList.1
  rcases le_total m' m with hle | hle
  · -- `m' ≤ m`: `j` does not occur before `m'`, but `i` does, and `j` precedes `i`
    obtain ⟨z, hz⟩ : ∃ z, w.take m = w.take m' ++ z :=
      ⟨(w.drop m').take (m - m'), by rw [← List.take_add, Nat.add_sub_cancel' hle]⟩
    have hj0 : (w.take m').count j = 0 := by
      grind
    rw [hz, count_append, hi'] at hi1
    rw [hz] at hsub
    obtain ⟨l1, l2⟩ := List.sublist_append_iff.1 hsub
    rcases l1 with _ | ⟨a⟩
    all_goals grind
  · -- `m ≤ m'`: `j` closes between `m` and `m'`, `i` after `m'`: a crossing
    obtain ⟨z, hz⟩ : ∃ z, w.take m' = w.take m ++ z :=
      ⟨(w.drop m).take (m' - m), by rw [← List.take_add, Nat.add_sub_cancel' hle]⟩
    have hjz : j ∈ z := by
      grind
    have hiw := auto htw i
    have hw : w = w.take m ++ z ++ w.drop m' := by rw [← hz, take_append_drop]
    exact auto hnc j i _ (by rw [hw, append_assoc]; exact auto hsub.append)

/-- **Two gaps get the same label iff no chord separates them** (every chord is open at both or
at neither). -/
theorem label_eq_iff (m m' : ℕ) :
    label w m = label w m' ↔ ∀ i, ((w.take m).count i = 1 ↔ (w.take m').count i = 1) := by
  grind [label_eq, openList_eq_of_prefix, label_ne_aux]
