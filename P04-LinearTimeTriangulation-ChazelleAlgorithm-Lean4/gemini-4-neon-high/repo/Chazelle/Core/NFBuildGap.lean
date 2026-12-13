module

public import Chazelle.Core.NFBuildSort

/-!
# WP-C (BuildNF): gaps of a sorted event list

Abstract list facts used to read the stack pass over the sorted events as a statement about keys:

* `take_cntBelow`: in an event list sorted by `EvLe`, the events with key below `x` (no event
  key equal to `x`) form a prefix, of length `cntBelow S x`;
* `count_two`: the number of occurrences of a chord index in the chord word of a duplicate-free
  sublist, when the chord has exactly two events;
* `mem_split_of_ne`, `evLe_of_mem_left`, `evLe_of_mem_right`: an event list split at an event.
-/

namespace Chazelle.Core.BuildSort

@[expose] public section

open List

/-- The number of events with key below `x`. -/
noncomputable def cntBelow (S : List Ev) (x : ℝ) : ℕ := S.countP (fun e => decide (e.2.1 < x))

/-- The order of events refines the order of keys. -/
theorem key_le_of_evLe {n : ℝ} {e f : Ev} (h : EvLe n e f) : e.2.1 ≤ f.2.1 := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

/-- **The events below a key form a prefix** of a sorted event list. -/
theorem take_cntBelow {n : ℝ} {S : List Ev} (hs : S.Pairwise (EvLe n)) {x : ℝ}
    (hx : ∀ e ∈ S, e.2.1 ≠ x) : S.take (cntBelow S x) = S.filter (fun e => decide (e.2.1 < x)) := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    rw [pairwise_cons] at hs
    have ih' := ih hs.2 (fun f hf => hx f (mem_cons_of_mem e hf))
    unfold cntBelow at ih' ⊢
    rw [countP_cons, filter_cons]
    by_cases he : e.2.1 < x
    · simp_all
    · have hgt : x < e.2.1 := lt_of_le_of_ne (not_lt.1 he) (Ne.symm (hx e mem_cons_self))
      have hall : ∀ f ∈ S, ¬ f.2.1 < x := fun f hf h =>
        absurd (h.trans_le' (key_le_of_evLe (hs.1 f hf))) (by linarith)
      have h0 : S.countP (fun e => decide (e.2.1 < x)) = 0 := by grind
      have h1 : S.filter (fun e => decide (e.2.1 < x)) = [] := by grind
      grind

/-- The chord word of the events below a key. -/
theorem take_map_cntBelow {n : ℝ} {S : List Ev} (hs : S.Pairwise (EvLe n)) {x : ℝ}
    (hx : ∀ e ∈ S, e.2.1 ≠ x) :
    (S.map Prod.fst).take (cntBelow S x) = (S.filter (fun e => decide (e.2.1 < x))).map Prod.fst := by
  rw [← map_take, take_cntBelow hs hx]

/-- **Occurrences of a chord with two events** in the chord word of a duplicate-free list. -/
theorem count_two {l : List Ev} (hnd : l.Nodup) {j : ℕ} {a b : Ev} (hab : a ≠ b) (ha : a.1 = j)
    (hb : b.1 = j) (hsub : ∀ f ∈ l, f.1 = j → f = a ∨ f = b) :
    (l.map Prod.fst).count j = (if a ∈ l then 1 else 0) + (if b ∈ l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [nodup_cons] at hnd
    have ih' := ih hnd.2 (fun g hg => hsub g (mem_cons_of_mem f hg))
    rw [map_cons, count_cons, ih']
    by_cases hf : f.1 = j
    · rcases hsub f mem_cons_self hf with rfl | rfl
      · grind
      · simp_all
    · have hfa : f ≠ a := fun h => hf (h ▸ ha)
      grind

/-- In a list split at `e`, the events on the left are `EvLe`-below `e`. -/
theorem evLe_of_mem_left {n : ℝ} {u v : List Ev} {e f : Ev}
    (hs : (u ++ e :: v).Pairwise (EvLe n)) (hf : f ∈ u) : EvLe n f e := by grind

/-- In a list split at `e`, the events on the right are `EvLe`-above `e`. -/
theorem evLe_of_mem_right {n : ℝ} {u v : List Ev} {e f : Ev}
    (hs : (u ++ e :: v).Pairwise (EvLe n)) (hf : f ∈ v) : EvLe n e f := by
  rw [pairwise_append, pairwise_cons] at hs
  exact hs.2.1.1 f hf

/-- An event of a list split at `e`, other than `e`, is on the left or on the right. -/
theorem mem_split_of_ne {u v : List Ev} {e f : Ev} (hf : f ∈ u ++ e :: v) (hne : f ≠ e) :
    f ∈ u ∨ f ∈ v := by simp_all

end

end Chazelle.Core.BuildSort
