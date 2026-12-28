module

public import Chazelle.Auto
public import Chazelle.Core.WalkKey

/-!
# Double identification: the mathematics (WP-C, target 2)

The procedure of `NFLocate` binary-searches the arc-sequence table of a valid normal form `N`
(arcs sorted by the key of their start) for the query key `q = key x`, with the predicate
`WalkKey.KeyPred` ("the start lies before `x`"), and answers the arc at the last position where
the predicate holds, or the last arc of the table if it holds nowhere (the arc wrapping around
the walk).  This file proves that this arc is a correct answer (`locate_pick`):

* if `q` is not a cut, the open key interval of the arc contains `q` (or the submap is empty);
* if `q` is a cut, the arc starts or ends at `q`.

The argument: (1) no start key of an arc lies strictly between the start `a` of the chosen arc
and `q` (cyclically; `pick_gap`); (2) if the arc `(a, b)` neither contains `q` nor ends at `q`,
its end `b` lies strictly between `a` and `q` (`sideInArc_swap`); `b` is a cut, and every cut
starts an arc, contradicting (1).

"Every cut starts an arc" (and "every submap has an arc") is a geometric fact about good models
that no specification states yet: it is recorded here as the WP-B obligation `ArcCoverSpec`.
-/

namespace Chazelle.Core.NFLoc

open Chazelle.Chain (sideInArc)

@[expose] public section

variable {i j i' t : ℕ} {a b q : ℝ} {M : Model} {Q : Polygon} {N : NF} {x s : WPos}

/-- `getD` in range is indexing. -/
theorem getD_of_lt {α : Type*} {l : List α} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  grind

/-- **Cyclic order**: if `q` is not strictly inside the cyclic interval `(a, b)` and the three
keys are distinct, then `b` is strictly inside `(a, q)`. -/
theorem sideInArc_swap (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (h : ¬ sideInArc a b q) : sideInArc a q b := by
  grind [sideInArc]

section
variable (h : M.IsNF Q N)
include h

/-- The unpacked validity of a normal form: its region correspondence and arc records. -/
theorem isNF_arcs :
    ∃ reg, RegionCorr M Q N reg ∧ ArcsOK M Q N reg ∧ SeqOK M Q N :=
  by grind [Core.Model.IsNF]

/-- In a valid normal form, **every arc of every region is listed**. -/
theorem listed_of_isArc {U : Set Point}
    (hU : U ∈ M.regions (N.F M Q)) (hab : M.IsArc (N.F M Q) U a b) :
    ∃ j, j < N.arcs.length ∧ M.key Q (N.arc j).s = a ∧ M.key Q (N.arc j).e = b := by
  grind [RegionCorr, isNF_arcs, ArcsOK]

/-- In a valid normal form, **every listed arc is an arc** of the submap. -/
theorem isArc_of_listed
    (hj : j < N.arcs.length) :
    ∃ U, M.IsArc (N.F M Q) U (M.key Q (N.arc j).s) (M.key Q (N.arc j).e) := by
  grind [isNF_arcs, ArcsOK]

end

set_option hygiene false

local macro "obtain_hS" : tactic => `(tactic| (
    obtain ⟨-, -, -, hS⟩ := isNF_arcs h))

section
variable (h : M.IsNF Q N)
include h

/-- The arc-sequence table is a permutation of the arc indices. -/
theorem seq_length :
    N.seq.length = N.arcs.length := by
  obtain_hS
  rw [hS.1.length_eq, List.length_range]

/-- Entries of the arc-sequence table are arc indices. -/
theorem seq_lt
    (hi : i < N.arcs.length) : N.seq.getD i 0 < N.arcs.length := by
  obtain_hS
  have hl := seq_length h
  rwd [getD_of_lt]
  have hm : N.seq[i]'(by omega) ∈ List.range N.arcs.length := hS.1.subset (List.getElem_mem _)
  grind

/-- Every arc index occurs in the arc-sequence table. -/
theorem seq_surj
    (hj : j < N.arcs.length) : ∃ i, i < N.arcs.length ∧ N.seq.getD i 0 = j := by
  obtain_hS
  have hl := seq_length h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem.1 (hS.1.symm.subset (List.mem_range.2 hj))
  exact ⟨i, by grind⟩

/-- **The table is sorted** by start keys. -/
theorem seq_sorted (hii : i ≤ i')
    (hi' : i' < N.arcs.length) :
    M.key Q (N.arc (N.seq.getD i 0)).s ≤ M.key Q (N.arc (N.seq.getD i' 0)).s := by
  obtain_hS
  have hl := seq_length h
  rcases lt_or_eq_of_le hii with hlt | rfl
  · rwd [getD_of_lt, getD_of_lt]
    exact auto List.pairwise_iff_getElem.1 hS.2 i i'
  grind

end

/-- `KeyPred` bounds the key from above, its negation from below. -/
theorem keyPred_le (h : WalkKey.KeyPred M Q x s) :
    M.key Q s ≤ M.key Q x := by
  unfold WalkKey.KeyPred at h
  grind

theorem le_of_not_keyPred
    (h : ¬ WalkKey.KeyPred M Q x s) : M.key Q x ≤ M.key Q s := by
  unfold WalkKey.KeyPred at h
  grind

/-- **The gap property of the chosen position** `p* = t - 1` (or the last position if `t = 0`)
of the partition point `t`: the start `a` of its arc is the query key, or no start key lies in
the open cyclic interval from `a` to the query key. -/
theorem pick_gap (h : M.IsNF Q N) (x : WPos)
    (hA : 0 < N.arcs.length) (ht : t ≤ N.arcs.length)
    (hpre : ∀ i, i < t → WalkKey.KeyPred M Q x (N.arc (N.seq.getD i 0)).s)
    (hpost : t < N.arcs.length → ¬ WalkKey.KeyPred M Q x (N.arc (N.seq.getD t 0)).s) :
    M.key Q (N.arc (N.seq.getD (if 0 < t then t - 1 else N.arcs.length - 1) 0)).s =
        M.key Q x ∨
      ∀ j, j < N.arcs.length → ¬ sideInArc
        (M.key Q (N.arc (N.seq.getD (if 0 < t then t - 1 else N.arcs.length - 1) 0)).s)
        (M.key Q x) (M.key Q (N.arc j).s) := by
  set q := M.key Q x
  by_cases h0 : 0 < t
  · rw [ite_eq_left h0]
    set a := M.key Q (N.arc (N.seq.getD (t - 1) 0)).s
    have haq : a ≤ q := auto keyPred_le
    rcases eq_or_lt_of_le haq with he | hlt
    · grind
    right
    intro j hj hin
    unfold sideInArc at hin
    rw [ite_eq_left hlt] at hin
    obtain ⟨i, hi, rfl⟩ := seq_surj h hj
    by_cases hit : i < t
    · have := auto seq_sorted h (show i ≤ t - 1 by omega)
      linarith [hin.1]
    · have hk := le_of_not_keyPred (hpost (by omega))
      have := seq_sorted h (show t ≤ i by omega) hi
      grind
  · rw [ite_eq_right h0]
    have ht0 : t = 0 := by omega
    subst ht0
    set a := M.key Q (N.arc (N.seq.getD (N.arcs.length - 1) 0)).s
    have hall : ∀ i, i < N.arcs.length → q ≤ M.key Q (N.arc (N.seq.getD i 0)).s := fun i hi =>
      (le_of_not_keyPred (hpost hA)).trans (seq_sorted h (Nat.zero_le i) hi)
    rcases eq_or_lt_of_le (show q ≤ a by grind) with he | hlt
    · grind
    right
    intro j hj hin
    unfold sideInArc at hin
    rw [ite_eq_right (not_lt.2 hlt.le)] at hin
    obtain ⟨i, hi, rfl⟩ := seq_surj h hj
    have h1 := hall i hi
    have h2 := auto seq_sorted h (show i ≤ N.arcs.length - 1 by omega)
    rcases hin with hin | hin <;> linarith

/-- **Correctness of the pick** (the post of `LocateSpec` for the model and normal form of the
precondition), from the partition point `t` of the search. -/
theorem locate_pick (hcov : ∀ y : ℝ, M.IsCut (N.F M Q) y →
      ∃ U ∈ M.regions (N.F M Q), ∃ b : ℝ, M.IsArc (N.F M Q) U y b)
    (h : M.IsNF Q N) (x : WPos) (hA : 0 < N.arcs.length) (ht : t ≤ N.arcs.length)
    (hpre : ∀ i, i < t → WalkKey.KeyPred M Q x (N.arc (N.seq.getD i 0)).s)
    (hpost : t < N.arcs.length → ¬ WalkKey.KeyPred M Q x (N.arc (N.seq.getD t 0)).s) :
    let j := N.seq.getD (if 0 < t then t - 1 else N.arcs.length - 1) 0
    j < N.arcs.length ∧
      (¬ M.IsCut (N.F M Q) (M.key Q x) →
        N.F M Q = ∅ ∨ sideInArc (M.key Q (N.arc j).s) (M.key Q (N.arc j).e) (M.key Q x)) ∧
      (M.IsCut (N.F M Q) (M.key Q x) →
        M.key Q (N.arc j).s = M.key Q x ∨ M.key Q (N.arc j).e = M.key Q x) := by
  intro j
  have hj : j < N.arcs.length := seq_lt h (by grind)
  refine ⟨hj, ?_⟩
  have hgap := pick_gap h x hA ht hpre hpost
  obtain ⟨U, hU⟩ := isArc_of_listed h hj
  set a := M.key Q (N.arc j).s
  set b := M.key Q (N.arc j).e
  set q := M.key Q x
  by_cases hF : N.F M Q = ∅
  · grind [Model.IsCut]
  -- the chosen arc is a genuine arc between two distinct cuts
  obtain ⟨-, -, -, -, hends, hno, -⟩ := hU
  obtain ⟨hca, hcb, hab⟩ : M.IsCut (N.F M Q) a ∧ M.IsCut (N.F M Q) b ∧ a ≠ b := by
    grind
  -- the key claim
  have claim : sideInArc a b q ∨ b = q ∨ a = q := by
    by_cases haq : a = q
    · grind
    by_contra hcon
    rw [not_or, not_or] at hcon
    have hin := sideInArc_swap hab haq hcon.2.1 hcon.1
    grind [listed_of_isArc]
  grind
