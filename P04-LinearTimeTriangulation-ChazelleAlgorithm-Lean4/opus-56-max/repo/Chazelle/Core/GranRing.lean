module

public import Chazelle.Auto
public import Chazelle.Core.GranNF

/-!
# WP-F, part 5: the ring of live cut positions

The granularity procedure keeps the cuts of the current submap as a doubly linked cyclic list of
positions of the sequence table (the positions whose start key is still a cut).  This file
proves the combinatorics of that list with cyclic betweenness on positions (`cyc a b i`, the
cyclic interval of `ℕ` read in `ℝ`):

* `RingOK Lv A nxt prv`: `nxt`/`prv` are the cyclic successor/predecessor among the live
  positions `Lv`;
* `ringOK_unlink`: deleting a live position (`nxt (prv d) := nxt d`, `prv (nxt d) := prv d`)
  keeps `RingOK` on the remaining positions, if at least two remain;
* `IsPredIn`/`IsSuccIn`: the neighbours of a dead position among live ones, `gap_of_pred_succ`:
  they bound a gap containing it;
* `sideInArc_mono_iff`: for strictly increasing keys, cyclic betweenness of positions is cyclic
  betweenness of keys.
-/

namespace Chazelle.Core.Gran

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

variable {a b b' a' m x : ℝ} {A i n p p' s s' j d : ℕ} {Lv Lv' Dd : ℕ → Prop}
  {nxt prv nxt' prv' : ℕ → ℕ}

/-- Cyclic betweenness of positions. -/
def cyc (a b i : ℕ) : Prop := sideInArc a b i

attribute [grind =] cyc

/-! ## Cyclic facts on reals -/

theorem cyc_end_eq (hb : a ≠ b) (hb' : a ≠ b') (h1 : ¬ sideInArc a b b')
    (h2 : ¬ sideInArc a b' b) : b = b' := by
  by_contra hne
  unfold sideInArc at *
  grind

theorem cyc_start_eq' (ha : a ≠ b) (ha' : a' ≠ b) (h1 : ¬ sideInArc a b a')
    (h2 : ¬ sideInArc a' b a) : a = a' := Chazelle.Core.cyc_start_eq ha ha' h1 h2

/-- For three distinct keys, `m` is between `a` and `b` or `b` is between `a` and `m`. -/
theorem cyc_three (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) :
    sideInArc a b m ∨ sideInArc a m b := by
  grind [sideInArc]

/-- Everything but `a` lies in `(a, m)`, is `m`, or lies in `(m, a)`. -/
theorem cyc_cover (ham : a ≠ m) (hx : x ≠ a) :
    sideInArc a m x ∨ x = m ∨ sideInArc m a x := by
  grind [sideInArc]

/-! ## Transfer along strictly increasing keys -/

/-- **Cyclic betweenness transfers along strictly increasing keys.** -/
theorem sideInArc_mono_iff {f : ℕ → ℝ}
    (hf : ∀ i i', i < i' → i' < A → f i < f i') {a b : ℕ} (ha : a < A) (hb : b < A)
    (hi : i < A) : sideInArc (f a) (f b) (f i) ↔ cyc a b i := by
  have key : ∀ x y, x < A → y < A → (f x < f y ↔ x < y) := by
    intro x y hx hy
    constructor
    · intro h
      by_contra h'
      rcases lt_or_eq_of_le (not_lt.1 h') with h'' | h''
      all_goals grind
    grind
  unfold cyc sideInArc
  simp only [Nat.cast_lt]
  grind

/-! ## The ring -/

/-- **The ring invariant**: for every live position `j < A`, `nxt j` is the next live position
cyclically and `prv j` the previous one. -/
def RingOK (Lv : ℕ → Prop) (A : ℕ) (nxt prv : ℕ → ℕ) : Prop :=
  ∀ j, j < A → Lv j →
    (nxt j < A ∧ Lv (nxt j) ∧ nxt j ≠ j ∧ ∀ i, i < A → Lv i → ¬ cyc j (nxt j) i) ∧
    (prv j < A ∧ Lv (prv j) ∧ prv j ≠ j ∧ ∀ i, i < A → Lv i → ¬ cyc (prv j) j i)

/-- `p` is the live predecessor of `n` (which need not be live). -/
def IsPredIn (Lv : ℕ → Prop) (A n p : ℕ) : Prop :=
  p < A ∧ Lv p ∧ p ≠ n ∧ ∀ i, i < A → Lv i → ¬ cyc p n i

/-- `s` is the live successor of `n`. -/
def IsSuccIn (Lv : ℕ → Prop) (A n s : ℕ) : Prop :=
  s < A ∧ Lv s ∧ s ≠ n ∧ ∀ i, i < A → Lv i → ¬ cyc n s i

theorem natCast_ne {a b : ℕ} (h : a ≠ b) : (a : ℝ) ≠ b := by exact_mod_cast h

/-- Predecessors are unique. -/
theorem pred_unique (h : IsPredIn Lv A n p)
    (h' : IsPredIn Lv A n p') : p = p' := by
  have := cyc_start_eq' (natCast_ne h.2.2.1) (natCast_ne h'.2.2.1)
    (h.2.2.2 p' h'.1 h'.2.1) (h'.2.2.2 p h.1 h.2.1)
  exact_mod_cast this

/-- Successors are unique. -/
theorem succ_unique (h : IsSuccIn Lv A n s)
    (h' : IsSuccIn Lv A n s') : s = s' := by
  have := cyc_end_eq (natCast_ne h.2.2.1.symm) (natCast_ne h'.2.2.1.symm)
    (h.2.2.2 s' h'.1 h'.2.1) (h'.2.2.2 s h.1 h.2.1)
  exact_mod_cast this

section
variable (h : RingOK Lv A nxt prv) (hj : j < A) (hL : Lv j)
include h hj hL

/-- In a ring, `nxt` and `prv` are the successor and predecessor. -/
theorem RingOK.succ : IsSuccIn Lv A j (nxt j) := by
  obtain ⟨⟨a⟩, -⟩ := h j hj hL; grind [IsSuccIn]

theorem RingOK.pred : IsPredIn Lv A j (prv j) := by
  obtain ⟨-, ⟨a⟩⟩ := h j hj hL; grind [IsPredIn]

end

section
variable (hnL : ¬ Lv n) (hp : IsPredIn Lv A n p)
include hnL hp

/-- **The neighbours of a position bound a gap containing it**: if `p` and `s` are the live
predecessor and successor of a non-live `n` and differ, then `n` lies strictly between them and
no live position does. -/
theorem gap_of_pred_succ
    (hs : IsSuccIn Lv A n s) (hps : p ≠ s) :
    cyc p s n ∧ ∀ i, i < A → Lv i → ¬ cyc p s i := by
  grind [sideInArc, natCast_ne, IsPredIn, IsSuccIn]

/-- If a non-live position has equal predecessor and successor, that is the only live
position. -/
theorem only_of_pred_eq_succ
    (hs : IsSuccIn Lv A n p) (hi : i < A) (hiL : Lv i) :
    i = p := by
  by_contra hip
  have hin : i ≠ n := by grind
  rcases cyc_cover (natCast_ne hp.2.2.1) (natCast_ne hip) with h | h | h
  · exact auto hp.2.2.2 i
  · exact hin (by exact_mod_cast h)
  · exact auto hs.2.2.2 i

end

/-- **Unlinking a live position** keeps the ring on the remaining live positions, provided its
two neighbours differ. -/
theorem ringOK_unlink (h : RingOK Lv A nxt prv)
 (hd : d < A) (hdL : Lv d) (hne : prv d ≠ nxt d) :
    RingOK (fun j => Lv j ∧ j ≠ d) A (Function.update nxt (prv d) (nxt d))
      (Function.update prv (nxt d) (prv d)) := by
  obtain ⟨hs, hp⟩ := h d hd hdL
  set p := prv d
  set s := nxt d
  -- the new neighbours of `p` and `s`
  have hsp : IsSuccIn (fun j => Lv j ∧ j ≠ d) A d s :=
    ⟨hs.1, by grind, hs.2.2.1, by grind⟩
  have hpp : IsPredIn (fun j => Lv j ∧ j ≠ d) A d p :=
    ⟨hp.1, by grind, hp.2.2.1, by grind⟩
  obtain ⟨hgap1⟩ := auto gap_of_pred_succ _ hpp hsp hne
  intro j hj ⟨hjL, hjd⟩
  constructor
  · by_cases hjp : j = p
    · grind
    · rw [Function.update_of_ne hjp]
      obtain ⟨a⟩ := (h j hj hjL).1
      have hnd : nxt j ≠ d := by
        intro hnd
        have h1 : IsPredIn Lv A d j := ⟨hj, hjL, hjd, by grind⟩
        grind [pred_unique, RingOK.pred]
      grind
  · by_cases hjs : j = s
    · grind
    · rw [Function.update_of_ne hjs]
      obtain ⟨a⟩ := (h j hj hjL).2
      have hpd : prv j ≠ d := by
        intro hpd
        have h1 : IsSuccIn Lv A d j := ⟨hj, hjL, hjd, by grind⟩
        grind [RingOK.succ, succ_unique]
      grind

/-- The ring on no live position. -/
theorem ringOK_empty (h : ∀ j, j < A → ¬ Lv j) (nxt prv : ℕ → ℕ) :
    RingOK Lv A nxt prv := fun j hj hL => by grind

/-- A ring is insensitive to the pointers at dead positions. -/
theorem RingOK.congr
    (h : RingOK Lv A nxt prv) (hL : ∀ j, j < A → (Lv' j ↔ Lv j))
    (hn : ∀ j, j < A → Lv j → nxt' j = nxt j) (hp : ∀ j, j < A → Lv j → prv' j = prv j) :
    RingOK Lv' A nxt' prv' := by
  grind [RingOK]

/-- No position lies strictly between `j` and `j + 1`. -/
theorem not_cyc_succ (j i : ℕ) : ¬ cyc j (j + 1) i := by
  unfold cyc sideInArc
  push_cast
  rw [ite_eq_left (by linarith)]
  rintro ⟨a, b⟩
  have h1 : j < i := by exact_mod_cast a
  have h3 : i < j + 1 := by exact_mod_cast (show i < ((j + 1 : ℕ) : ℝ) by grind)
  omega

/-- No position below `A` lies strictly (cyclically) between `A - 1` and `0`. -/
theorem not_cyc_wrap (hA : 1 ≤ A) (hi : i < A) : ¬ cyc (A - 1) 0 i := by
  unfold cyc sideInArc
  by_cases h : ((A - 1 : ℕ)) < ((0 : ℕ) : ℝ)
  · grind
  · rw [ite_eq_right h]
    rintro (a | b)
    · have : A - 1 < i := by exact_mod_cast a
      omega
    grind

/-- **The initial ring**: all positions `< A` live, `nxt i = i + 1 mod A`, `prv i = i - 1 mod A`
(for `A ≥ 2`). -/
theorem ringOK_full (hA : 2 ≤ A) :
    RingOK (fun _ => True) A (fun i => if i + 1 < A then i + 1 else 0)
      (fun i => if 0 < i then i - 1 else A - 1) := by
  intro j hj _
  simp only
  refine ⟨⟨by grind, trivial, by grind, fun i hi _ => ?_⟩,
    ⟨by grind, trivial, by grind, fun i hi _ => ?_⟩⟩
  · by_cases h : j + 1 < A
    · grind [not_cyc_succ]
    · rw [ite_eq_right h, show j = A - 1 by omega]; grind [not_cyc_wrap]
  · by_cases h : 0 < j
    · rw [ite_eq_left h]
      have := not_cyc_succ (j - 1) i
      grind
    grind [not_cyc_wrap]

section
variable (h : RingOK Lv A nxt prv)
include h

/-- **The live predecessor after deleting at most two positions** `n` and `m` (the predecessor of
`n`, skipping `prv n` if it is deleted too), provided a live position remains. -/
theorem pred_skip
    [DecidablePred Dd] {m : ℕ} (hn : n < A) (hnL : Lv n) (hDn : Dd n)
    (hD : ∀ j, Dd j → j = n ∨ j = m) (hex : ∃ i, i < A ∧ Lv i ∧ ¬ Dd i) :
    IsPredIn (fun j => Lv j ∧ ¬ Dd j) A n (if Dd (prv n) then prv (prv n) else prv n) := by
  have hp := h.pred hn hnL
  set p := prv n
  by_cases hDp : Dd p
  · rw [ite_eq_left hDp]
    have hpp := h.pred hp.1 hp.2.1
    set pp := prv p
    obtain ⟨i, hi, hiL, hiD⟩ := hex
    have hip : i ≠ p := by grind
    have hppn : pp ≠ n := by
      intro e
      rcases cyc_cover (natCast_ne hp.2.2.1.symm) (natCast_ne (show i ≠ n by grind)) with h1 | h1 | h1
      · rw [← e] at h1; exact auto hpp.2.2.2 i
      · exact hip (by exact_mod_cast h1)
      · exact auto hp.2.2.2 i
    refine ⟨hpp.1, ⟨hpp.2.1, by
        intro hd
        rcases hD pp hd with e | e
        · omega
        · exact hpp.2.2.1 (e.trans ((hD p hDp).resolve_left hp.2.2.1).symm)⟩, hppn, fun j hj hjL h1 => ?_⟩
    rcases sideInArc_split h1 (show cyc pp n p by
        rcases cyc_three (natCast_ne hppn) (natCast_ne hpp.2.2.1) (natCast_ne hp.2.2.1.symm)
          with h1 | h1
        · grind
        · exact absurd h1 (hpp.2.2.2 n hn hnL)) with h2 | h2 | h2
    · exact hpp.2.2.2 j hj hjL.1 h2
    · have : j = p := by exact_mod_cast h2
      grind
    · exact hp.2.2.2 j hj hjL.1 h2
  grind [IsPredIn]

/-- **The live successor after deleting at most two positions.** -/
theorem succ_skip
    [DecidablePred Dd] {m : ℕ} (hn : n < A) (hnL : Lv n) (hDn : Dd n)
    (hD : ∀ j, Dd j → j = n ∨ j = m) (hex : ∃ i, i < A ∧ Lv i ∧ ¬ Dd i) :
    IsSuccIn (fun j => Lv j ∧ ¬ Dd j) A n (if Dd (nxt n) then nxt (nxt n) else nxt n) := by
  have hs := h.succ hn hnL
  set s := nxt n
  by_cases hDs : Dd s
  · rw [ite_eq_left hDs]
    have hss := h.succ hs.1 hs.2.1
    set ss := nxt s
    obtain ⟨i, hi, hiL, hiD⟩ := hex
    have his : i ≠ s := by grind
    have hssn : ss ≠ n := by
      intro e
      rcases cyc_cover (natCast_ne hs.2.2.1.symm) (natCast_ne (show i ≠ n by grind)) with h1 | h1 | h1
      · exact auto hs.2.2.2 i
      · exact his (by exact_mod_cast h1)
      · rw [← e] at h1; exact auto hss.2.2.2 i
    refine ⟨hss.1, ⟨hss.2.1, by
        intro hd
        rcases hD ss hd with e | e
        · omega
        · exact hss.2.2.1 (e.trans ((hD s hDs).resolve_left hs.2.2.1).symm)⟩, hssn, fun j hj hjL h1 => ?_⟩
    rcases sideInArc_split h1 (show cyc n ss s by
        rcases cyc_three (natCast_ne hssn.symm) (natCast_ne hs.2.2.1.symm)
          (natCast_ne hss.2.2.1) with h1 | h1
        · grind
        · -- `ss` lies between `n` and `s`, impossible
          exact absurd h1 (hs.2.2.2 ss hss.1 hss.2.1)) with h2 | h2 | h2
    · exact hs.2.2.2 j hj hjL.1 h2
    · have : j = s := by exact_mod_cast h2
      grind
    · exact hss.2.2.2 j hj hjL.1 h2
  grind [IsSuccIn]
