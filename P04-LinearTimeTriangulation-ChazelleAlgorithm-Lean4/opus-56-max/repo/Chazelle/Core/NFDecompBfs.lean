module

public import Chazelle.Auto
public import Chazelle.Core.NFDecompFinal2
public import Chazelle.Core.NFDecompTree

/-!
# Tree decomposition (WP-C), part 10: the breadth-first search

The search from region `0` over the record tree (chord `i` joins `up i` and `dn i`; `lst r` is
the exit-chord list of region `r`), as functions mirroring the RAM loops: `bstep` scans one chord
of the current region, `bouter` dequeues one region and scans its list.  `BInv` is the loop
invariant; when the queue is empty (`head = tail`) the search establishes `Rooted` together with
the child endpoint of every chord (`chOf`) and the side bit (`isdn`) (`bfs_rooted`).
-/

namespace Chazelle.Core.Dec

@[expose] public section

open Relation Finset

variable {h i : ℕ}

/-- The state of the search. -/
structure BS where
  /-- Visited regions (`1`). -/
  vis : ℕ → ℕ
  /-- The queue (the search order). -/
  ord : ℕ → ℕ
  /-- Parent regions. -/
  prg : ℕ → ℕ
  /-- Parent chords. -/
  pch : ℕ → ℕ
  /-- `1` iff the region is the `dn` endpoint of its parent chord. -/
  isdn : ℕ → ℕ
  /-- The child endpoint of each chord. -/
  chOf : ℕ → ℕ
  /-- The tail of the queue. -/
  tl : ℕ

/-- Scan chord `i` from region `r`: discover its other endpoint if it is new. -/
def bstep (up dn : ℕ → ℕ) (r : ℕ) (st : BS) (i : ℕ) : BS :=
  if st.vis (if up i = r then dn i else up i) = 1 then st
  else
    { vis := Function.update st.vis (if up i = r then dn i else up i) 1
      ord := Function.update st.ord st.tl (if up i = r then dn i else up i)
      prg := Function.update st.prg (if up i = r then dn i else up i) r
      pch := Function.update st.pch (if up i = r then dn i else up i) i
      isdn := Function.update st.isdn (if up i = r then dn i else up i) (if up i = r then 1 else 0)
      chOf := Function.update st.chOf i (if up i = r then dn i else up i)
      tl := st.tl + 1 }

/-- Dequeue the region at the head `q` and scan its exit chords. -/
def bouter (up dn : ℕ → ℕ) (lst : ℕ → List ℕ) (st : BS) (q : ℕ) : BS :=
  (lst (st.ord q)).foldl (bstep up dn (st.ord q)) st

/-- The facts on a discovered (non-root) region. -/
def Disc (K : ℕ) (up dn : ℕ → ℕ) (st : BS) (q : ℕ) : Prop :=
  st.ord q ≠ 0 ∧ st.pch (st.ord q) < K ∧ (∃ q', q' < q ∧ st.prg (st.ord q) = st.ord q') ∧
    ((up (st.pch (st.ord q)) = st.prg (st.ord q) ∧ dn (st.pch (st.ord q)) = st.ord q) ∨
      (up (st.pch (st.ord q)) = st.ord q ∧ dn (st.pch (st.ord q)) = st.prg (st.ord q))) ∧
    (st.isdn (st.ord q) = 1 ↔ dn (st.pch (st.ord q)) = st.ord q) ∧
    st.chOf (st.pch (st.ord q)) = st.ord q

/-- **The search invariant** with head `h`; `done` lists the chords already scanned from the
region at the head. -/
structure BInv (R K : ℕ) (up dn : ℕ → ℕ) (lst : ℕ → List ℕ) (h : ℕ) (done : List ℕ) (st : BS) :
    Prop where
  tl_pos : 1 ≤ st.tl
  tl_le : st.tl ≤ R
  h_lt : h < st.tl ∨ (h = st.tl ∧ done = [])
  ord_lt : ∀ q, q < st.tl → st.ord q < R ∧ st.vis (st.ord q) = 1
  ord_inj : ∀ q q', q < st.tl → q' < st.tl → st.ord q = st.ord q' → q = q'
  vis_ord : ∀ r, r < R → st.vis r = 1 → ∃ q, q < st.tl ∧ st.ord q = r
  root : st.ord 0 = 0
  disc : ∀ q, 0 < q → q < st.tl → Disc K up dn st q
  closed : ∀ q, q < h → ∀ i ∈ lst (st.ord q), st.vis (up i) = 1 ∧ st.vis (dn i) = 1
  closed_cur : ∀ i ∈ done, st.vis (up i) = 1 ∧ st.vis (dn i) = 1

section bfs

variable {R K : ℕ} {up dn : ℕ → ℕ} {lst : ℕ → List ℕ}
variable (hends : ∀ i, i < K → up i < R ∧ dn i < R ∧ up i ≠ dn i)
variable (hlists : ∀ r, r < R → ∀ i, i ∈ lst r ↔ i < K ∧ (up i = r ∨ dn i = r))
include hends hlists

/-- The invariant at the start, for any state with only the root visited and queued. -/
theorem binv_start (hR : 1 ≤ R) {st : BS} (hv : ∀ r, r < R → st.vis r = if r = 0 then 1 else 0)
    (ho : st.ord 0 = 0) (ht : st.tl = 1) : BInv R K up dn lst 0 [] st where
  tl_pos := by omega
  tl_le := by omega
  h_lt := by omega
  ord_lt q hq := by
    grind
  ord_inj q q' hq hq' _ := by omega
  vis_ord r hr hvr := by
    grind
  root := ho
  disc q hq hq' := by omega
  closed q hq := by omega
  closed_cur i hi := by grind

/-- One scan step preserves the invariant (the scanned chord is added to `done`). -/
theorem bstep_inv {done : List ℕ} {st : BS} (hI : BInv R K up dn lst h done st)
    (hh : h < st.tl) (hi : i ∈ lst (st.ord h)) :
    BInv R K up dn lst h (i :: done) (bstep up dn (st.ord h) st i) := by
  obtain ⟨hrR, hrv⟩ := hI.ord_lt h hh
  set r := st.ord h with hrdef
  obtain ⟨hiK, hir⟩ := (hlists r hrR i).1 hi
  obtain ⟨hu⟩ := hends i hiK
  set s := (if up i = r then dn i else up i) with hsdef
  have hpair : (up i = r ∧ dn i = s) ∨ (up i = s ∧ dn i = r) := by
    grind
  unfold bstep
  rw [← hsdef]
  by_cases hvs : st.vis s = 1
  · rw [ite_eq_left hvs]
    refine { hI with h_lt := Or.inl hh, closed_cur := ?_ }
    grind [BInv.closed_cur]
  · rw [ite_eq_right hvs]
    -- `s` is new
    have hsnew : ∀ q, q < st.tl → st.ord q ≠ s := fun q hq e => hvs (e ▸ (hI.ord_lt q hq).2)
    have hs0 : s ≠ 0 := fun e => hsnew 0 hI.tl_pos (hI.root.trans e.symm)
    have htlR : st.tl < R := by
      -- the queue holds `tl` distinct regions other than `s`
      have hc := Finset.card_le_card (show ((range st.tl).image st.ord) ⊆ (range R).erase s by
          grind [BInv.ord_lt])
      rw [Finset.card_image_of_injOn fun a ha b hb e => hI.ord_inj a b
        (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e, Finset.card_range,
        Finset.card_erase_of_mem (auto Finset.mem_range.2), Finset.card_range] at hc
      omega
    -- the chord `i` is no parent chord yet
    have hord_old : ∀ q, q < st.tl → Function.update st.ord st.tl s q = st.ord q :=
      by grind
    constructor
    · grind
    · grind
    · grind
    · intro q hq
      dsimp only at hq ⊢
      by_cases hqt : q = st.tl
      · grind
      · have hq' : q < st.tl := by omega
        rw [hord_old q hq']
        refine ⟨(hI.ord_lt q hq').1, ?_⟩
        rw [Function.update_of_ne (hsnew q hq')]
        exact (hI.ord_lt q hq').2
    · grind [BInv.ord_inj]
    · intro v hv hvv
      dsimp only at hvv ⊢
      by_cases hvs' : v = s
      · exact ⟨st.tl, by grind⟩
      grind [BInv.vis_ord]
    · grind [BInv.root]
    · intro q hq0 hq
      by_cases hqt : q = st.tl
      · grind [Disc]
      · obtain ⟨d1, d2, ⟨q'⟩, d4⟩ := auto hI.disc q
        grind [Disc]
    all_goals grind [BInv.closed_cur, BInv.closed]

/-- A scan never changes the queue up to the old tail, nor the tail downwards. -/
theorem bstep_mono (r : ℕ) (st : BS) (i : ℕ) :
    st.tl ≤ (bstep up dn r st i).tl ∧
      ∀ q, q < st.tl → (bstep up dn r st i).ord q = st.ord q := by
  unfold bstep
  by_cases hv : st.vis (if up i = r then dn i else up i) = 1
  · grind
  · rw [ite_eq_right hv]
    grind

theorem fold_mono (r : ℕ) (l : List ℕ) (st : BS) :
    st.tl ≤ (l.foldl (bstep up dn r) st).tl ∧
      ∀ q, q < st.tl → (l.foldl (bstep up dn r) st).ord q = st.ord q := by
  induction l generalizing st with
  | nil => grind
  | cons i l ih =>
    rw [List.foldl_cons]
    obtain ⟨a1⟩ := bstep_mono hends hlists r st i
    grind

/-- Scanning a prefix of the list of the head region. -/
theorem fold_inv {st : BS} (hh : h < st.tl) :
    ∀ (l done : List ℕ), (∀ i ∈ l, i ∈ lst (st.ord h)) → BInv R K up dn lst h done st →
      BInv R K up dn lst h (l.reverse ++ done) (l.foldl (bstep up dn (st.ord h)) st) := by
  intro l
  induction l generalizing st with
  | nil => grind
  | cons i l ih =>
    intro done hl hI
    rw [List.foldl_cons]
    have h1 := bstep_inv hends hlists hI hh (hl i (List.mem_cons_self))
    obtain ⟨m1⟩ := bstep_mono hends hlists (st.ord h) st i
    grind

/-- **Dequeuing one region** preserves the invariant (with the next head). -/
theorem bouter_inv {st : BS} (hI : BInv R K up dn lst h [] st) (hh : h < st.tl) :
    BInv R K up dn lst (h + 1) [] (bouter up dn lst st h) := by
  have hI' := auto fold_inv hends hlists hh (lst (st.ord h)) []
  rw [List.append_nil] at hI'
  obtain ⟨m1, m2⟩ := fold_mono hends hlists (st.ord h) (lst (st.ord h)) st
  unfold bouter
  set st' := (lst (st.ord h)).foldl (bstep up dn (st.ord h)) st with hst'
  have hord := m2 h hh
  refine { hI' with h_lt := ?_, closed := ?_, closed_cur := (by grind) }
  · grind
  · intro q hq i hi
    by_cases e : q = h
    · subst e
      rw [hord] at hi
      exact hI'.closed_cur i (List.mem_reverse.2 hi)
    · exact auto hI'.closed q _ i

variable (hcount : R = K + 1)
variable (hconn : ∀ r, r < R → ReflTransGen (fun a b => ∃ i, i < K ∧
    (up i = a ∧ dn i = b ∨ up i = b ∧ dn i = a)) 0 r)
include hcount hconn

set_option hygiene false

local macro "obtain_q_2" : tactic => `(tactic| (
    obtain ⟨q, hq⟩ := auto hI.vis_ord b _ (auto ih)
    have hmem : i ∈ lst (st.ord q) := by
      grind
    grind [BInv.closed]))

/-- **The end of the search**: with the queue exhausted, every region is queued. -/
theorem bfs_all {st : BS} (hI : BInv R K up dn lst st.tl [] st) : st.tl = R := by
  -- every region is visited
  have hvis : ∀ r, r < R → st.vis r = 1 := by
    intro r hr
    have := hconn r hr
    induction this with
    | refl => have := hI.ord_lt 0 hI.tl_pos; grind [BInv.root]
    | tail hab hbc ih =>
      rename_i b c
      obtain ⟨i, hi, hh⟩ := hbc
      obtain ⟨hu, hd, -⟩ := hends i hi
      obtain_q_2
  -- so the queue holds all regions
  have hc := Finset.card_le_card (show range R ⊆ (range st.tl).image st.ord by
      grind [BInv.vis_ord])
  rw [Finset.card_range, Finset.card_image_of_injOn fun a ha b hb e => hI.ord_inj a b
    (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e, Finset.card_range] at hc
  have := hI.tl_le
  omega

/-- With the queue exhausted, every region is in the queue. -/
theorem bfs_cover {st : BS} (hI : BInv R K up dn lst st.tl [] st) :
    ∀ r, r < R → ∃ q, q < st.tl ∧ st.ord q = r := by
  have hvis : ∀ r, r < R → st.vis r = 1 := by
    intro r hr
    have := hconn r hr
    induction this with
    | refl => have := hI.ord_lt 0 hI.tl_pos; grind [BInv.root]
    | tail hab hbc ih =>
      rename_i b c
      obtain ⟨i, hi⟩ := hbc
      obtain_q_2
  grind [BInv.vis_ord]

open Classical in
/-- The position of a region in the search order. -/
noncomputable def bpos (st : BS) (r : ℕ) : ℕ :=
  if h : ∃ q, q < st.tl ∧ st.ord q = r then Nat.find h else 0

/-- **The search establishes the rooted tree**, the child endpoints and the side bits. -/
theorem bfs_rooted {st : BS} (hI : BInv R K up dn lst st.tl [] st) :
    Rooted R K up dn st.ord (bpos st) st.prg st.pch ∧
      (∀ e, e < K → st.chOf e < R ∧ st.chOf e ≠ 0 ∧ st.pch (st.chOf e) = e) ∧
      (∀ s, s < R → s ≠ 0 → (st.isdn s = 1 ↔ dn (st.pch s) = s)) := by
  classical
  have htl := auto bfs_all
  have hcov := bfs_cover hends hlists hcount hconn hI
  -- positions
  have hposs : ∀ r, r < R → bpos st r < st.tl ∧ st.ord (bpos st r) = r := by
    grind [bpos]
  have hpos_ord : ∀ q, q < R → bpos st (st.ord q) = q := by
    grind [BInv.ord_lt, BInv.ord_inj]
  -- a non-root region and its discovery facts
  have hdisc : ∀ s, s < R → s ≠ 0 → Disc K up dn st (bpos st s) := by
    intro s hs hs0
    obtain ⟨p1, p2⟩ := hposs s hs
    exact hI.disc _ (by grind [BInv.root]) p1
  have hprg : ∀ s, s < R → s ≠ 0 → st.prg s < R ∧ bpos st (st.prg s) < bpos st s := by
    intro s hs hs0
    obtain ⟨-, -, ⟨q'⟩, -⟩ := hdisc s hs hs0
    grind [BInv.ord_lt]
  have hdisc' : ∀ s, s < R → s ≠ 0 → st.pch s < K ∧
      ((up (st.pch s) = st.prg s ∧ dn (st.pch s) = s) ∨ (up (st.pch s) = s ∧ dn (st.pch s) = st.prg s)) ∧
      (st.isdn s = 1 ↔ dn (st.pch s) = s) ∧ st.chOf (st.pch s) = s := by
    intro s hs hs0
    obtain ⟨-, d2, -, d4, d5, d6⟩ := hdisc s hs hs0
    rw [(hposs s hs).2] at d2 d4 d5 d6
    omega
  -- parent chords are injective
  have hsurj : ∀ i, i < K → ∃ s, s < R ∧ s ≠ 0 ∧ st.pch s = i := by
    have himg : ((range R).erase 0).image st.pch = range K := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨s, hs, rfl⟩ := hi
        grind
      · rw [Finset.card_image_of_injOn, auto Finset.card_erase_of_mem,
          Finset.card_range, Finset.card_range]
        · omega
        · intro a ha b hb e
          grind
    intro i hi
    have : i ∈ ((range R).erase 0).image st.pch := by grind
    rw [Finset.mem_image] at this
    obtain ⟨s⟩ := this
    grind
  refine ⟨⟨hcount, fun q hq => (auto hI.ord_lt q).1, by grind, by grind, hpos_ord, hI.root,
      by grind, by grind,
      by grind, fun s hs h0 => (hdisc' s hs h0).2.1, hsurj,
      by grind⟩, ?_, by grind⟩
  intro e he
  obtain ⟨s, hs, h0, rfl⟩ := hsurj e he
  grind
