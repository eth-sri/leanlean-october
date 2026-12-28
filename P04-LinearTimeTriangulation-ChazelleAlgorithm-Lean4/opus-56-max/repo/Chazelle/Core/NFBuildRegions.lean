module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildOrder
public import Chazelle.Core.NFBuildGap
public import Chazelle.Core.NFBuildGeom

/-!
# WP-C (BuildNF): the regions of a submap are the labels of the stack pass

Let `L` be a valid chord list (`ChordTriplesOK`) of a walk-axiom model, and `S` an ordering of
its attachment events (`BuildOrder.events`) sorted by `BuildSort.EvLe` (key, then the tie rule);
`w = S.map fst` is its chord word, a parenthesis word (`BuildOrder.parenthesis_of_sorted`).  For a
non-cut key `y`, `gapLabel S y` is the label of the stack pass after the events with key below
`y`: the innermost chord whose key interval contains `y` (`none` for the root).

## Results

* `faces_same_iff`: two non-cut positions inside walk edges face the same region iff their keys
  have the same gap label;
* `side_labels`: for chord `i`, whose first event in `S` is at position `|u|` (`S = u ++ e :: v`),
  the region faced at non-cut keys with label `label w (|u| + 1) = some i` is the region below
  the chord if its first event is its left endpoint (`key lpos < key rpos`) and above it
  otherwise, and the region faced at keys with label `label w |u|` (the label before the chord's
  opening event, i.e. its parent) is the other side.

These are the facts that make the stack pass compute the region records of the normal form: the
regions are the `K + 1` labels, and chord `i` has the sides `some i` (inside) and the label before
its opening event (outside), `up`/`dn` fixed by the orientation of its first event.
-/

namespace Chazelle.Core.BuildRegions

@[expose] public section

open Set List
open Chazelle.Chain (sideInArc sideKey_inj TouchesIn)
open BuildSort (Ev EvLe cycDist cntBelow)
open BuildOrder (events evPair chordSet mem_events event_data getD_mem chordSet_inj chordSet_mem)

/-! ## The context -/

variable {i pa j p p' : ℕ} {ta y y' t t' : ℝ} {c U U' : Set Point} {e f : Ev} {u v : List Ev}

/-- The chord family of a triple list. -/
def _root_.Chazelle.Core.Model.famOf (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) : Set (Set Point) :=
  {c | ∃ x ∈ L, c = (recOf x).toSet M Q}

/-- **A sorted event list** of a valid chord list in a walk-axiom model. -/
structure Ctx (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (S : List Ev) : Prop where
  walk : WalkAx M
  valid : M.ChordTriplesOK Q L
  perm : S.Perm (events M Q L)
  sorted : S.Pairwise (EvLe M.W.n)

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {S : List Ev}

/-- The record of chord `i`. -/
def crec (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : CRec := recOf (L.getD i (0, 0, 0))

/-- The key of the left endpoint of chord `i`. -/
noncomputable def kl (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℝ :=
  M.key Q (crec L i).lpos

/-- The key of the right endpoint of chord `i`. -/
noncomputable def kr (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℝ :=
  M.key Q (crec L i).rpos

/-- The event of the left endpoint of chord `i`. -/
noncomputable def eL (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : Ev :=
  (i, kl M Q L i, kr M Q L i)

/-- The event of the right endpoint of chord `i`. -/
noncomputable def eR (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : Ev :=
  (i, kr M Q L i, kl M Q L i)

theorem evPair_eq (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    evPair M Q L i = [eL M Q L i, eR M Q L i] := rfl

/-- The smaller key of chord `i`. -/
noncomputable def lo (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℝ :=
  min (kl M Q L i) (kr M Q L i)

/-- The larger key of chord `i`. -/
noncomputable def hi (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℝ :=
  max (kl M Q L i) (kr M Q L i)

/-- The first event of chord `i` (the one with the smaller key). -/
noncomputable def e1 (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : Ev :=
  (i, lo M Q L i, hi M Q L i)

/-- The second event of chord `i`. -/
noncomputable def e2 (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : Ev :=
  (i, hi M Q L i, lo M Q L i)

/-- **The gap label** of a key `y`: the label of the stack pass after the events with key below
`y`. -/
noncomputable def gapLabel (S : List Ev) (y : ℝ) : Option ℕ :=
  BuildStack.label (S.map Prod.fst) (cntBelow S y)

/-- Chord `j` is nested in chord `i`'s closed key interval... reversed: `i` lies within `j`. -/
def Within (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (i j : ℕ) : Prop :=
  lo M Q L j ≤ lo M Q L i ∧ hi M Q L i ≤ hi M Q L j

/-- **The region of a label**: the region faced at the non-cut keys with that gap label (the
empty set for a label that no non-cut key has). -/
noncomputable def reg (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (S : List Ev)
    (ℓ : Option ℕ) : Set Point := by
  classical
  exact if hh : ∃ U ∈ M.regions (M.famOf Q L), ∃ p t, p < M.W.n ∧ 0 < t ∧ t < 1 ∧
      ¬ M.IsCut (M.famOf Q L) (p + t) ∧ gapLabel S (p + t) = ℓ ∧ M.Faces p t U
    then hh.choose else ∅

/-- The labels of the stack pass over `K` chords: the root `none` and `some i`, `i < K`. -/
def LabelOK (K : ℕ) (ℓ : Option ℕ) : Prop := ∀ i, ℓ = some i → i < K

namespace Ctx

variable (h : Ctx M Q L S)
include h

theorem mem_iff (e : Ev) : e ∈ S ↔ e ∈ events M Q L := h.perm.mem_iff

theorem finite : (M.famOf Q L).Finite := h.valid.1.1

theorem adm : M.famOf Q L ⊆ M.Adm := h.valid.1.2.1

section
variable (hi : i < L.length)
include hi

/-- The attachment of the left endpoint of chord `i`. -/
theorem attL :
    M.W.SideAttach (chordSet M Q L i) (crec L i).lp (M.param Q (crec L i).lpos) := by
  have := h.valid.2.2.1 (L.getD i (0, 0, 0)) (getD_mem hi)
  exact this.1

/-- The attachment of the right endpoint of chord `i`. -/
theorem attR :
    M.W.SideAttach (chordSet M Q L i) (crec L i).rp (M.param Q (crec L i).rpos) := by
  have := h.valid.2.2.1 (L.getD i (0, 0, 0)) (getD_mem hi)
  exact this.2

/-- The left endpoint is left of the right endpoint. -/
theorem pos_lt :
    (M.pos Q (crec L i).lpos).1 < (M.pos Q (crec L i).rpos).1 := by
  exact BuildOrder.endpoints h.walk (h.adm (chordSet_mem hi)) (h.valid.2.2.1 (L.getD i (0, 0, 0)) (getD_mem hi))

theorem pts_ne :
    M.W.sidePt (crec L i).lp (M.param Q (crec L i).lpos) ≠
      M.W.sidePt (crec L i).rp (M.param Q (crec L i).rpos) := by
  intro heq
  have hlt := h.pos_lt hi
  have : M.pos Q (crec L i).lpos = M.pos Q (crec L i).rpos := heq
  grind

theorem kl_ne_kr : kl M Q L i ≠ kr M Q L i :=
  WalkAx.key_ne_of_pt_ne (h.attL hi) (h.attR hi) (h.pts_ne hi)

end

omit h in
theorem key_bounds (hA : M.W.SideAttach c pa ta) :
    0 ≤ pa + ta ∧ pa + ta < M.W.n := by
  have : (pa : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hA.1
  exact_1_3

section
variable (hi : i < L.length)
include hi

theorem kl_bounds : 0 ≤ kl M Q L i ∧ kl M Q L i < M.W.n :=
  key_bounds (h.attL hi)

theorem kr_bounds : 0 ≤ kr M Q L i ∧ kr M Q L i < M.W.n :=
  key_bounds (h.attR hi)

theorem eL_mem : eL M Q L i ∈ S :=
  (h.mem_iff _).2 (mem_events.2 ⟨i, hi, by rw [evPair_eq]; simp⟩)

theorem eR_mem : eR M Q L i ∈ S :=
  (h.mem_iff _).2 (mem_events.2 ⟨i, hi, by rw [evPair_eq]; simp⟩)

theorem eL_ne_eR : eL M Q L i ≠ eR M Q L i := by
  grind [eR, kl_ne_kr, eL]

end

/-- Every event is the left or the right event of its chord. -/
theorem mem_cases (he : e ∈ S) :
    e.1 < L.length ∧ (e = eL M Q L e.1 ∨ e = eR M Q L e.1) := by
  obtain ⟨i⟩ := mem_events.1 ((h.mem_iff e).1 he)
  grind [eR, evPair_eq, eL]

theorem events_nodup : (events M Q L).Nodup := by
  unfold events
  rw [nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · grind [eL_ne_eR, evPair_eq]
  · refine (nodup_range).pairwise_of_forall_ne fun i _ j _ hij => ?_
    rw [Function.onFun, disjoint_iff_ne]
    grind [evPair]

theorem nodup : S.Nodup := h.perm.nodup_iff.2 h.events_nodup

section
variable (hi' : i < L.length)
include hi'

theorem lo_lt_hi : lo M Q L i < hi M Q L i := by
  grind [kl_ne_kr, hi, lo]

theorem lo_bounds : 0 ≤ lo M Q L i ∧ lo M Q L i < M.W.n := by
  grind [kl_bounds, kr_bounds, lo]

theorem hi_bounds : 0 ≤ hi M Q L i ∧ hi M Q L i < M.W.n := by
  grind [kl_bounds, kr_bounds, hi]

end

omit h in
/-- The first and second events are the left and right events, in key order. -/
theorem e1_e2_cases (_h : Ctx M Q L S) (i : ℕ) :
    (kl M Q L i < kr M Q L i ∧ e1 M Q L i = eL M Q L i ∧ e2 M Q L i = eR M Q L i) ∨
      (kr M Q L i ≤ kl M Q L i ∧ e1 M Q L i = eR M Q L i ∧ e2 M Q L i = eL M Q L i) := by
  grind [e1, eR, hi, eL, lo, e2]

section
variable (hi' : i < L.length)
include hi'

theorem e1_mem : e1 M Q L i ∈ S := by
  rcases h.e1_e2_cases i with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> rw [h1]
  all_goals grind [eR_mem, eL_mem]

theorem e2_mem : e2 M Q L i ∈ S := by
  rcases h.e1_e2_cases i with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ <;> rw [h1]
  all_goals grind [eR_mem, eL_mem]

theorem e1_ne_e2 : e1 M Q L i ≠ e2 M Q L i := by
  grind [e1, lo_lt_hi, e2]

end

/-- Every event of chord `j` is its first or its second event. -/
theorem mem_cases' (hf : f ∈ S) :
    f.1 < L.length ∧ (f = e1 M Q L f.1 ∨ f = e2 M Q L f.1) := by
  obtain ⟨hlt⟩ := h.mem_cases hf
  grind [eR, e1_e2_cases]

section
variable (hi' : i < L.length)
include hi'

/-- The attachments of chord `i` at its two keys, in key order. -/
theorem att_lo_hi :
    ∃ pa pb ta tb, M.W.SideAttach (chordSet M Q L i) pa ta ∧
      M.W.SideAttach (chordSet M Q L i) pb tb ∧ M.W.sidePt pa ta ≠ M.W.sidePt pb tb ∧
      pa + ta = lo M Q L i ∧ pb + tb = hi M Q L i := by
  rcases h.e1_e2_cases i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨_, _, _, _, h.attL hi', h.attR hi', h.pts_ne hi', by rw [show lo M Q L i = kl M Q L i from min_eq_left h0.le]; rfl, by rw [show hi M Q L i = kr M Q L i from max_eq_right h0.le]; rfl⟩
  · exact ⟨_, _, _, _, h.attR hi', h.attL hi', Ne.symm (h.pts_ne hi'), by rw [show lo M Q L i = kr M Q L i from min_eq_right h0]; rfl,
      by rw [show hi M Q L i = kl M Q L i from max_eq_left h0]; rfl⟩

/-- **No crossing**, in key order. -/
theorem no_cross_keys (hj : j < L.length) (hij : i ≠ j) :
    ¬ (lo M Q L i < lo M Q L j ∧ lo M Q L j < hi M Q L i ∧ hi M Q L i < hi M Q L j) := by
  rintro ⟨h1⟩
  obtain ⟨pa, pb, ta, tb, hA, hB, hAB, ka⟩ := h.att_lo_hi hi'
  obtain ⟨pc, pd, tc, td, hC, hD, -, kc⟩ := h.att_lo_hi hj
  apply h.walk.no_cross h.adm h.finite (chordSet_mem hi') (chordSet_mem hj) (fun e => hij (auto chordSet_inj h.valid)) hA hB hAB hC hD
  grind [sideInArc]

/-- **Distinct chords have distinct key pairs.** -/
theorem keys_ne (hj : j < L.length) (hij : i ≠ j) :
    ¬ (lo M Q L i = lo M Q L j ∧ hi M Q L i = hi M Q L j) := by
  rintro ⟨h1, h2⟩
  obtain ⟨pa, pb, ta, tb, hA, hB, hAB, ka, kb⟩ := h.att_lo_hi hi'
  obtain ⟨pc, pd, tc, td, hC, hD, hCD, kc, kd⟩ := h.att_lo_hi hj
  obtain ⟨rfl, rfl⟩ := sideKey_inj hA.2.1 hA.2.2.1 hC.2.1 hC.2.2.1 (by rw [ka, kc, h1])
  obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hD.2.1 hD.2.2.1 (by rw [kb, kd, h2])
  exact hij (chordSet_inj h.valid hi' hj (((h.walk.attach_seg (h.adm (chordSet_mem hi')) hA hB hAB).1).trans ((h.walk.attach_seg (h.adm (chordSet_mem hj)) hC hD hCD).1).symm))

end

/-- The keys of the events are cut keys: a non-cut key is no event key. -/
theorem key_ne_of_not_cut (hy : ¬ M.IsCut (M.famOf Q L) y) : ∀ e ∈ S, e.2.1 ≠ y := by
  intro e he hey
  obtain ⟨hi', hc⟩ := h.mem_cases he
  apply hy
  rcases hc with hc | hc <;> rw [hc] at hey
  · exact ⟨_, chordSet_mem hi', _, _, h.attL hi', hey.symm⟩
  · exact ⟨_, chordSet_mem hi', _, _, h.attR hi', hey.symm⟩

omit h in
/-- Every chord of the family is a chord of the list. -/
theorem fam_cases (_h : Ctx M Q L S) (hc : c ∈ M.famOf Q L) :
    ∃ j < L.length, c = chordSet M Q L j := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  refine ⟨j, hj, ?_⟩
  grind [chordSet]

/-! ## Open chords at a key -/

/-- **Chord `j` is open at a non-event key `y`** iff `y` is strictly between its keys. -/
theorem open_iff (hy : ∀ e ∈ S, e.2.1 ≠ y) (hj : j < L.length) :
    ((S.filter fun e => decide (e.2.1 < y)).map Prod.fst).count j = 1 ↔
      lo M Q L j < y ∧ y < hi M Q L j := by
  rw [BuildSort.count_two (j := j) (h.nodup.filter _) (h.e1_ne_e2 hj) rfl rfl
    fun f hf hfj => by
      grind [mem_cases']]
  have m2 : (j, hi M Q L j, lo M Q L j) ∈ S := h.e2_mem hj
  simp only [e1, e2, mem_filter, decide_eq_true_eq, show (j, lo M Q L j, hi M Q L j) ∈ S from h.e1_mem hj, m2, true_and]
  grind [lo_lt_hi]

/-- A chord index beyond the list is never open. -/
theorem count_ge (hj : L.length ≤ j) :
    ((S.filter fun e => decide (e.2.1 < y)).map Prod.fst).count j = 0 := by
  rw [count_eq_zero, mem_map]
  rintro ⟨f, hf, rfl⟩
  have := (h.mem_cases (mem_of_mem_filter hf)).1
  omega

/-! ## Gap labels -/

/-- The chord word of the sorted events is a parenthesis word. -/
theorem word : BuildStack.NoCross (S.map Prod.fst) ∧ BuildStack.Twice (S.map Prod.fst) :=
  BuildOrder.parenthesis_of_sorted h.walk h.valid h.perm h.sorted

/-- **Two non-event keys have the same gap label iff every chord contains both or neither.** -/
theorem gapLabel_eq_iff (hy : ∀ e ∈ S, e.2.1 ≠ y) (hy' : ∀ e ∈ S, e.2.1 ≠ y') :
    gapLabel S y = gapLabel S y' ↔ ∀ j < L.length,
      (lo M Q L j < y ∧ y < hi M Q L j ↔ lo M Q L j < y' ∧ y' < hi M Q L j) := by
  obtain_hnc
  unfold gapLabel
  rw [BuildStack.label_eq_iff htw hnc, BuildSort.take_map_cntBelow h.sorted hy,
    BuildSort.take_map_cntBelow h.sorted hy']
  constructor
  · intro H j hj
    rw [← h.open_iff hy hj, ← h.open_iff hy' hj]
    grind
  · intro H j
    rcases lt_or_ge j L.length with hj | hj
    · grind [open_iff]
    · rw [h.count_ge hj, h.count_ge hj]

section
variable (hj : j < L.length)
include hj

/-- A key strictly inside a chord's arc from its smaller to its larger key. -/
theorem sideInArc_lo_hi (y : ℝ) :
    sideInArc (lo M Q L j) (hi M Q L j) y ↔ lo M Q L j < y ∧ y < hi M Q L j := by
  grind [sideInArc, lo_lt_hi]

/-- A key outside a chord's closed key interval is in its arc from the larger to the smaller key. -/
theorem sideInArc_hi_lo (h1 : y < lo M Q L j ∨ hi M Q L j < y) :
    sideInArc (hi M Q L j) (lo M Q L j) y := by
  grind [sideInArc, lo_lt_hi]

end

/-- **Two non-cut positions face the same region iff their keys have the same gap label.** -/
theorem faces_same_iff
    (hU : U ∈ M.regions (M.famOf Q L)) (hU' : U' ∈ M.regions (M.famOf Q L))
    (hp : p < M.W.n) (hp' : p' < M.W.n) (ht : t ∈ Ioo 0 1) (ht' : t' ∈ Ioo 0 1)
    (hcut : ¬ M.IsCut (M.famOf Q L) (p + t)) (hcut' : ¬ M.IsCut (M.famOf Q L) (p' + t'))
    (hf : M.Faces p t U) (hf' : M.Faces p' t' U') :
    U = U' ↔ gapLabel S (p + t) = gapLabel S (p' + t') := by
  have hy := h.key_ne_of_not_cut hcut
  have hy' := h.key_ne_of_not_cut hcut'
  rw [h.walk.eq_iff_not_separates h.adm h.finite hU hU' hp hp' ht ht' hcut hcut' hf hf',
    h.gapLabel_eq_iff hy hy']
  have hsep : ∀ j < L.length, (M.Separates (chordSet M Q L j) (p + t) (p' + t') ↔
      ¬ (lo M Q L j < p + t ∧ p + t < hi M Q L j ↔
        lo M Q L j < p' + t' ∧ p' + t' < hi M Q L j)) := by
    intro j hj
    obtain ⟨pa, pb, ta, tb, hA, hB, hAB, ka, kb⟩ := h.att_lo_hi hj
    have n1 := hy _ (h.e1_mem hj)
    have n2 := hy _ (h.e2_mem hj)
    have n3 := hy' _ (h.e1_mem hj)
    have n4 := hy' _ (h.e2_mem hj)
    simp only [e1, e2] at n1 n2 n3 n4
    rw [h.walk.separates_iff (h.adm (chordSet_mem hj)) hA hB hAB (by grind)
      (by grind) (by grind) (by grind),
      ka, kb, h.sideInArc_lo_hi hj, h.sideInArc_lo_hi hj]
    tauto
  grind [Core.Model.famOf, fam_cases, chordSet]

/-! ## Nesting: the prefix before a chord's first event -/

/-- **The chords open just before the first event of chord `i`** are the chords containing it. -/
theorem prefix_open (hsplit : S = u ++ e1 M Q L i :: v)
    (hi' : i < L.length) (hj : j < L.length) (hij : j ≠ i) :
    (u.map Prod.fst).count j = 1 ↔ Within M Q L i j := by
  have hs := h.sorted
  rw [hsplit] at hs
  have hnd := h.nodup
  rw [hsplit, nodup_append] at hnd
  have hmemS : ∀ f, f ∈ S → f ∈ u ++ e1 M Q L i :: v := by grind
  rw [BuildSort.count_two (j := j) hnd.1 (h.e1_ne_e2 hj) rfl rfl
    fun f hf hfj => by
      grind [mem_cases']]
  have hsp1 := BuildSort.mem_split_of_ne (hmemS _ (h.e1_mem hj)) fun he => hij (congrArg Prod.fst he)
  have hlh := h.lo_lt_hi hi'
  have hlhj := h.lo_lt_hi hj
  have hbi := (h.hi_bounds hi').2
  have haj := (h.lo_bounds hj).1
  constructor
  · intro hc
    by_cases h1 : e1 M Q L j ∈ u
    · have le1 := BuildSort.evLe_of_mem_left hs h1
      have le2 := BuildSort.evLe_of_mem_right hs (auto (BuildSort.mem_split_of_ne (hmemS _ (h.e2_mem hj)) fun he => hij (congrArg Prod.fst he)).resolve_left)
      unfold EvLe at le1 le2
      simp only [e1, e2] at le1 le2
      grind [Within, no_cross_keys, cycDist]
    · have le1 := BuildSort.key_le_of_evLe (BuildSort.evLe_of_mem_left hs (show e2 M Q L j ∈ u by
          grind))
      have le2 := BuildSort.key_le_of_evLe (BuildSort.evLe_of_mem_right hs (hsp1.resolve_left h1))
      simp only [e1, e2] at le1 le2
      grind
  · rintro ⟨hw1, hw2⟩
    have h2 : e2 M Q L j ∉ u := by
      intro h2
      have := BuildSort.key_le_of_evLe (BuildSort.evLe_of_mem_left hs h2)
      simp only [e1, e2] at this
      linarith
    have h1 : e1 M Q L j ∈ u := by
      by_contra h1
      have le := BuildSort.evLe_of_mem_right hs (hsp1.resolve_left h1)
      unfold EvLe at le
      simp only [e1] at le
      grind [keys_ne, lo_lt_hi, cycDist]
    grind

/-- **A region touching chord `i`, faced at a non-cut key `y`**: for every other chord `j`, `y` is
strictly inside `j` iff `i` lies within `j`. -/
theorem touch_within (hU : U ∈ M.regions (M.famOf Q L))
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut (M.famOf Q L) (p + t))
    (hf : M.Faces p t U) (hi' : i < L.length) (hj : j < L.length) (hij : j ≠ i)
    (htouch : TouchesIn M.D (chordSet M Q L i) U) :
    (lo M Q L j < p + t ∧ p + t < hi M Q L j) ↔ Within M Q L i j := by
  have hy := h.key_ne_of_not_cut hcut
  obtain ⟨pa, pb, ta, tb, hA, hB, hAB, ka⟩ := h.att_lo_hi hj
  obtain ⟨pc, pd, tc, td, hC, hD, -, kc⟩ := h.att_lo_hi hi'
  have n1 := hy _ (h.e1_mem hj)
  have n2 := hy _ (h.e2_mem hj)
  simp only [e1, e2] at n1 n2
  have hlhi := h.lo_lt_hi hi'
  constructor
  · intro hin
    by_contra hw
    unfold Within at hw
    have hout : ∃ q τ, M.W.SideAttach (chordSet M Q L i) q τ ∧
        sideInArc (pb + tb) (pa + ta) (q + τ) := by
      grind [sideInArc_hi_lo]
    obtain ⟨q, τ, hQ, hq⟩ := hout
    exact auto h.walk.not_touches_of_split h.adm h.finite (chordSet_mem hi') (chordSet_mem hj) (fun e => hij (chordSet_inj h.valid hj hi' e.symm))
      hA hB hAB hU hp ht (by grind [sideInArc_lo_hi])
  · rintro ⟨hw1⟩
    by_contra hin
    have hy' : sideInArc (hi M Q L j) (lo M Q L j) (p + t) := by
      grind [sideInArc_hi_lo]
    have hin2 : ∃ q τ, M.W.SideAttach (chordSet M Q L i) q τ ∧
        sideInArc (pa + ta) (pb + tb) (q + τ) := by
      grind [sideInArc_lo_hi, keys_ne]
    obtain ⟨q, τ, hQ, hq⟩ := hin2
    exact auto h.walk.not_touches_of_split h.adm h.finite (chordSet_mem hi') (chordSet_mem hj) (fun e => hij (chordSet_inj h.valid hj hi' e.symm))
      hB hA (Ne.symm hAB)

/-! ## The region of a label -/

section
variable (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut (M.famOf Q L) (p + t))
include hp ht hcut

/-- **Every non-cut position faces the region of its gap label.** -/
theorem faces_reg :
    reg M Q L S (gapLabel S (p + t)) ∈ M.regions (M.famOf Q L) ∧
      M.Faces p t (reg M Q L S (gapLabel S (p + t))) := by
  classical
  obtain ⟨U, hU⟩ := auto h.walk.exists_faces_of_not_cut h.adm h.finite
  have hh : ∃ U ∈ M.regions (M.famOf Q L), ∃ p' t', p' < M.W.n ∧ 0 < t' ∧ t' < 1 ∧
      ¬ M.IsCut (M.famOf Q L) (p' + t') ∧ gapLabel S (p' + t') = gapLabel S (p + t) ∧
        M.Faces p' t' U := by grind
  grind [reg, faces_same_iff]

/-- The region faced at a non-cut position is the region of its gap label. -/
theorem reg_eq_of_faces
    (hU : U ∈ M.regions (M.famOf Q L))
    (hf : M.Faces p t U) : reg M Q L S (gapLabel S (p + t)) = U := by
  obtain ⟨hR, hfR⟩ := auto h.faces_reg
  exact auto WalkAx.faces_unique

end

section
variable (_h : Ctx M Q L S) (hsplit : S = u ++ e :: v)
include _h hsplit

omit h in
/-- The prefix of the chord word before the event at the end of `u`. -/
theorem take_word :
    (S.map Prod.fst).take u.length = u.map Prod.fst := by
  grind

omit h in
theorem take_word_succ :
    (S.map Prod.fst).take (u.length + 1) = u.map Prod.fst ++ [e.1] := by
  grind

end

/-- The first event of a chord is not in the prefix before it, nor is its second event. -/
theorem count_prefix_self (hsplit : S = u ++ e1 M Q L i :: v)
    (hi' : i < L.length) : (u.map Prod.fst).count i = 0 := by
  have hs := h.sorted
  rw [hsplit] at hs
  have hnd := h.nodup
  rw [hsplit, nodup_append] at hnd
  rw [BuildSort.count_two (j := i) hnd.1 (h.e1_ne_e2 hi') rfl rfl
    fun f hf hfj => by
      grind [mem_cases']]
  have h2 : e2 M Q L i ∉ u := by
    intro h2
    have := BuildSort.key_le_of_evLe (BuildSort.evLe_of_mem_left hs h2)
    simp only [e1, e2] at this
    linarith [h.lo_lt_hi hi']
  grind

/-- The chord indices of the prefix are chords of the list. -/
theorem count_prefix_ge (hsplit : S = u ++ e :: v)
    (hj : L.length ≤ j) : (u.map Prod.fst).count j = 0 := by
  rw [count_eq_zero, mem_map]
  rintro ⟨f, hf, rfl⟩
  have := (h.mem_cases (hsplit ▸ mem_append_left _ hf)).1
  omega

section
variable (hsplit : S = u ++ e1 M Q L i :: v) (hi' : i < L.length)
include hsplit hi'

/-- **The label right after the first event of chord `i` is `some i`.** -/
theorem label_first : BuildStack.label (S.map Prod.fst) (u.length + 1) = some i := by
  obtain_hnc
  rw [BuildStack.label_eq htw hnc, h.take_word_succ hsplit, show (e1 M Q L i).1 = i from rfl,
    BuildStack.openList_snoc_open (h.count_prefix_self hsplit hi')]
  rfl

/-- **A region touching chord `i` on the outside** has the label before the first event of `i`. -/
theorem label_outside
    (hU : U ∈ M.regions (M.famOf Q L))
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut (M.famOf Q L) (p + t))
    (hf : M.Faces p t U) (htouch : TouchesIn M.D (chordSet M Q L i) U)
    (hout : ¬ (lo M Q L i < p + t ∧ p + t < hi M Q L i)) :
    gapLabel S (p + t) = BuildStack.label (S.map Prod.fst) u.length := by
  obtain_hnc
  have hy := h.key_ne_of_not_cut hcut
  unfold gapLabel
  rw [BuildStack.label_eq_iff htw hnc, BuildSort.take_map_cntBelow h.sorted hy,
    h.take_word hsplit]
  intro j
  rcases lt_or_ge j L.length with hj | hj
  · rw [h.open_iff hy hj]
    by_cases hji : j = i
    · grind [count_prefix_self]
    · rw [auto h.prefix_open]
      grind [touch_within]
  · rw [h.count_ge hj, h.count_prefix_ge hsplit hj]

/-- **A region touching chord `i` on the inside** has the label `some i`. -/
theorem label_inside
    (hU : U ∈ M.regions (M.famOf Q L))
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut (M.famOf Q L) (p + t))
    (hf : M.Faces p t U) (htouch : TouchesIn M.D (chordSet M Q L i) U)
    (hin : lo M Q L i < p + t ∧ p + t < hi M Q L i) :
    gapLabel S (p + t) = BuildStack.label (S.map Prod.fst) (u.length + 1) := by
  obtain_hnc
  have hy := h.key_ne_of_not_cut hcut
  unfold gapLabel
  rw [BuildStack.label_eq_iff htw hnc, BuildSort.take_map_cntBelow h.sorted hy,
    h.take_word_succ hsplit, show (e1 M Q L i).1 = i from rfl]
  intro j
  rw [count_append, count_singleton']
  rcases lt_or_ge j L.length with hj | hj
  · rw [h.open_iff hy hj]
    by_cases hji : j = i
    · grind [count_prefix_self]
    · rw [ite_eq_right (Ne.symm hji), add_zero, auto h.prefix_open]
      grind [touch_within]
  · rw [h.count_ge hj, h.count_prefix_ge hsplit hj, auto ite_eq_right]

/-! ## The two sides of a chord -/

/-- **The two sides of chord `i`** are the regions of the labels right after (inside) and right
before (outside) its first event: if its first event is its left endpoint, the inside is below
the chord and the outside above; otherwise the inside is above and the outside below. -/
theorem sides :
    reg M Q L S (BuildStack.label (S.map Prod.fst) (u.length + 1)) ∈ M.regions (M.famOf Q L) ∧
      reg M Q L S (BuildStack.label (S.map Prod.fst) u.length) ∈ M.regions (M.famOf Q L) ∧
      (kl M Q L i < kr M Q L i →
        M.BelowOf (chordSet M Q L i) (reg M Q L S (BuildStack.label (S.map Prod.fst) (u.length + 1))) ∧
        M.AboveOf (chordSet M Q L i) (reg M Q L S (BuildStack.label (S.map Prod.fst) u.length))) ∧
      (kr M Q L i < kl M Q L i →
        M.AboveOf (chordSet M Q L i) (reg M Q L S (BuildStack.label (S.map Prod.fst) (u.length + 1))) ∧
        M.BelowOf (chordSet M Q L i) (reg M Q L S (BuildStack.label (S.map Prod.fst) u.length))) := by
  set c := chordSet M Q L i with hc
  have hcF : c ∈ M.famOf Q L := chordSet_mem hi'
  obtain ⟨Up, Dn, hUp, hDn, -, hside, htouch⟩ := chordSides_of_system (h.walk.sys _ h.adm h.finite) hcF
  have hAbove : M.AboveOf c Up := fun z hz hzD => (hside z hz hzD).mono (by grind)
  have hBelow : M.BelowOf c Dn := fun z hz hzD => (hside z hz hzD).mono (by grind)
  obtain ⟨pu, tu, hpu, htu0, htu1, hcu, hfu⟩ := h.walk.exists_faces_nc h.adm h.finite hUp
  obtain ⟨pd, td, hpd, htd0, htd1, hcd, hfd⟩ := h.walk.exists_faces_nc h.adm h.finite hDn
  have hA := h.attL hi'
  have hB := h.attR hi'
  have hAB := h.pts_ne hi'
  set pl := M.W.sidePt (crec L i).lp (M.param Q (crec L i).lpos) with hpl
  set pr := M.W.sidePt (crec L i).rp (M.param Q (crec L i).rpos) with hpr
  obtain ⟨hcab, hy, hopen, -⟩ := h.walk.attach_seg (h.adm hcF) hA hB hAB
  have hlt : pl.1 < pr.1 := h.pos_lt hi'
  have hmid : Geometry.lerp pl pr (1 / 2) ∈ c := by
    grind [segment]
  have hmid' : Geometry.lerp pr pl (1 / 2) ∈ c := by
    grind
  have hnU : ¬ sideInArc (kl M Q L i) (kr M Q L i) (pu + tu) := by
    intro hin
    refine h.walk.not_left_of_after h.adm hcF hA hB hAB hUp hpu (by grind) hin hfu ?_
    refine (eventually_mul_pos (hAbove _ hmid (by grind)) (sub_pos.2 hlt)).mono fun δ hδ => ?_
    rw [Chazelle.Core.offset_mid_ab hy]; omega
  -- `Dn` is not faced strictly between the right and the left endpoint
  have hnD : ¬ sideInArc (kr M Q L i) (kl M Q L i) (pd + td) := by
    intro hin
    refine h.walk.not_left_of_after h.adm hcF hB hA (Ne.symm hAB) hDn hpd (by grind) hin hfd ?_
    refine (eventually_mul_pos (auto hBelow) (sub_pos.2 hlt)).mono fun δ hδ => ?_
    rw [Chazelle.Core.offset_mid_ab hy.symm]
    grind
  -- the keys differ from the non-cut keys
  have nU1 := h.key_ne_of_not_cut hcu _ (h.eL_mem hi')
  have nU2 := h.key_ne_of_not_cut hcu _ (h.eR_mem hi')
  have nD1 := h.key_ne_of_not_cut hcd _ (h.eL_mem hi')
  have nD2 := h.key_ne_of_not_cut hcd _ (h.eR_mem hi')
  simp only [eL, eR] at nU1 nU2 nD1 nD2
  have hregU := h.reg_eq_of_faces hpu (by grind) hcu hUp hfu
  have hregD := h.reg_eq_of_faces hpd (by grind) hcd hDn hfd
  rcases lt_or_gt_of_ne (h.kl_ne_kr hi') with hk | hk
  · have hlo : lo M Q L i = kl M Q L i := min_eq_left hk.le
    have hhi : hi M Q L i = kr M Q L i := max_eq_right hk.le
    -- `Up` outside, `Dn` inside
    have hDin : lo M Q L i < pd + td ∧ pd + td < hi M Q L i := by
      rw [hlo, hhi]
      unfold sideInArc at hnD; grind
    grind [label_inside, Model.regions, label_outside, sideInArc]
  · have hlo : lo M Q L i = kr M Q L i := min_eq_right hk.le
    have hhi : hi M Q L i = kl M Q L i := max_eq_left hk.le
    -- `Up` inside, `Dn` outside
    grind [label_inside, Model.regions, label_outside, sideInArc]

end

/-! ## Regions and labels correspond -/

/-- Every label of the stack pass is a label of a chord of the list, or the root. -/
theorem label_ok (m : ℕ) : LabelOK L.length (BuildStack.label (S.map Prod.fst) m) := by
  obtain_hnc
  intro i hl
  rw [BuildStack.label_eq htw hnc] at hl
  obtain ⟨f, hf, rfl⟩ := mem_map.1 (mem_of_mem_take (count_pos_iff.1 (by rw [BuildStack.mem_openList.1 (mem_of_mem_head? hl)]; norm_num : 0 < ((S.map Prod.fst).take m).count i)))
  exact (h.mem_cases hf).1

omit h in
/-- A region of a label is faced at a non-cut key with that label. -/
theorem reg_realized {ℓ : Option ℕ} (hr : reg M Q L S ℓ ∈ M.regions (M.famOf Q L)) :
    ∃ p t, p < M.W.n ∧ 0 < t ∧ t < 1 ∧ ¬ M.IsCut (M.famOf Q L) (p + t) ∧
      gapLabel S (p + t) = ℓ ∧ M.Faces p t (reg M Q L S ℓ) := by
  classical
  by_cases hh : ∃ U ∈ M.regions (M.famOf Q L), ∃ p t, p < M.W.n ∧ 0 < t ∧ t < 1 ∧
      ¬ M.IsCut (M.famOf Q L) (p + t) ∧ gapLabel S (p + t) = ℓ ∧ M.Faces p t U
  · grind [reg]
  · rw [show reg M Q L S ℓ = ∅ by unfold reg; grind] at hr
    obtain ⟨x⟩ := Chazelle.Chain.regionsIn_nonempty hr
    grind

/-- The first event of the sorted list is the first event of its chord. -/
theorem first_split (hK : 0 < L.length) :
    ∃ i < L.length, ∃ v, S = [] ++ e1 M Q L i :: v := by
  rcases hS : S with _ | ⟨f, v⟩
  · exact absurd (hS ▸ h.e1_mem hK) (List.not_mem_nil)
  · obtain ⟨hi, hc⟩ := h.mem_cases' (show f ∈ S by grind)
    refine ⟨f.1, hi, v, ?_⟩
    rcases hc with hc | hc
    · grind
    · exfalso
      have hs := h.sorted
      rw [hS, pairwise_cons] at hs
      have := BuildSort.key_le_of_evLe (hs.1 _ (show e1 M Q L f.1 ∈ v by
          grind [e1_ne_e2, e1_mem]))
      rw [hc] at this
      simp only [e1, e2] at this
      linarith [h.lo_lt_hi hi]

/-- **The regions of the labels are exactly the regions of the submap, each once.** -/
theorem regions_corr :
    (∀ ℓ, LabelOK L.length ℓ → reg M Q L S ℓ ∈ M.regions (M.famOf Q L)) ∧
      (∀ ℓ ℓ', LabelOK L.length ℓ → LabelOK L.length ℓ' → reg M Q L S ℓ = reg M Q L S ℓ' →
        ℓ = ℓ') ∧
      (∀ U ∈ M.regions (M.famOf Q L), ∃ ℓ, LabelOK L.length ℓ ∧ reg M Q L S ℓ = U) := by
  have hmemR : ∀ ℓ, LabelOK L.length ℓ → reg M Q L S ℓ ∈ M.regions (M.famOf Q L) := by
    intro ℓ hℓ
    rcases ℓ with _ | i
    · -- the root
      rcases Nat.eq_zero_or_pos L.length with hK | hK
      · -- no chord: every non-cut position has the root label
        obtain ⟨hfin⟩ := (h.walk.sys _ h.adm h.finite).regionsIn_finite_ncard h.walk.preconn h.walk.nonempty subset_rfl
        have hne : (M.regions (M.famOf Q L)).Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by grind [Model.regions])
        obtain ⟨U, hU⟩ := hne
        obtain ⟨p, t, hp⟩ := h.walk.exists_faces_nc h.adm h.finite hU
        have hlab : gapLabel S (p + t) = none := by
          unfold gapLabel; rw [show S = [] by
                               rcases hS : S with _ | ⟨f, v⟩
                               · rfl
                               · have := (h.mem_cases (by grind : f ∈ S)).1; omega]; rfl
        grind [faces_reg]
      · obtain ⟨i, hi, v, hsplit⟩ := h.first_split hK
        have := (h.sides hsplit hi).2.1
        have h0 : BuildStack.label (S.map Prod.fst) ([] : List Ev).length = none := by
          simp only [List.length_nil]
          unfold BuildStack.label; simp [BuildStack.run]
        grind
    · have hi := hℓ i rfl
      obtain ⟨u, v, hsplit⟩ := List.append_of_mem (h.e1_mem hi)
      have := (h.sides hsplit hi).1
      grind [label_first]
  refine ⟨hmemR, fun ℓ ℓ' hℓ hℓ' heq => ?_, fun U hU => ?_⟩
  · grind [reg_realized, faces_same_iff]
  · obtain ⟨p, t, hp, ht0, ht1, hcut, hf⟩ := h.walk.exists_faces_nc h.adm h.finite hU
    refine ⟨gapLabel S (p + t), h.label_ok _, auto h.reg_eq_of_faces⟩
