module

public import Chazelle.Auto
public import Chazelle.Core.OutputNF

/-!
# WP-N, part 4: the trapezoid record of a region, computed from its chord records

`accOf b n N r` scans the exit chords of region `r` (its chord list): a chord with `dn = r` is a
top chord (its vertex is the top vertex), any other a bottom chord; an end whose walk edge does
not start at the chord's vertex gives the walk edge of a side edge (`inp` maps it to the edge of
`Q`).  `finish` completes the record when a side or a corner was not seen:

* no left end seen: the top vertex is the upper end of the left edge (its walk edge starts
  there), or, with no top chord either, the left walk edge follows the right one (a peak);
* no right end seen: symmetric at the bottom (a valley);
* no top (bottom) chord: the top (bottom) vertex is the end of the right (left) walk edge.

`trapOf_eq`: the result is the record `trapRecOf D` of the trapezoid data of the region, and
`table_ok`: the records of all regions form a trapezoid table of `Q`.
-/

namespace Chazelle.Core.OutTrap

open Chazelle.Visibility
open Chazelle.Geometry (point_ext)
open Chazelle.Mountain (TrapData exists_trapData)
open OutWalk OutNF

@[expose] public section

variable {ri : ℕ}

/-- The state of the scan of a region's exit chords: flags (top chord seen, bottom chord seen,
left side edge seen, right side edge seen) and the values found. -/
structure Acc where
  /-- A top chord was seen. -/
  hT : Bool
  /-- A bottom chord was seen. -/
  hB : Bool
  /-- A left end inside the left side edge was seen. -/
  hL : Bool
  /-- A right end inside the right side edge was seen. -/
  hR : Bool
  /-- The top vertex. -/
  vt : ℕ
  /-- The bottom vertex. -/
  vb : ℕ
  /-- The walk edge of the left side edge. -/
  pl : ℕ
  /-- The walk edge of the right side edge. -/
  pr : ℕ

/-- The initial state. -/
def Acc.init : Acc := ⟨false, false, false, false, 0, 0, 0, 0⟩

/-- One chord record. -/
def accStep (b : Bool) (n ri : ℕ) (a : Acc) (c : CRec) : Acc where
  hT := a.hT || decide (c.dn = ri)
  hB := a.hB || !decide (c.dn = ri)
  hL := a.hL || !decide (wv b n c.lp = c.h)
  hR := a.hR || !decide (wv b n c.rp = c.h)
  vt := if c.dn = ri then c.h else a.vt
  vb := if c.dn = ri then a.vb else c.h
  pl := if wv b n c.lp = c.h then a.pl else c.lp
  pr := if wv b n c.rp = c.h then a.pr else c.rp

/-- The scan of the exit chords of region `ri`. -/
def accOf (b : Bool) (n : ℕ) (N : NF) (ri : ℕ) : Acc :=
  ((N.region ri).chords.map N.chord).foldl (accStep b n ri) Acc.init

/-- Completion of the record. -/
def finish (b : Bool) (n : ℕ) (a : Acc) : Final.TrapRec :=
  let pl := if a.hL then a.pl else if a.hT then wv b n a.vt else nxt n a.pr
  let pr := if a.hR then a.pr else if a.hB then wv b n a.vb else nxt n pl
  ⟨inp b n pl, inp b n pr, if a.hT then a.vt else wv b n (nxt n pr),
    if a.hB then a.vb else wv b n (nxt n pl)⟩

/-- **The trapezoid record of region `ri`.** -/
def trapOf (b : Bool) (n : ℕ) (N : NF) (ri : ℕ) : Final.TrapRec := finish b n (accOf b n N ri)

/-! ## The scan -/

/-- The flags of the scan. -/
theorem fold_flags (b : Bool) (n ri : ℕ) (L : List CRec) (a : Acc) :
    ((L.foldl (accStep b n ri) a).hT = true ↔ a.hT = true ∨ ∃ c ∈ L, c.dn = ri) ∧
      ((L.foldl (accStep b n ri) a).hB = true ↔ a.hB = true ∨ ∃ c ∈ L, c.dn ≠ ri) ∧
      ((L.foldl (accStep b n ri) a).hL = true ↔ a.hL = true ∨ ∃ c ∈ L, wv b n c.lp ≠ c.h) ∧
      ((L.foldl (accStep b n ri) a).hR = true ↔ a.hR = true ∨ ∃ c ∈ L, wv b n c.rp ≠ c.h) := by
  induction L generalizing a with
  | nil => simp
  | cons c L ih =>
    grind [accStep]

/-- The values of the scan, when every record satisfies the facts of `chord_facts`. -/
theorem fold_vals (b : Bool) (n ri T B pI pJ : ℕ) (L : List CRec)
    (hL : ∀ c ∈ L, (c.dn = ri → c.h = T) ∧ (c.dn ≠ ri → c.h = B) ∧
      (wv b n c.lp ≠ c.h → c.lp = pI) ∧ (wv b n c.rp ≠ c.h → c.rp = pJ))
    (a : Acc) (ha : (a.hT = true → a.vt = T) ∧ (a.hB = true → a.vb = B) ∧
      (a.hL = true → a.pl = pI) ∧ (a.hR = true → a.pr = pJ)) :
    let a' := L.foldl (accStep b n ri) a
    (a'.hT = true → a'.vt = T) ∧ (a'.hB = true → a'.vb = B) ∧
      (a'.hL = true → a'.pl = pI) ∧ (a'.hR = true → a'.pr = pJ) := by
  induction L generalizing a with
  | nil => grind
  | cons c L ih =>
    apply ih (by grind)
    grind [accStep]

/-! ## Correctness of the record -/

variable {Q : Polygon} {N : NF} {reg : ℕ → Set Point}

section
variable (H : RegCtx Q N reg)
include H

/-- **The computed record of a region is its trapezoid record.** -/
theorem trapOf_eq (hr : ri < N.nRegions) (D : TrapData Q)
    (hD : D.region = reg ri) : trapOf Q.revOf Q.n N ri = Final.trapRecOf D := by
  have hQ := H.simple
  have hn3 := hQ.1
  have hpi := inp_lt (b := Q.revOf) D.isTrap.hi
  have hpj := inp_lt (b := Q.revOf) D.isTrap.hj
  have hy1 := D.bot_snd hQ
  have hy2 := D.top_snd hQ
  set L := (N.region ri).chords.map N.chord with hL
  obtain ⟨vT, vB, vL, vR⟩ := fold_vals Q.revOf Q.n ri D.top D.bot (inp Q.revOf Q.n D.i)
    (inp Q.revOf Q.n D.j) L (by
      intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      obtain ⟨f1⟩ := H.facts hr D hD hk
      obtain ⟨hlp, hrp, -⟩ := rec_attach H.nf ((((H.regs ri hr).1 k).1 hk).1)
      grind [inp]) Acc.init (by simp [Acc.init])
  obtain ⟨fT, fB, fL, fR⟩ := fold_flags Q.revOf Q.n ri L Acc.init
  simp only [show Acc.init.hT = false from rfl, show Acc.init.hB = false from rfl,
    show Acc.init.hL = false from rfl, show Acc.init.hR = false from rfl, Bool.false_eq_true,
    false_or] at fT fB fL fR
  have hacc : accOf Q.revOf Q.n N ri = L.foldl (accStep Q.revOf Q.n ri) Acc.init := rfl
  set a := accOf Q.revOf Q.n N ri with ha
  rw [← hacc] at vT vB vL vR fT fB fL fR
  have peak : a.hT = false → wv Q.revOf Q.n (inp Q.revOf Q.n D.i) = D.top ∧
      wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.j)) = D.top := by
    intro h
    obtain ⟨e1, e2⟩ := OutGeom.top_empty hQ H.dh D (auto H.no_top hr D)
    exact ⟨walk_left_upper hQ D (OutGeom.top_left_upper hQ D e1),
      walk_right_upper hQ D (OutGeom.top_right_upper hQ D e2)⟩
  have valley : a.hB = false → wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.i)) = D.bot ∧
      wv Q.revOf Q.n (inp Q.revOf Q.n D.j) = D.bot := by
    intro h
    obtain ⟨e1, e2⟩ := OutGeom.bot_empty hQ H.dh D (auto H.no_bot hr D)
    exact ⟨walk_left_lower hQ D (OutGeom.bot_left_lower hQ D e1),
      walk_right_lower hQ D (OutGeom.bot_right_lower hQ D e2)⟩
  have noL : a.hL = false → wv Q.revOf Q.n (inp Q.revOf Q.n D.i) = D.top ∧
      wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.i)) = D.bot := by
    intro h
    obtain ⟨e1, e2⟩ := auto H.all_left hr D
    exact ⟨walk_left_upper hQ D (OutGeom.top_left_upper hQ D (point_ext e1 hy2)),
      walk_left_lower hQ D (OutGeom.bot_left_lower hQ D (point_ext e2 hy1))⟩
  have noR : a.hR = false → wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.j)) = D.top ∧
      wv Q.revOf Q.n (inp Q.revOf Q.n D.j) = D.bot := by
    intro h
    obtain ⟨e1, e2⟩ := auto H.all_right hr D
    exact ⟨walk_right_upper hQ D (OutGeom.top_right_upper hQ D (point_ext e1 hy2)),
      walk_right_lower hQ D (OutGeom.bot_right_lower hQ D (point_ext e2 hy1))⟩
  -- not a peak and a valley at once
  have hLR : a.hL = true ∨ a.hR = true := by
    grind [wv]
  -- the walk edge of the left side
  simp only [trapOf, finish, ← ha]
  rw [show (if a.hL then a.pl else if a.hT then wv Q.revOf Q.n a.vt else nxt Q.n a.pr) =
      inp Q.revOf Q.n D.i by
      grind [wv], show (if a.hR then a.pr else if a.hB then wv Q.revOf Q.n a.vb
      else nxt Q.n (inp Q.revOf Q.n D.i)) = inp Q.revOf Q.n D.j by
      grind [wv]]
  simp only [Final.trapRecOf, Final.TrapRec.mk.injEq]
  refine ⟨inp_inp D.isTrap.hi, inp_inp D.isTrap.hj, ?_, ?_⟩
  all_goals grind

/-- **The records of all regions form a trapezoid table of `Q`.** -/
theorem table_ok :
    Final.IsTrapTable Q ((List.range N.nRegions).map (trapOf Q.revOf Q.n N)) := by
  have hQ := H.simple
  have hregQ : ∀ s, s < N.nRegions → reg s ∈ regions Q := fun s hs => by
    rw [← model_regions H.full]; exact H.corr.1 s hs
  set Dof : ∀ s, s ∈ List.range N.nRegions → TrapData Q := fun s hs =>
    Classical.choose (exists_trapData hQ (hregQ s (List.mem_range.1 hs))) with hDof
  have hDspec : ∀ s hs, (Dof s hs).region = reg s := by grind
  refine ⟨auto (List.range N.nRegions).pmap Dof, ?_, ?_, fun R => ⟨fun hR => ?_, ?_⟩⟩
  · rw [List.map_pmap, List.pmap_congr_left (q := fun s => s ∈ List.range N.nRegions)
      (g := fun s _ => trapOf Q.revOf Q.n N s) _ (H₂ := (by grind))
      (by grind [trapOf_eq])]
    exact List.pmap_eq_map _
  · rw [List.map_pmap, auto List.pmap_congr_left (q := fun s => s ∈ List.range N.nRegions) (g := fun s _ => reg s) _
      (H₂ := (by grind)), List.pmap_eq_map]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
    exact H.corr.2.1 x y (List.mem_range.1 hx) (List.mem_range.1 hy) hxy
  · rw [← model_regions H.full] at hR
    obtain ⟨s, hs, rfl⟩ := H.corr.2.2 R hR
    grind
  grind

end

/-- **No vertex-to-vertex chords** (distinct heights): the empty vertex-chord table is valid. -/
theorem vtxChordTable_nil (hQ : Q.Simple) (hdh : Q.DistinctHeights) :
    Final.IsVtxChordTable Q [] := by
  refine ⟨fun c => ⟨by grind, fun ⟨h1, h2, h3, h4⟩ => ?_⟩, List.nodup_nil⟩
  exfalso
  have hsd : c.dst = c.src := by
    by_contra hne; exact hdh _ _ h2 h1 hne (by grind [chordEnd])
  exact auto chordEnd_ne_vtx hQ h1 h3

/-- **A region has at most four exit chords** (two at the top vertex, two at the bottom
vertex). -/
theorem chords_length_le (H : RegCtx Q N reg) (hr : ri < N.nRegions) :
    (N.region ri).chords.length ≤ 4 := by
  classical
  obtain ⟨D, hD⟩ := exists_trapData H.simple (by rw [← model_regions H.full]; exact H.corr.1 ri hr)
  set f : ℕ → Set Point := fun k => (N.chord k).toSet Q.interiorModel Q with hf
  set T : Finset (Set Point) := {chordSet Q D.top 1, chordSet Q D.top (-1), chordSet Q D.bot 1,
    chordSet Q D.bot (-1)} with hT
  have := Finset.card_le_card (show ((N.region ri).chords.map f).toFinset ⊆ T by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have hkN := (((H.regs ri hr).1 k).1 hk).1
      obtain ⟨v, σ, hv, hσ, -, hS, -⟩ := chords_spec H.simple (rec_chords H.full hkN)
      have hvh : v = (N.chord k).h := by
        obtain ⟨e1, -⟩ := Merge.hseg_inj (min_le_max) (show hseg (Q.vtx v).2 (min (Q.vtx v).1 (chordEnd Q v σ).1)
          (max (Q.vtx v).1 (chordEnd Q v σ).1) = hseg (Q.vtx (N.chord k).h).2
            (Q.interiorModel.pos Q (N.chord k).lpos).1
            (Q.interiorModel.pos Q (N.chord k).rpos).1 by
            rw [← chordSet_eq_hseg, ← hS]; rfl)
        by_contra hne
        exact H.dh _ _ hv (H.hlt k hkN) hne e1
      obtain ⟨f1, f2, -⟩ := H.facts hr D hD hk
      grind)
  rw [List.toFinset_card_of_nodup (by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) ((H.regs ri hr).2.1)
      exact H.nf.2.1 x y (((H.regs ri hr).1 x).1 hx).1 (((H.regs ri hr).1 y).1 hy).1 hxy), List.length_map] at this
  grind
