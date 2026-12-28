module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseBoxAttach
public import Chazelle.Core.DownPhaseBoxBuild

/-!
# WP-M (B3′, part 7): box transport of chord lists

For twin chains `C`, `C'` (same vertex sequence, different hosts) and a chord list `L` whose
heights lie in the fixed band of the box stretch (`|y| < bnd C C'`):

* the chord list is valid for `C'` as soon as it is valid for `C` (`chordTriplesOK`);
* the two chain models agree on it (`keyCongr`), so `BuildNF` computes the same record in both;
* bounded degree and semigranularity of the chord family transfer (`transport`).

This is the per-chord part of the box transport of design finding M6 (option 1: drop the
wall-to-wall chords, whose heights may be outside the band, then transport).
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set List Chazelle.Visibility BuildNF
open BuildRegions (crec)

variable {c d γ : ℕ} {x : ℕ × ℕ × ℕ}

variable {C C' : Chain} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)}

/-- The heights of a chord list lie in the fixed band of the box stretch. -/
def InBand (C C' : Chain) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ L, |(Q.vtx x.1).2| < bnd C C'

/-- The walk position of an event code is an end of a chord of the list. -/
theorem wposOf_mem (hc : c < 2 * L.length) :
    ∃ x ∈ L, wposOf L c = (recOf x).lpos ∨ wposOf L c = (recOf x).rpos := by
  have_hi_2
  refine ⟨L[c / 2], getElem_mem _, ?_⟩
  grind [wposOf, crec]

/-- The facts about the ends of an attached band chord. -/
theorem end_facts (hband : InBand C C' Q L) (hL : C.model.ChordTriplesOK Q L)
 (hx : x ∈ L) {w : WPos} (hw : w = (recOf x).lpos ∨ w = (recOf x).rpos) :
    w.edge < C.model.W.n ∧ BandPos C C' Q w ∧
      (0 ≤ C.model.param Q w ∧ C.model.param Q w < 1) := by
  obtain ⟨hl, hr⟩ := hL.2.2.1 x hx
  rcases hw with rfl | rfl
  · exact ⟨hl.1, Or.inr ⟨x.1, rfl, hband x hx⟩, hl.2.1, hl.2.2.1⟩
  · exact ⟨hr.1, Or.inr ⟨x.1, rfl, hband x hx⟩, hr.2.1, hr.2.2.1⟩

theorem phi_injective : Function.Injective (phi C C') := fun _ _ e =>
  (stretchHomeo (bnd_nonneg (C := C) (C' := C')) (kk_pos (C := C) (C' := C'))).injective e

namespace Twin

variable (h : Twin C C')
include h

/-- The chords of the list in the model of `C'` are the stretched chords. -/
theorem toSet_rec (hband : InBand C C' Q L) (hL : C.model.ChordTriplesOK Q L)
 (hx : x ∈ L) :
    (recOf x).toSet C'.model Q = phi C C' '' (recOf x).toSet C.model Q := by
  obtain ⟨hl, -, hml⟩ := end_facts hband hL hx (Or.inl rfl)
  obtain ⟨hr, -, hmr⟩ := end_facts hband hL hx (Or.inr rfl)
  exact auto h.toSet_eq (hband x hx)

set_option hygiene false

local macro "obtain_x_2" : tactic => `(tactic| (
    obtain ⟨x, hx, hw⟩ := wposOf_mem hc
    obtain ⟨x', hx', hw'⟩ := wposOf_mem hc'
    obtain ⟨-, hb, hm⟩ := end_facts hband hL hx hw
    obtain ⟨-, hb', hm'⟩ := auto end_facts))

local macro "obtain_hl_3" : tactic => `(tactic| (
    obtain ⟨hl, hbl, hml⟩ := end_facts hband hL0 hx (Or.inl rfl)
    obtain ⟨hr, hbr, hmr⟩ := end_facts hband hL0 hx (Or.inr rfl)))

section
variable (hband : InBand C C' Q L) (hL : C.model.ChordTriplesOK Q L)
include hband hL

/-- **The chord list is valid for the twin chain.** -/
theorem chordTriplesOK :
    C'.model.ChordTriplesOK Q L := by
  have hL0 := hL
  obtain ⟨⟨-, hadm, -⟩, hnd, hatt, hh⟩ := hL
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hh⟩
  · refine ((List.finite_toSet L).image fun x => (recOf x).toSet C'.model Q).subset ?_
    grind
  · rintro_c_5
    obtain_hl_3
    rw [show (recOf x).toSet C'.model Q = hseg (Q.vtx x.1).2
        (stretch (bnd C C') (kk C C') (C.model.pos Q (recOf x).lpos).1)
        (stretch (bnd C C') (kk C C') (C.model.pos Q (recOf x).rpos).1) by
        unfold CRec.toSet
        rw [auto h.pos_eq, auto h.pos_eq]
        rfl]
    exact h.augChords_transfer (hband x hx) (hadm ⟨x, hx, rfl⟩)
  · grind [recOf, CRec.toSet]
  · rw [show L.map (fun x => (recOf x).toSet C'.model Q) =
        (L.map fun x => (recOf x).toSet C.model Q).map (image (phi C C')) by
        rw [map_map]
        exact map_congr_left fun x hx => auto h.toSet_rec]
    exact hnd.map (Set.image_injective.2 phi_injective)
  · intro x hx
    obtain_hl_3
    rw [CRec.Attached, auto h.toSet_rec]
    exact ⟨h.attach_transfer (fun z hz => hz.1) (h.pos_eq hl hbl hml) ((h.param_mem_iff hbl).2 hml)
        (h.param_eq_zero_iff hbl).symm (hatt x hx).1,
      h.attach_transfer (fun z hz => hz.1) (h.pos_eq hr hbr hmr) ((h.param_mem_iff hbr).2 hmr)
        (h.param_eq_zero_iff hbr).symm (hatt x hx).2⟩

/-- **The two chain models agree on the chord list.** -/
theorem keyCongr :
    KeyCongr C.model C'.model Q L where
  lt c c' hc hc' := by
    obtain_x_2
    exact auto h.key_lt_iff
  wt c c' hc hc' := by
    obtain_x_2
    exact auto h.arcWt_eq
  wt0 _ := by
    have hm : 0 ≤ C.model.param Q ⟨0, 0⟩ ∧ C.model.param Q ⟨0, 0⟩ < 1 := by
      simp [Model.param]
    exact h.arcWt_eq (Or.inl rfl) (Or.inl rfl) hm hm
  dir c _ := by
    rw [h.wa_eq, h.wb_eq]
    exact sig_lt_iff

end

end Twin

/-- The chord family of a normal form with chord list `L`. -/
theorem F_eq_famOf {M : Model} {N : NF}
    (hmap : N.chords.map (fun r => (r.h, r.lp, r.rp)) = L) : N.F M Q = M.famOf Q L := by
  ext c
  constructor
  · rintro_r
    exact ⟨(r.h, r.lp, r.rp), hmap ▸ mem_map_of_mem hr, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← hmap] at hx
    obtain ⟨r, hr, rfl⟩ := mem_map.1 hx
    exact ⟨r, hr, rfl⟩

/-- A comparator-sorted event order exists. -/
theorem exists_sorted (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) :
    ∃ E : List ℕ, E.Perm (List.range (2 * L.length)) ∧ E.Pairwise (M.codeLe Q L) := by
  classical
  have : Std.Total (M.codeLe Q L) := ⟨codeLe_total M Q L⟩
  have : IsTrans ℕ (M.codeLe Q L) := ⟨fun _ _ _ => codeLe_trans M Q L⟩
  exact ⟨_, perm_insertionSort _ _, pairwise_insertionSort _ _⟩

/-- **Box transport of a band chord list** (B3′, per-chord form).  For twin chains of simple
hosts and a valid chord list of `C` in the band, the list is valid for `C'`, and bounded degree
and `γ`-semigranularity of its chord family transfer from `C` to `C'`. -/
theorem transport (h : Twin C C') (hP : C.P.Simple) (hP' : C'.P.Simple)
    (hband : InBand C C' Q L) (hL : C.model.ChordTriplesOK Q L)
    (hd : C.model.DegLe (C.model.famOf Q L) d)
    (hγ : C.model.Semigranular (C.model.famOf Q L) γ) :
    C'.model.ChordTriplesOK Q L ∧
      C'.model.DegLe (C'.model.famOf Q L) d ∧
      C'.model.Semigranular (C'.model.famOf Q L) γ := by
  have hL' := h.chordTriplesOK hband hL
  have hK := h.keyCongr hband hL
  obtain ⟨E, hperm, hsort⟩ := exists_sorted C.model Q L
  obtain ⟨hN, hmap, -⟩ := isNF_goodModel (auto Or.inl) hL hperm hsort
  obtain ⟨hN', -⟩ := isNF_goodModel (auto Or.inl) hL' hperm (hK.sorted hperm hsort)
  rw [auto hK.buildNF_eq] at hN'
  have e2 := F_eq_famOf (M := C'.model) (Q := Q) hmap
  rw [← F_eq_famOf (M := C.model) (Q := Q) hmap] at hd hγ
  rw [← e2]
  exact ⟨hL', IsNFRec.transfer hN hN' hd hγ⟩
