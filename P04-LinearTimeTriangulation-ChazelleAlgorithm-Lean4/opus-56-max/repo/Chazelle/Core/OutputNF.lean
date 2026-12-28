module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OutputWalk

/-!
# WP-N, part 3: chord records of a normal form of the full interior map

For the geometry polygon `Q` (simple, distinct heights) and a valid normal form `N` of the full
visibility map of the interior model `M = interiorModel Q`, whose chord records have their
height vertex `h < n` (see the report: `IsNF` does not bound `h`):

* a chord record describes a horizontal chord of `Q` at the height of vertex `h`, from the
  point of walk position `lpos` to that of `rpos` (`rec_hchord`);
* an end of the chord is the vertex `h` exactly when its walk edge starts at `h`
  (`pos_vtx`); otherwise it lies inside the edge `inp p` of `Q` carried by its walk edge `p`
  (`pos_open`).
-/

namespace Chazelle.Core.OutNF

open Set Filter Topology Chazelle.Visibility
open Chazelle.Mountain (TrapData)
open Chazelle.Jordan (simple_vtx_inj succIdx_lt)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext point_ext_iff)
open OutWalk

@[expose] public section

variable {p h k e f r : ℕ} {t a b : ℝ} {c : Set Point} {z : Point}

variable {Q : Polygon}

/-! ## Walk positions of the interior model -/

section
variable (hp : p < Q.n)
include hp

/-- The start of walk edge `p` of the interior model. -/
theorem wa_eq :
    Q.interiorModel.wa p = Q.vtx (wv Q.revOf Q.n p) := walk_vtx Q hp

/-- The end of walk edge `p` of the interior model. -/
theorem wb_eq :
    Q.interiorModel.wb p = Q.vtx (wv Q.revOf Q.n (nxt Q.n p)) := walk_succ Q hp

end

section
variable (hQ : Q.Simple) (hdh : Q.DistinctHeights) (hp : p < Q.n)
include hQ hdh hp

/-- Walk edges are not horizontal (distinct heights). -/
theorem walk_nonhoriz :
    (Q.interiorModel.wa p).2 ≠ (Q.interiorModel.wb p).2 := by
  rw [wa_eq hp, wb_eq hp]
  have hn3 := hQ.1
  refine hdh _ _ (wv_lt hp) (wv_lt (nxt_lt hp)) fun h => ?_
  grind [wv]

/-- The parameter of a walk position at the height of a vertex. -/
theorem param_eq (h : ℕ) :
    Q.interiorModel.param Q ⟨p, h + 1⟩ =
      ((Q.vtx h).2 - (Q.interiorModel.wa p).2) /
        ((Q.interiorModel.wb p).2 - (Q.interiorModel.wa p).2) := by
  grind [Model.param]

/-- A walk position at the height of vertex `h` is at that height. -/
theorem pos_snd (h : ℕ) :
    (Q.interiorModel.pos Q ⟨p, h + 1⟩).2 = (Q.vtx h).2 := by
  grind [walk_nonhoriz, Model.pos, Model.param]

/-- **A walk position at the height of the start vertex of its walk edge is that vertex.** -/
theorem pos_vtx
    (hh : wv Q.revOf Q.n p = h) : Q.interiorModel.pos Q ⟨p, h + 1⟩ = Q.vtx h := by
  grind [wa_eq, Model.pos, Model.param]

/-- Otherwise the parameter is not zero. -/
theorem param_ne_zero
    (hh : h < Q.n) (hne : wv Q.revOf Q.n p ≠ h) : Q.interiorModel.param Q ⟨p, h + 1⟩ ≠ 0 := by
  rw [param_eq hQ hdh hp]
  refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 (Ne.symm (walk_nonhoriz hQ hdh hp)))
  rw [wa_eq hp]
  exact hdh h _ hh (wv_lt hp) (Ne.symm hne)

end

/-- **A walk position with parameter in `(0, 1)` lies inside the edge of `Q` carried by its walk
edge.** -/
theorem pos_open (hp : p < Q.n) {x : WPos} (hx : x.edge = p)
    (ht : Q.interiorModel.param Q x ∈ Ioo 0 1) :
    ∃ t ∈ Ioo 0 1, Q.interiorModel.pos Q x =
      lerp (Q.vtx (inp Q.revOf Q.n p)) (Q.vtx ((inp Q.revOf Q.n p + 1) % Q.n)) t := by
  simp only [Model.pos]
  rw [hx, wa_eq hp, wb_eq hp, ← nxt_eq (inp_lt (b := Q.revOf) hp)]
  rcases wv_inp (b := Q.revOf) hp with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · grind
  · rw [h1, h2, Geometry.lerp_symm]
    grind

/-! ## Chord records -/

variable {N : NF}

/-- A chord record in range is a member of the chord list. -/
theorem chord_mem (hk : k < N.nChords) : N.chord k ∈ N.chords := by
  unfold NF.chord
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  grind

/-- The chord of a record is a chord of `Q`. -/
theorem rec_chords (hfull : N.F Q.interiorModel Q = Q.interiorModel.Full)
    (hk : k < N.nChords) : (N.chord k).toSet Q.interiorModel Q ∈ chords Q := by
  grind [chord_mem, Polygon.interiorModel, NF.F]

/-- The walk edges of a record are walk edges and its parameters are in `[0, 1)`. -/
theorem rec_attach (hN : Q.interiorModel.IsNF Q N) (hk : k < N.nChords) :
    (N.chord k).lp < Q.n ∧ (N.chord k).rp < Q.n ∧
      0 ≤ Q.interiorModel.param Q (N.chord k).lpos ∧
      Q.interiorModel.param Q (N.chord k).lpos < 1 ∧
      0 ≤ Q.interiorModel.param Q (N.chord k).rpos ∧
      Q.interiorModel.param Q (N.chord k).rpos < 1 := by
  obtain ⟨hl, hr⟩ := hN.2.2.1 k hk
  exact ⟨(walk_n Q) ▸ hl.1, (walk_n Q) ▸ hr.1, hl.2.1, hl.2.2.1, hr.2.1, hr.2.2.1⟩

/-- **The chord of a record is a horizontal chord** at the height of its vertex, between the
points of its two walk positions. -/
theorem rec_hchord (hQ : Q.Simple) (hfull : N.F Q.interiorModel Q = Q.interiorModel.Full)
 (hk : k < N.nChords) :
    IsHChord Q (Q.vtx (N.chord k).h).2 (Q.interiorModel.pos Q (N.chord k).lpos).1
      (Q.interiorModel.pos Q (N.chord k).rpos).1 := by
  obtain ⟨v, σ, hv, hσ, hdir, hS, hch⟩ := chords_spec hQ (rec_chords hfull hk)
  obtain ⟨e1⟩ := Merge.hseg_inj hch.lt.le (show hseg (Q.vtx v).2 (min (Q.vtx v).1 (chordEnd Q v σ).1) (max (Q.vtx v).1 (chordEnd Q v σ).1)
      = hseg (Q.vtx (N.chord k).h).2 (Q.interiorModel.pos Q (N.chord k).lpos).1
        (Q.interiorModel.pos Q (N.chord k).rpos).1 by
      rw [← chordSet_eq_hseg, ← hS]; rfl)
  grind

/-- The chord of a record as a horizontal segment. -/
theorem rec_toSet (k : ℕ) : (N.chord k).toSet Q.interiorModel Q =
    hseg (Q.vtx (N.chord k).h).2 (Q.interiorModel.pos Q (N.chord k).lpos).1
      (Q.interiorModel.pos Q (N.chord k).rpos).1 := rfl

/-! ## Regions of the full interior map -/

/-- The regions of the full interior map are the regions of the visibility map. -/
theorem model_regions (hfull : N.F Q.interiorModel Q = Q.interiorModel.Full) :
    Q.interiorModel.regions (N.F Q.interiorModel Q) = regions Q := by
  rw [hfull]; rfl

/-- Just below a point of the open top side, the points are in the region. -/
theorem below_top (D : TrapData Q) {x : ℝ} (hx1 : Q.edgeX D.i D.y₂ < x)
    (hx2 : x < Q.edgeX D.j D.y₂) :
    ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → ((x, D.y₂ - ε)) ∈ D.region := by
  obtain ⟨ε₁, hε₁, h⟩ := Metric.eventually_nhds_iff.1 (D.isTrap.near_top hx1 hx2)
  refine ⟨ε₁, hε₁, fun ε hε hε' => h ?_ (by grind)⟩
  rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_self, abs_zero]
  grind

/-- The end of a record at walk position `(p, h + 1)` whose walk edge does not start at `h`
lies inside the edge `inp p` of `Q`, hence is not a vertex. -/
theorem rec_end_open (hQ : Q.Simple) (hdh : Q.DistinctHeights) (hp : p < Q.n)
    (hh : h < Q.n) (hne : wv Q.revOf Q.n p ≠ h)
    (ht0 : 0 ≤ Q.interiorModel.param Q ⟨p, h + 1⟩)
    (ht1 : Q.interiorModel.param Q ⟨p, h + 1⟩ < 1) :
    ∃ t ∈ Ioo 0 1, Q.interiorModel.pos Q ⟨p, h + 1⟩ =
      lerp (Q.vtx (inp Q.revOf Q.n p)) (Q.vtx ((inp Q.revOf Q.n p + 1) % Q.n)) t :=
  pos_open hp rfl ⟨lt_of_le_of_ne ht0 (Ne.symm (param_ne_zero hQ hdh hp hh hne)), ht1⟩

/-- An end of a record inside an edge `e` of `Q`, lying on edge `f`, forces `e = f`. -/
theorem edge_eq_of_open (hQ : Q.Simple) (he : e < Q.n) (hf : f < Q.n)
    (ht : t ∈ Ioo 0 1) (hmem : lerp (Q.vtx e) (Q.vtx ((e + 1) % Q.n)) t ∈ Q.edge f) :
    e = f := by
  by_contra hne
  exact Chazelle.Jordan.simple_openEdge_not_mem_other hQ he ht hf (Ne.symm hne) hmem

set_option hygiene false

local macro "rw_hD" : tactic => `(tactic| (
    rw [hD] at hzU
    obtain ⟨k, hk, hkc⟩ := auto exists_rec
    obtain ⟨h1, h2, -⟩ := chord_facts hQ hdh hN hfull hh hcorr hsides hregs hr D hD hk))

local macro "refine_edge_eq_of_open" : tactic => `(tactic| (
    refine edge_eq_of_open hQ he D.isTrap.hi ht ?_
    rw [← hpt]
    change Q.interiorModel.pos Q (N.chord k).lpos ∈ _
    exact D.isTrap.mem_edgeL (by grind) (by grind)
      (by grind)))

local macro "refine_edge_eq_of_open_2" : tactic => `(tactic| (
    refine edge_eq_of_open hQ he D.isTrap.hj ht ?_
    rw [← hpt]
    change Q.interiorModel.pos Q (N.chord k).rpos ∈ _
    exact D.isTrap.mem_edgeR (by grind) (by grind)
      (by grind)))

local macro "have_hp_3" : tactic => `(tactic| (
    have hp := pos_vtx H.simple H.dh (rec_attach H.nf ((((H.regs r hr).1 k).1 hk).1)).1 (hall k hk)
    grind [CRec.lpos]))

local macro "have_hp_4" : tactic => `(tactic| (
    have hp := pos_vtx H.simple H.dh (rec_attach H.nf ((((H.regs r hr).1 k).1 hk).1)).2.1 (hall k hk)
    grind [CRec.rpos]))

local macro "obtain_t" : tactic => `(tactic| (
    obtain ⟨t, ht, hpt⟩ := rec_end_open hQ hdh hlp hhk hne hl0 hl1
    have he := inp_lt (b := Q.revOf) hlp
    rcases hl with hl | hl))

local macro "obtain_t_2" : tactic => `(tactic| (
    obtain ⟨t, ht, hpt⟩ := rec_end_open hQ hdh hrp hhk hne hr0 hr1
    have he := inp_lt (b := Q.revOf) hrp
    rcases hr' with hr' | hr'))

/-- **The chord records of a region.**  Every exit chord of the region `reg r = D.region` is at
its top (`dn = r`, vertex `top`) or at its bottom (`dn ≠ r`, vertex `bot`); an end of it whose
walk edge does not start at its vertex lies on the left side edge (left end) or on the right
side edge (right end). -/
theorem chord_facts (hQ : Q.Simple) (hdh : Q.DistinctHeights) (hN : Q.interiorModel.IsNF Q N)
    (hfull : N.F Q.interiorModel Q = Q.interiorModel.Full)
    (hh : ∀ k, k < N.nChords → (N.chord k).h < Q.n) {reg : ℕ → Set Point}
    (hcorr : RegionCorr Q.interiorModel Q N reg)
    (hsides : ChordSidesOK Q.interiorModel Q N reg) (hregs : RegionsOK Q.interiorModel Q N reg)
 (hr : r < N.nRegions) (D : TrapData Q) (hD : D.region = reg r)
    (hk : k ∈ (N.region r).chords) :
    ((N.chord k).dn = r → (N.chord k).h = D.top) ∧ ((N.chord k).dn ≠ r → (N.chord k).h = D.bot) ∧
      (wv Q.revOf Q.n (N.chord k).lp ≠ (N.chord k).h →
        inp Q.revOf Q.n (N.chord k).lp = D.i) ∧
      (wv Q.revOf Q.n (N.chord k).rp ≠ (N.chord k).h →
        inp Q.revOf Q.n (N.chord k).rp = D.j) := by
  obtain ⟨hkN, z, ⟨hzc, hzD⟩, hzU⟩ := ((hregs r hr).1 k).1 hk
  rw [← hD] at hzU
  have hhk := hh k hkN
  obtain ⟨hlp, hrp, hl0, hl1, hr0, hr1⟩ := rec_attach hN hkN
  have hch := rec_hchord hQ hfull hkN
  have hzc' := hzc
  rw [rec_toSet] at hzc'
  obtain ⟨hup, hdn, hside⟩ := hsides k hkN
  obtain ⟨ε₀, hε₀⟩ := hside z hzc hzD
  have hregQ : ∀ s, s < N.nRegions → reg s ∈ regions Q := fun s hs => by
    rw [← model_regions hfull]; exact hcorr.1 s hs
  have_hy12
  have hposl : (Q.interiorModel.pos Q (N.chord k).lpos).2 = (Q.vtx (N.chord k).h).2 :=
    pos_snd hQ hdh hlp _
  have hposr : (Q.interiorModel.pos Q (N.chord k).rpos).2 = (Q.vtx (N.chord k).h).2 :=
    pos_snd hQ hdh hrp _
  rcases OutGeom.touch_cases hQ D (rec_chords hfull hkN) hzc hzD hzU with ⟨hz2, hz1, hz3⟩ | ⟨hz2, hz1, hz3⟩
  · -- a top chord
    have hhy := hzc'.1.symm.trans hz2
    have htop := OutGeom.vtx_eq_top hdh D hQ hhk hhy
    have hdnr : (N.chord k).dn = r := by
      obtain ⟨ε₁, hε₁⟩ := below_top D hz1 hz3
      set ε := min ε₀ ε₁ / 2 with hεd
      have_hε0_2
      rcases regions_eq_or_disjoint (hregQ _ hdn) (hregQ _ hr) with he | he
      · exact hcorr.2.1 _ _ hdn hr he
      grind
    rw [hhy] at hch
    obtain ⟨-, hl, -, hr'⟩ := OutGeom.top_chord_ends hQ hdh D hch (by grind) hzD hz1 hz3
    refine ⟨fun _ => htop, by omega, fun hne => ?_, fun hne => ?_⟩
    · obtain_t
      · refine_edge_eq_of_open
      · exfalso
        refine Chazelle.Jordan.simple_openEdge_ne_vtx hQ he ht (D.top_lt hQ) ?_
        grind [CRec.lpos]
    · obtain_t_2
      · refine_edge_eq_of_open_2
      · exfalso
        refine Chazelle.Jordan.simple_openEdge_ne_vtx hQ he ht (D.top_lt hQ) ?_
        grind [CRec.rpos]
  · -- a bottom chord
    have hhy := hzc'.1.symm.trans hz2
    have hbot := OutGeom.vtx_eq_bot hdh D hQ hhk hhy
    have hdnr : (N.chord k).dn ≠ r := by
      intro hdr
      have e1 : ((z.1, z.2 - ε₀ / 2) : Point) ∈ reg (N.chord k).dn :=
        by grind
      rw [hdr, ← hD] at e1
      have := e1.1
      grind
    rw [hhy] at hch
    obtain ⟨-, hl, -, hr'⟩ := OutGeom.bot_chord_ends hQ hdh D hch (by grind) hzD hz1 hz3
    refine ⟨by omega, fun _ => hbot, fun hne => ?_, fun hne => ?_⟩
    · obtain_t
      · refine_edge_eq_of_open
      · exfalso
        refine Chazelle.Jordan.simple_openEdge_ne_vtx hQ he ht (D.bot_lt hQ) ?_
        grind [CRec.lpos]
    · obtain_t_2
      · refine_edge_eq_of_open_2
      · exfalso
        refine Chazelle.Jordan.simple_openEdge_ne_vtx hQ he ht (D.bot_lt hQ) ?_
        grind [CRec.rpos]

/-- A chord of `Q` touching the region `reg r` is the chord of a record listed by the region. -/
theorem exists_rec (hfull : N.F Q.interiorModel Q = Q.interiorModel.Full) {reg : ℕ → Set Point}
    (hregs : RegionsOK Q.interiorModel Q N reg) (hr : r < N.nRegions)
 (hc : c ∈ chords Q) (hzc : z ∈ c)
    (hzD : z ∈ Q.filled \ Q.boundary) (hzU : z ∈ closure (reg r)) :
    ∃ k ∈ (N.region r).chords, (N.chord k).toSet Q.interiorModel Q = c := by
  have hcF : c ∈ N.F Q.interiorModel Q := by grind [Polygon.interiorModel]
  obtain ⟨rc, hrc, rfl⟩ := hcF
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hrc
  have hck : N.chord k = N.chords[k] := by
    grind [NF.chord]
  refine ⟨k, ((hregs r hr).1 k).2 ⟨hk, z, ⟨?_, hzD⟩, hzU⟩, by grind⟩
  grind

section
variable (hQ : Q.Simple) (hdh : Q.DistinctHeights) (hN : Q.interiorModel.IsNF Q N)
  (hfull : N.F Q.interiorModel Q = Q.interiorModel.Full)
  (hh : ∀ k, k < N.nChords → (N.chord k).h < Q.n)
include hQ hdh hN hfull hh

/-- A chord at the top height touching the region is the chord of a top record of it. -/
theorem top_chord_rec
    {reg : ℕ → Set Point}
    (hcorr : RegionCorr Q.interiorModel Q N reg)
    (hsides : ChordSidesOK Q.interiorModel Q N reg) (hregs : RegionsOK Q.interiorModel Q N reg)
 (hr : r < N.nRegions) (D : TrapData Q) (hD : D.region = reg r)
 (hc : c ∈ chords Q) (hab : IsHChord Q D.y₂ a b)
    (hcab : c = hseg D.y₂ a b) (hzc : z ∈ c)
    (hzD : z ∈ Q.filled \ Q.boundary) (hzU : z ∈ closure D.region) :
    ∃ k ∈ (N.region r).chords, (N.chord k).dn = r ∧ (N.chord k).h = D.top ∧
      (Q.interiorModel.pos Q (N.chord k).lpos).1 = a ∧
      (Q.interiorModel.pos Q (N.chord k).rpos).1 = b := by
  rw_hD
  have hkN := (((hregs r hr).1 k).1 hk).1
  rw [hcab, rec_toSet] at hkc
  obtain ⟨e1, e2⟩ := Merge.hseg_inj hab.lt.le hkc.symm
  by_cases hdn : (N.chord k).dn = r
  · grind
  · exfalso
    rw [h2 hdn, D.bot_snd hQ] at e1
    exact absurd e1.symm (D.isTrap.bot_lt.trans D.isTrap.lt_top).ne

/-- A chord at the bottom height touching the region is the chord of a bottom record of it. -/
theorem bot_chord_rec
    {reg : ℕ → Set Point}
    (hcorr : RegionCorr Q.interiorModel Q N reg)
    (hsides : ChordSidesOK Q.interiorModel Q N reg) (hregs : RegionsOK Q.interiorModel Q N reg)
 (hr : r < N.nRegions) (D : TrapData Q) (hD : D.region = reg r)
 (hc : c ∈ chords Q) (hab : IsHChord Q D.y₁ a b)
    (hcab : c = hseg D.y₁ a b) (hzc : z ∈ c)
    (hzD : z ∈ Q.filled \ Q.boundary) (hzU : z ∈ closure D.region) :
    ∃ k ∈ (N.region r).chords, (N.chord k).dn ≠ r ∧ (N.chord k).h = D.bot ∧
      (Q.interiorModel.pos Q (N.chord k).lpos).1 = a ∧
      (Q.interiorModel.pos Q (N.chord k).rpos).1 = b := by
  rw_hD
  rw [hcab, rec_toSet] at hkc
  obtain ⟨e1, e2⟩ := Merge.hseg_inj hab.lt.le hkc.symm
  by_cases hdn : (N.chord k).dn = r
  · exfalso
    rw [h1 hdn, D.top_snd hQ] at e1
    exact absurd e1 (D.isTrap.bot_lt.trans D.isTrap.lt_top).ne
  grind

end

/-! ## Region summaries -/

/-- The hypotheses on the geometry polygon, the normal form and its region correspondence. -/
structure RegCtx (Q : Polygon) (N : NF) (reg : ℕ → Set Point) : Prop where
  simple : Q.Simple
  dh : Q.DistinctHeights
  nf : Q.interiorModel.IsNF Q N
  full : N.F Q.interiorModel Q = Q.interiorModel.Full
  hlt : ∀ k, k < N.nChords → (N.chord k).h < Q.n
  corr : RegionCorr Q.interiorModel Q N reg
  sides : ChordSidesOK Q.interiorModel Q N reg
  regs : RegionsOK Q.interiorModel Q N reg

variable {reg : ℕ → Set Point}

section
variable (H : RegCtx Q N reg) (hr : r < N.nRegions) (D : TrapData Q) (hD : D.region = reg r)
include H hr hD

/-- `chord_facts` under the bundled hypotheses. -/
theorem RegCtx.facts
    (hk : k ∈ (N.region r).chords) :
    ((N.chord k).dn = r → (N.chord k).h = D.top) ∧ ((N.chord k).dn ≠ r → (N.chord k).h = D.bot) ∧
      (wv Q.revOf Q.n (N.chord k).lp ≠ (N.chord k).h →
        inp Q.revOf Q.n (N.chord k).lp = D.i) ∧
      (wv Q.revOf Q.n (N.chord k).rp ≠ (N.chord k).h →
        inp Q.revOf Q.n (N.chord k).rp = D.j) :=
  chord_facts H.simple H.dh H.nf H.full H.hlt H.corr H.sides H.regs hr D hD hk

/-- **No top record: the top side is empty.** -/
theorem RegCtx.no_top
    (hno : ∀ k ∈ (N.region r).chords, (N.chord k).dn ≠ r) :
    Q.edgeX D.j D.y₂ ≤ Q.edgeX D.i D.y₂ := by
  by_contra hlt; by_cases hL : (Q.vtx D.top).1 ≠ Q.edgeX D.i D.y₂
  · obtain ⟨c, hc, b, hab, hcab, z, hzc, hzD, hzU⟩ :=
      OutGeom.exists_top_chord_left H.simple H.dh D hL
    obtain ⟨k, hk, hdn, -⟩ := auto top_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides H.regs
      hr D
    grind
  · obtain ⟨c, hc, a, hab, hcab, z, hzc, hzD, hzU⟩ :=
      auto OutGeom.exists_top_chord_right H.simple H.dh D
    obtain ⟨k, hk, hdn, -⟩ := auto top_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides H.regs
      hr D
    grind

/-- **No bottom record: the bottom side is empty.** -/
theorem RegCtx.no_bot
    (hno : ∀ k ∈ (N.region r).chords, (N.chord k).dn = r) :
    Q.edgeX D.j D.y₁ ≤ Q.edgeX D.i D.y₁ := by
  by_contra hlt; by_cases hL : (Q.vtx D.bot).1 ≠ Q.edgeX D.i D.y₁
  · obtain ⟨c, hc, b, hab, hcab, z, hzc, hzD, hzU⟩ :=
      OutGeom.exists_bot_chord_left H.simple H.dh D hL
    obtain ⟨k, hk, hdn, -⟩ := auto bot_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides H.regs
      hr D
    grind
  · obtain ⟨c, hc, a, hab, hcab, z, hzc, hzD, hzU⟩ :=
      auto OutGeom.exists_bot_chord_right H.simple H.dh D
    obtain ⟨k, hk, hdn, -⟩ := auto bot_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides H.regs
      hr D
    grind

/-- **All left ends at vertices: the top and bottom vertices are at the left corners.** -/
theorem RegCtx.all_left
    (hall : ∀ k ∈ (N.region r).chords, wv Q.revOf Q.n (N.chord k).lp = (N.chord k).h) :
    (Q.vtx D.top).1 = Q.edgeX D.i D.y₂ ∧ (Q.vtx D.bot).1 = Q.edgeX D.i D.y₁ := by
  constructor
  · by_contra hL
    obtain ⟨c, hc, b, hab, hcab, z, hzc, hzD, hzU⟩ :=
      OutGeom.exists_top_chord_left H.simple H.dh D hL
    obtain ⟨k, hk, -, hh, hl, -⟩ := auto top_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides
      H.regs hr D
    have_hp_3
  · by_contra hL
    obtain ⟨c, hc, b, hab, hcab, z, hzc, hzD, hzU⟩ :=
      OutGeom.exists_bot_chord_left H.simple H.dh D hL
    obtain ⟨k, hk, -, hh, hl, -⟩ := auto bot_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides
      H.regs hr D
    have_hp_3

/-- **All right ends at vertices: the top and bottom vertices are at the right corners.** -/
theorem RegCtx.all_right
    (hall : ∀ k ∈ (N.region r).chords, wv Q.revOf Q.n (N.chord k).rp = (N.chord k).h) :
    (Q.vtx D.top).1 = Q.edgeX D.j D.y₂ ∧ (Q.vtx D.bot).1 = Q.edgeX D.j D.y₁ := by
  constructor
  · by_contra hL
    obtain ⟨c, hc, a, hab, hcab, z, hzc, hzD, hzU⟩ :=
      OutGeom.exists_top_chord_right H.simple H.dh D hL
    obtain ⟨k, hk, -, hh, -, hl⟩ := auto top_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides
      H.regs hr D
    have_hp_4
  · by_contra hL
    obtain ⟨c, hc, a, hab, hcab, z, hzc, hzD, hzU⟩ :=
      OutGeom.exists_bot_chord_right H.simple H.dh D hL
    obtain ⟨k, hk, -, hh, -, hl⟩ := auto bot_chord_rec H.simple H.dh H.nf H.full H.hlt H.corr H.sides
      H.regs hr D
    have_hp_4

end

/-- The two ends of a record are not both at its vertex. -/
theorem RegCtx.not_both (H : RegCtx Q N reg) (hkN : k < N.nChords)
    (hl : wv Q.revOf Q.n (N.chord k).lp = (N.chord k).h)
    (hr : wv Q.revOf Q.n (N.chord k).rp = (N.chord k).h) : False := by
  have e1 : (Q.interiorModel.pos Q (N.chord k).lpos).1 = (Q.vtx (N.chord k).h).1 :=
    congrArg Prod.fst (pos_vtx H.simple H.dh (rec_attach H.nf hkN).1 hl)
  have e2 : (Q.interiorModel.pos Q (N.chord k).rpos).1 = (Q.vtx (N.chord k).h).1 :=
    congrArg Prod.fst (pos_vtx H.simple H.dh (rec_attach H.nf hkN).2.1 hr)
  have := (rec_hchord H.simple H.full hkN).lt
  grind
