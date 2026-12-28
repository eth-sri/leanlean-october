module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvMap3
public import Chazelle.Core.SweepIoLocal

/-!
# The sweep (WP-D), stages 2–3: the ends of the chords of `N₂` (mathematics)

The detection origins of stage 3 and the wall ends of stage 2 are the ends of the chords of the
normal form `N₂` (`endOrigin`), read at the walk positions `lpos`, `rpos` of the chord records.

* `endPos`, `endOrigin_eq`: the end `j % 2` of chord `j / 2` is the point of its record position;
* `pos_mem_set_iff`, `pos_vertex`, `pos_ne_vertex`: a (normalised) position of a chain model lies
  on the chain iff it is a tour position (or the last copy of the top); at height code `0` it is
  the vertex `sideIdx (e - 6)`; inside a tour edge it is no vertex.
-/

namespace Chazelle.Core

@[expose] public section

open Set WalkEmbed

namespace Sweep

section Ends

variable {Q : Polygon} {N : NF} {k j : ℕ}

/-- The walk position of the end `s` of chord `k` (the left end for `s = 0`). -/
def endPos (N : NF) (k s : ℕ) : WPos := if s = 0 then (N.chord k).lpos else (N.chord k).rpos

/-- The far end of the end `s` of chord `k`. -/
def farEnd (N : NF) (k s : ℕ) : WPos := if s = 0 then (N.chord k).rpos else (N.chord k).lpos

/-- **The ends of a chord record are the ends of its chord.** -/
theorem rec_ends {C : Chain} (hN : C.model.IsNF Q N)
    (hk : k < N.nChords) :
    ∃ y a b, a < b ∧ (N.chord k).toSet C.model Q = Visibility.hseg y a b ∧
      C.model.pos Q (N.chord k).lpos = (a, y) ∧ C.model.pos Q (N.chord k).rpos = (b, y) ∧
      (Q.vtx (N.chord k).h).2 = y := by
  obtain ⟨y, a, b, hH, -, heq, -⟩ := Merge.augChords_spec (show _ ∈ C.augChords from hN.1.2.1 (by
      refine_chord
      grind))
  obtain ⟨h1, h2, h3⟩ := rec_pos_ends (hN.2.2.1 k hk) heq hH.lt
  exact ⟨y, a, b, hH.lt, heq, h1, h2, h3⟩

set_option hygiene false

local macro "obtain_y_5" : tactic => `(tactic| (
    obtain ⟨y, a, b, hab, heq, hl, hr, -⟩ := rec_ends hN (show j / 2 < N.nChords by omega)))

section
variable (J : Merge.Junction) (hN : J.right.model.IsNF Q N) (hj : j < 2 * N.nChords)
include hN hj

theorem endOrigin_eq :
    J.endOrigin Q N j = J.right.model.pos Q (endPos N (j / 2) (j % 2)) ∧
      (endDir j = 1 ↔ j % 2 = 0) := by
  obtain_y_5
  unfold Merge.Junction.endOrigin endDir endPos
  rw [heq]
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, Merge.lend_hseg hab.le, hl]; grind
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Merge.rend_hseg hab.le, hr]
    grind

/-- The far end of an end is the other end of the chord. -/
theorem farOrigin_eq :
    (if j % 2 = 0 then Merge.rend ((N.chord (j / 2)).toSet J.right.model Q)
      else Merge.lend ((N.chord (j / 2)).toSet J.right.model Q)) =
      J.right.model.pos Q (farEnd N (j / 2) (j % 2)) := by
  obtain_y_5
  unfold farEnd
  rw [heq]
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, Merge.rend_hseg hab.le, hr]
  · rw [ite_eq_right h, ite_eq_right h, Merge.lend_hseg hab.le, hl]

end

end Ends

section Classify

variable (C : Chain)

/-- **A position of a chain model lies on the chain** iff it is a tour position, or the last copy of
the top (normalised height code `0`). -/
theorem pos_mem_set_iff {Q : Polygon} {x : WPos}
    (hx : x.edge < C.model.W.n) (h0 : 0 ≤ C.model.param Q x)
    (h1 : C.model.param Q x < 1) (hnorm : x.hgt = 0 ↔ C.model.param Q x = 0) :
    C.model.pos Q x ∈ C.set ↔
      (6 ≤ x.edge ∧ x.edge ≤ 2 * C.m + 5) ∨ (x.edge = 2 * C.m + 6 ∧ x.hgt = 0) := by
  have hn := cm_n C
  show C.model.W.sidePt x.edge (C.model.param Q x) ∈ C.set ↔ _
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at hx ⊢
  constructor
  · intro hm
    rcases C.sideWalk_pos_cases C.sideBeta hx h0 with hb | ⟨i⟩
    · exact absurd hm (auto C.sideWalk_box_pt C.sideBeta).1
    grind
  · rintro (⟨h6⟩ | ⟨he⟩)
    · have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := x.edge - 6)
      grind
    · have := C.sideWalk_tour_pt_mem C.sideBeta
        le_rfl (by grind) h0 h1
      grind

/-- **A tour vertex**: at height code `0` the position `e` is the vertex `sideIdx (e - 6)`. -/
theorem pos_vertex {Q : Polygon} {x : WPos} (h6 : 6 ≤ x.edge) (he : x.edge ≤ 2 * C.m + 6)
    (h0 : x.hgt = 0) :
    C.model.pos Q x = C.vertex (C.sideIdx C.sideBeta (x.edge - 6)) := by
  obtain ⟨e, hgt⟩ := x
  simp only at h6 he h0
  subst h0
  show C.model.W.sidePt e (C.model.param Q ⟨e, 0⟩) = _
  rwd [show C.model.param Q ⟨e, 0⟩ = 0 from rfl, Chazelle.Chain.sidePt_zero, cm_W,
    show e = (e - 6) + 6 by omega, C.sideWalk_vtx_tour]
  rfl

/-- **Inside a tour edge** no position is a vertex of the chain. -/
theorem pos_ne_vertex (hP : C.P.Simple) {Q : Polygon} {x : WPos} (h6 : 6 ≤ x.edge)
    (he : x.edge ≤ 2 * C.m + 5) (h0 : 0 < C.model.param Q x)
    (h1 : C.model.param Q x < 1) (k : ℕ) : C.model.pos Q x ≠ C.vertex k := by
  obtain ⟨e, hgt⟩ := x
  simp only at h6 he
  show C.model.W.sidePt e (C.model.param Q ⟨e, hgt⟩) ≠ _
  rw [cm_W]
  obtain ⟨k', -, s, hs, hpt, -⟩ := auto C.sideTour_open C.sideBeta (i := e - 6) _
    (t := C.model.param Q ⟨e, hgt⟩)
  rw [show e - 6 + 6 = e by omega] at hpt
  rw [hpt]
  exact C.sideOpen_ne_vertex hP hs
