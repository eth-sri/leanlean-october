module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseBoxTransfer

/-!
# WP-M (B3′, part 8): dropping the wall-to-wall chords

Finding M6 (option 1): before the box transport, the chords of a chain normal form with both
ends on the side walls of the box (walk edges `1` and `3`) are dropped (`dropWalls`).

* The remaining chord list is still valid (`chordTriplesOK_dropWalls`).
* Every remaining chord has an end on a walk edge other than a side wall; such an end lies on the
  chain, or at the top vertex (on the slit, since augmented chords are not above the top), so its
  height is in the fixed band of the box stretch of any twin chain (`inBand_dropWalls`).
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set List
open BuildRegions (crec)

variable {L L' : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ} {M : Model} {Q : Polygon} {t y : ℝ}

/-- A chord triple is **wall-to-wall**: both ends on the side walls (walk edges `1`, `3`) of the
box. -/
def WallRec (x : ℕ × ℕ × ℕ) : Prop := (x.2.1 = 1 ∨ x.2.1 = 3) ∧ (x.2.2 = 1 ∨ x.2.2 = 3)

instance (x : ℕ × ℕ × ℕ) : Decidable (WallRec x) := by unfold WallRec; infer_instance

/-- The chord list without its wall-to-wall chords. -/
def dropWalls (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := L.filter fun x => !decide (WallRec x)

theorem mem_dropWalls :
    x ∈ dropWalls L ↔ x ∈ L ∧ ¬ WallRec x := by
  simp [dropWalls]

/-- A sublist of a valid chord list is valid. -/
theorem chordTriplesOK_sublist
    (hs : L' <+ L) (hL : M.ChordTriplesOK Q L) : M.ChordTriplesOK Q L' := by
  obtain ⟨⟨hfin, hadm, hht⟩, hnd⟩ := hL
  have sub : {c | ∃ x ∈ L', c = (recOf x).toSet M Q} ⊆ {c | ∃ x ∈ L, c = (recOf x).toSet M Q} := by
    grind
  exact ⟨⟨hfin.subset sub, sub.trans hadm, by grind⟩,
    by grind⟩

theorem chordTriplesOK_dropWalls
    (hL : M.ChordTriplesOK Q L) : M.ChordTriplesOK Q (dropWalls L) :=
  chordTriplesOK_sublist filter_sublist hL

variable {C C' : Chain}

namespace Twin

variable (h : Twin C C')
include h

/-- **Heights at walk points off the side walls.**  A point of a walk edge other than a side wall
at a height `y` of the open box not above the top is in the fixed band. -/
theorem band_of_edge {e : ℕ} (he : e < (C.sideWalk C.sideBeta).n) (h1 : e ≠ 1) (h3 : e ≠ 3)
 (ht : 0 ≤ t ∧ t < 1) (hpy : ((C.sideWalk C.sideBeta).sidePt e t).2 = y)
    (hyt : y ≤ C.top.2) (hyR : |y| < C.radius) : |y| ≤ bnd C C' - 1 / 2 := by
  have_hn_7
  have htop := h.abs_le_of_mem C.top_mem_set
  have hbR : bnd C C' < C.radius := bnd_lt
  have htR : C.top.2 < C.radius := by grind
  have hR := abs_lt.1 hyR
  unfold Polygon.sidePt at hpy
  rw [Geometry.lerp_snd] at hpy
  rcases Nat.lt_or_ge e 6 with h6 | h6
  · rw [show (e + 1) % (C.sideWalk C.sideBeta).n = e + 1 by
        exact auto Nat.mod_eq_of_lt] at hpy
    interval_cases e
    · rw [C.sideWalk_vtx_zero, C.sideWalk_vtx_one] at hpy
      simp only [Chain.slitTop] at hpy
      linarith
    · omega
    · rw [C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hpy
      grind
    · omega
    · rw [C.sideWalk_vtx_four, C.sideWalk_vtx_five] at hpy
      simp only [Chain.slitTop] at hpy
      linarith
    · rw [C.sideWalk_vtx_five, C.sideWalk_vtx_six] at hpy
      simp only [Chain.slitTop] at hpy
      nlinarith
  · rcases Nat.lt_or_ge e (2 * C.m + 6) with h' | h'
    · rw [show (e + 1) % (C.sideWalk C.sideBeta).n = e + 1 by
          exact auto Nat.mod_eq_of_lt] at hpy
      have hb := abs_lerp_le (h.abs_le_of_mem (auto tour_mem C)) (h.abs_le_of_mem (auto tour_mem C (by omega : 6 ≤ e + 1))) ht.1 ht.2.le
      grind
    · have_he
      subst he'
      rw [C.sideWalk_vtx_wrap, walk_last] at hpy
      simp only [Chain.slitTop] at hpy
      have hy : y = C.top.2 := by nlinarith
      grind

section
variable (hL : C.model.ChordTriplesOK Q L)
include hL

/-- The height of a chord of a valid chord list of a chain, at an end off the side walls, is in
the fixed band. -/
theorem band_of_end
    (hx : x ∈ L) {w : WPos} (hw : w = (recOf x).lpos ∨ w = (recOf x).rpos)
    (h1 : w.edge ≠ 1) (h3 : w.edge ≠ 3) : |(Q.vtx x.1).2| ≤ bnd C C' - 1 / 2 := by
  obtain ⟨hl, hr⟩ := hL.2.2.1 x hx
  have hA : (C.sideWalk C.sideBeta).SideAttach ((recOf x).toSet C.model Q) w.edge
      (C.model.param Q w) := by rcases hw with rfl | rfl <;> assumption
  obtain ⟨hp, ht0, ht1, hmem, -⟩ := hA
  obtain ⟨y', a, b, hh, hyt, e⟩ := hL.1.2.1 ⟨x, hx, rfl⟩
  have hmem' := hmem
  rw [e] at hmem'
  have hy1 : ((C.sideWalk C.sideBeta).sidePt w.edge (C.model.param Q w)).2 =
      (Q.vtx x.1).2 := hmem.1
  have hy2 := hmem'.1
  have hR : |y'| < C.radius := (C.dom_subset_box (hh.open_mem ((a + b) / 2) (by linarith [hh.lt]) (by linarith [hh.lt]))).2
  grind [band_of_edge]

/-- **The chords off the side walls are in the band.** -/
theorem inBand_dropWalls : InBand C C' Q (dropWalls L) := by
  intro x hx
  obtain ⟨hx, hw⟩ := mem_dropWalls.1 hx
  unfold WallRec at hw
  by_cases hl : x.2.1 = 1 ∨ x.2.1 = 3
  · have hr : ¬ (x.2.2 = 1 ∨ x.2.2 = 3) := by omega
    rw [not_or] at hr
    exact lt_of_le_of_lt (h.band_of_end hL hx (Or.inr rfl) hr.1 hr.2) (by linarith)
  · rw [not_or] at hl
    exact lt_of_le_of_lt (h.band_of_end hL hx (Or.inl rfl) hl.1 hl.2) (by linarith)
