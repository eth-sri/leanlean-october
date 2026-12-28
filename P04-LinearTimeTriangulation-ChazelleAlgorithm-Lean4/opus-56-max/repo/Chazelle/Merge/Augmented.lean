module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Merge.Union
public import Chazelle.Merge.Removal

/-!
# Augmented chords of a chain and shooting along chords

Chazelle's submaps after a merge contain chords that "need not be incident upon any vertex of
`∂C`, hence the notion of augmented maps and submaps" (Remark 1, p. 507; augmented maps are
introduced on p. 493).  This file provides the augmented chords in the subchain model and the
elementary Euclidean operations on them used by the fusion (`Chazelle.Merge.Fusion`).

## Main definitions

* `lend c`, `rend c`: the left and right endpoints of a horizontal segment (`lend_hseg`,
  `rend_hseg`; `hseg_inj`: a nonempty `hseg` determines its parameters).
* `augChords C`: the horizontal chords of the domain `C.dom` (open part inside, endpoints off it)
  at heights `≤ C.top.2`.  Vertex chords are augmented chords (`chords_subset_augChords`).
* `FreeAt C p σ`: the initial part of the ray from `p` in direction `σ` is in the domain
  (`freeAt_vertex : FreeAt C (C.vertex k) σ ↔ C.DirFree k σ`).
* `shoot C p σ`: the chord seen from `p` in direction `σ` — the segment from `p` to the first
  point of `(C.dom)ᶜ` on the ray (`shoot_vertex : shoot C (C.vertex k) σ = C.chordSet k σ`).
* `throughChord C p`: the augmented chord through a point `p` of the domain.

## Main results

* `augChordSystem`: **every finite family of augmented chords is a `ChordSystem` of `C.dom`**
  (the endpoints are anchorable: `anchorable_left`, `anchorable_right`), hence
  `ncard_regionsIn_aug` (`k` chords, `k + 1` regions), `dual_isTree_aug`, and the removal API of
  `Chazelle.Merge.Removal` (`regionsIn_erase_aug`, `dualAdjIn_sdiff_iff_aug`).
* `hit_of_freeAt`, `shoot_mem_augChords`: shooting from a free point off the domain (possibly on
  the box perimeter) produces an augmented chord; `shoot_subset_pos`/`neg`: shooting along a
  segment whose far end is off the domain stays inside the segment; `hseg_eq_shoot`: every
  augmented chord is the shot from either of its endpoints.
* `throughChord_spec`, `throughChord_subset`: every point of the domain lies on an augmented chord,
  contained in any horizontal segment through the point with both ends off the domain.
* `finite_left_ends`, `finite_augChords_at`: **there are finitely many augmented chords at any
  given height** (their left ends are the left side of the box or right ends of the
  intersections of the chain edges with the line).
* `augChord_mem_region` (**regions are closed under visibility**, p. 502): the open part of an
  augmented chord not in a submap lies in one region of it, and its two endpoints in the
  closure of that region.
-/

namespace Chazelle.Merge

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd rayPt_zero continuous_rayPt hseg
  segment_horizontal_eq_hseg)
open Chazelle.Chain (IsHChordIn ChordSystem freeIn regionsIn mem_regionsIn openHSeg
  hseg_inter_eq_openHSeg isPreconnected_openHSeg openHSeg_nonempty mem_openHSeg_iff
  TouchesIn DualAdjIn)

/-! ### Horizontal segments and their endpoints -/

variable {y a b y' a' b' T σ : ℝ} {p : Point}

theorem fst_image_hseg (y a b : ℝ) : Prod.fst '' hseg y a b = Icc a b := by
  ext x
  constructor
  · grind [hseg]
  · rintro ⟨h1, h2⟩
    exact ⟨(x, y), ⟨rfl, h1, h2⟩, rfl⟩

section
variable (h : a ≤ b)
include h

/-- The heights of a nonempty horizontal segment. -/
theorem snd_image_hseg : Prod.snd '' hseg y a b = {y} := by
  ext t
  constructor
  · grind [hseg]
  · rintro rfl
    exact ⟨(a, t), ⟨rfl, le_rfl, h⟩, rfl⟩

/-- The left endpoint of a horizontal segment. -/
noncomputable def lend (c : Set Point) : Point := (sInf (Prod.fst '' c), sSup (Prod.snd '' c))

/-- The right endpoint of a horizontal segment. -/
noncomputable def rend (c : Set Point) : Point := (sSup (Prod.fst '' c), sSup (Prod.snd '' c))

/-- The left endpoint of `hseg y a b` (for `a ≤ b`) is `(a, y)`. -/
theorem lend_hseg : lend (hseg y a b) = (a, y) := by
  simp only [lend, fst_image_hseg, snd_image_hseg h, csInf_Icc h, csSup_singleton]

/-- The right endpoint of `hseg y a b` (for `a ≤ b`) is `(b, y)`. -/
theorem rend_hseg : rend (hseg y a b) = (b, y) := by
  simp only [rend, fst_image_hseg, snd_image_hseg h, csSup_Icc h, csSup_singleton]

end

/-- A nonempty horizontal segment determines its height and abscissae. -/
theorem hseg_inj (hab : a ≤ b) (h : hseg y a b = hseg y' a' b') :
    y = y' ∧ a = a' ∧ b = b' := by
  have hne : a' ≤ b' := by
    have : ((a, y) : Point) ∈ hseg y' a' b' := by grind [hseg]
    exact this.2.1.trans this.2.2
  grind [rend_hseg, lend_hseg]

/-- A rightward ray segment as an `hseg`. -/
theorem segment_rayPt_pos (p : Point) (hT : 0 ≤ T) :
    Chazelle.segment p (rayPt p 1 T) = hseg p.2 p.1 (p.1 + T) := by
  rw [auto segment_horizontal_eq_hseg, rayPt_fst, one_mul,
    min_eq_left (by linarith), max_eq_right (by linarith)]

/-- A leftward ray segment as an `hseg`. -/
theorem segment_rayPt_neg (p : Point) (hT : 0 ≤ T) :
    Chazelle.segment p (rayPt p (-1) T) = hseg p.2 (p.1 - T) p.1 := by
  rw [auto segment_horizontal_eq_hseg, rayPt_fst, neg_one_mul,
    min_eq_right (by linarith), max_eq_left (by linarith), ← sub_eq_add_neg]

/-! ### Augmented chords -/

/-- The **augmented chords** of a chain: horizontal chords of its domain (open part in the
domain, both endpoints off it) at heights not above the top of the chain. -/
def _root_.Chazelle.Chain.augChords (C : Chain) : Set (Set Point) :=
  {c | ∃ y a b, IsHChordIn C.dom y a b ∧ y ≤ C.top.2 ∧ c = hseg y a b}

/-- Vertex chords are augmented chords. -/
theorem chords_subset_augChords (C : Chain) : C.chords ⊆ C.augChords := by
  intro c hc
  obtain ⟨k, σ, hk, -, -, rfl, hh⟩ := C.chords_spec hc
  exact ⟨_, _, _, hh, C.vertex_snd_le_top hk, C.chordSet_eq_hseg k σ⟩

/-- Unpacking an augmented chord: its parameters and endpoints. -/
theorem augChords_spec {C : Chain} {c : Set Point} (hc : c ∈ C.augChords) :
    ∃ y a b, IsHChordIn C.dom y a b ∧ y ≤ C.top.2 ∧ c = hseg y a b ∧
      lend c = (a, y) ∧ rend c = (b, y) := by
  obtain ⟨y, a, b, h, hy, rfl⟩ := hc
  exact ⟨y, a, b, h, hy, rfl, lend_hseg h.lt.le, rend_hseg h.lt.le⟩

set_option hygiene false

local macro "right_le_antisymm" : tactic => `(tactic| (
    right; right; left
    refine le_antisymm ?_ (by
        by_contra hlt
        push Not at hlt
        exact hbox ⟨hlt, (C.dom_subset_box hmid).2⟩)
    by_contra hgt))

section
variable (C : Chain) (h : IsHChordIn C.dom y a b)
include h

/-- The left endpoint of a horizontal chord of the domain is anchorable. -/
theorem anchorable_left :
    C.Anchorable ((a, y)) := by
  have hmid := h.open_mem ((a + b) / 2) (by linarith [h.lt]) (by linarith [h.lt])
  by_cases hbox : ((a, y) : Point) ∈ Chain.box C.radius
  · have hnd := h.left_not
    rw [C.mem_dom_iff] at hnd
    grind [Chain.Anchorable]
  · right_le_antisymm
    push Not at hgt
    rcases lt_abs.1 hgt with h1 | h1
    · have := (C.dom_subset_box hmid).1
      rw [abs_lt] at this
      linarith [h.lt]
    · -- `a < -R`: a point of the open chord just right of `a` is outside the box
      have hx1 : a < (a + min b (-C.radius)) / 2 := by
        have : a < min b (-C.radius) := lt_min h.lt (by linarith)
        linarith
      have := (C.dom_subset_box (auto h.open_mem)).1
      grind

/-- The right endpoint of a horizontal chord of the domain is anchorable. -/
theorem anchorable_right :
    C.Anchorable ((b, y)) := by
  have hmid := h.open_mem ((a + b) / 2) (by linarith [h.lt]) (by linarith [h.lt])
  by_cases hbox : ((b, y) : Point) ∈ Chain.box C.radius
  · have hnd := h.right_not
    rw [C.mem_dom_iff] at hnd
    grind [Chain.Anchorable]
  · right_le_antisymm
    push Not at hgt
    rcases lt_abs.1 hgt with h1 | h1
    · have hx1 : a < (max a C.radius + b) / 2 := by
        have : max a C.radius < b := max_lt h.lt h1
        grind
      have := (C.dom_subset_box (auto h.open_mem)).1
      grind
    · have := (C.dom_subset_box hmid).1
      rw [abs_lt] at this
      linarith [h.lt]

end

/-- **Every finite family of augmented chords is a chord system of the domain.** -/
theorem augChordSystem (C : Chain) {F : Set (Set Point)} (hF : F ⊆ C.augChords)
    (hfin : F.Finite) : ChordSystem C.dom F where
  isOpen := C.isOpen_dom
  finite := hfin
  hchord := by
    grind [Chain.augChords]
  walk := by
    intro c hc z hz hzd
    obtain ⟨y, a, b, h, -, rfl⟩ := hF hc
    have hseg_eq : Chazelle.segment ((a, y) : Point) (b, y) = hseg y a b := by
      rw_segment_horizontal_eq_hseg
      grind [hseg]
    rw [← hseg_eq] at hz ⊢
    exact C.exists_walk_parity_flip (anchorable_left C h) (anchorable_right C h)
      (by exact h.lt.ne) hz hzd

/-! ### Removal in augmented submaps -/

/-! ### Shooting along a chord -/

/-- The initial part of the ray from `p` in direction `σ` lies in the domain. -/
def _root_.Chazelle.Chain.FreeAt (C : Chain) (p : Point) (σ : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] 0, rayPt p σ t ∈ C.dom

/-- The chord of `C` seen from `p` in direction `σ`: the segment from `p` to the first point of
`(C.dom)ᶜ` on the ray (Chazelle's "point of `∂C` seen by `p`"). -/
noncomputable def _root_.Chazelle.Chain.shoot (C : Chain) (p : Point) (σ : ℝ) : Set Point :=
  Chazelle.segment p (rayPt p σ (C.hitParam p σ))

section
variable (C : Chain)

/-- Shooting from a chain vertex gives its vertex chord. -/
theorem shoot_vertex (k : ℕ) (σ : ℝ) : C.shoot (C.vertex k) σ = C.chordSet k σ := rfl

/-- Freeness at a chain vertex is `DirFree`. -/
theorem freeAt_vertex (k : ℕ) (σ : ℝ) : C.FreeAt (C.vertex k) σ ↔ C.DirFree k σ :=
  Iff.rfl

/-- **The first hit from a free point** at height `≤ C.top.2` (the point may be on the box
perimeter). -/
theorem hit_of_freeAt (hp : p.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1) (h : C.FreeAt p σ) :
    0 < C.hitParam p σ ∧ rayPt p σ (C.hitParam p σ) ∉ C.dom ∧
      ∀ t, 0 < t → t < C.hitParam p σ → rayPt p σ t ∈ C.dom := by
  rw [hitParam_eq_rayHit C hp]
  obtain_u_4
  rw [mem_Ioi] at hu
  have hpos := lt_of_lt_of_le hu (le_rayHit hσ fun t ht1 ht2 => by
      exact ⟨C.dom_subset_box (hsub (by grind)), C.not_mem_set_of_mem_dom (hsub (by grind))⟩)
  obtain ⟨h1, h2⟩ := rayHit_spec (r := C.radius) C.isClosed_set p hσ
  have hsnd : ∀ t, (rayPt p σ t).2 ≤ C.top.2 := by grind
  refine ⟨hpos, (not_mem_dom_iff C (hsnd _)).2 (h2 hpos), fun t ht1 ht2 => ?_⟩
  by_contra hnd
  rcases (not_mem_dom_iff C (hsnd t)).1 hnd with h' | h'
  all_goals grind

/-- The chord seen from a free point off the domain is an augmented chord. -/
theorem shoot_mem_augChords (hp : p.2 ≤ C.top.2) (hnd : p ∉ C.dom)
 (hσ : σ = 1 ∨ σ = -1) (h : C.FreeAt p σ) : C.shoot p σ ∈ C.augChords := by
  obtain ⟨hpos, hend, hint⟩ := auto hit_of_freeAt C
  set T := C.hitParam p σ with hT
  rcases hσ with rfl | rfl
  · refine ⟨p.2, p.1, p.1 + T, ⟨by linarith, hnd, ?_, fun x hx1 hx2 => ?_⟩, hp,
      segment_rayPt_pos p hpos.le⟩
    · grind
    · have := hint (x - p.1) (by linarith) (by linarith)
      rwa [show rayPt p 1 (x - p.1) = ((x, p.2) : Point) by
          simp only [rayPt, one_mul, add_sub_cancel]] at this
  · refine ⟨p.2, p.1 - T, p.1, ⟨by linarith, ?_, hnd, fun x hx1 hx2 => ?_⟩, hp,
      segment_rayPt_neg p hpos.le⟩
    · grind
    · have := hint (p.1 - x) (by linarith) (by linarith)
      rwa [show rayPt p (-1) (p.1 - x) = ((x, p.2) : Point) by
          simp only [rayPt, neg_one_mul, neg_sub, add_sub_cancel]] at this

/-- Shooting rightwards from the left end of a segment whose right end is off the domain stays
inside the segment. -/
theorem shoot_subset_pos (hab : a < b)
    (hb : ((b, y)) ∉ C.dom) : C.shoot ((a, y)) 1 ⊆ hseg y a b := by
  have h := segment_rayPt_subset ((a, y) : Point) 1 (hitParam_nonneg C _ 1) (show C.hitParam ((a, y) : Point) 1 ≤ b - a by
      refine C.hitParam_le_of_not_mem_dom _ 1 (by linarith) ?_
      grind)
  rw [show Chazelle.segment ((a, y) : Point) (rayPt ((a, y) : Point) 1 (b - a)) = hseg y a b by
      grind [segment_rayPt_pos]] at h
  exact h

/-- Shooting leftwards from the right end of a segment whose left end is off the domain stays
inside the segment. -/
theorem shoot_subset_neg (hab : a < b)
    (ha : ((a, y)) ∉ C.dom) : C.shoot ((b, y)) (-1) ⊆ hseg y a b := by
  have h := segment_rayPt_subset ((b, y) : Point) (-1) (hitParam_nonneg C _ (-1)) (show C.hitParam ((b, y) : Point) (-1) ≤ b - a by
      refine C.hitParam_le_of_not_mem_dom _ (-1) (by linarith) ?_
      grind)
  rw [show Chazelle.segment ((b, y) : Point) (rayPt ((b, y) : Point) (-1) (b - a)) =
      hseg y a b by
      grind [segment_rayPt_neg]] at h
  exact h

/-! ### Vertex chords as shots -/

/-! ### The chord through a point, and finiteness of the chords at one height -/

/-- Every point of the (open) domain is free in every direction. -/
theorem freeAt_of_mem_dom (hp : p ∈ C.dom) (σ : ℝ) : C.FreeAt p σ := by
  exact nhdsWithin_le_nhds (((continuous_rayPt p σ).continuousAt).preimage_mem_nhds (by
      rw [rayPt_zero]; exact C.isOpen_dom.mem_nhds hp))

/-- The left end of a horizontal chord of the domain is free rightwards. -/
theorem freeAt_of_isHChordIn_left (h : IsHChordIn C.dom y a b) :
    C.FreeAt ((a, y)) 1 := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < b - a by linarith [h.lt])] with t ht
  have_e_2
  exact auto h.open_mem

/-- The right end of a horizontal chord of the domain is free leftwards. -/
theorem freeAt_of_isHChordIn_right (h : IsHChordIn C.dom y a b) :
    C.FreeAt ((b, y)) (-1) := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < b - a by linarith [h.lt])] with t ht
  have_e
  exact auto h.open_mem

/-- A horizontal chord of the domain is the chord shot from its left end. -/
theorem hseg_eq_shoot (h : IsHChordIn C.dom y a b) :
    hseg y a b = C.shoot ((a, y)) 1 := by
  unfold Chain.shoot
  rw [show C.hitParam ((a, y) : Point) 1 = b - a by
      refine C.hitParam_eq_of_first _ 1 (by linarith [h.lt]) ?_ fun s hs1 hs2 => ?_
      · rw [show rayPt ((a, y) : Point) 1 (b - a) = ((b, y) : Point) by
            grind]; exact h.right_not
      · have e : rayPt ((a, y) : Point) 1 s = ((a + s, y) : Point) := by grind
        exact h.open_mem _ (by linarith) (by linarith), segment_rayPt_pos _ (by linarith [h.lt])]
  grind

/-- A horizontal chord of the domain is the chord shot from its right end. -/
theorem hseg_eq_shoot_neg (h : IsHChordIn C.dom y a b) :
    hseg y a b = C.shoot ((b, y)) (-1) := by
  have hT : C.hitParam ((b, y) : Point) (-1) = b - a := by
    refine C.hitParam_eq_of_first _ (-1) (by linarith [h.lt]) ?_ fun s hs1 hs2 => ?_
    · rw [show rayPt ((b, y) : Point) (-1) (b - a) = ((a, y) : Point) by
          grind]; exact h.left_not
    · have e : rayPt ((b, y) : Point) (-1) s = ((b - s, y) : Point) := by
        grind
      exact h.open_mem _ (by linarith) (by linarith)
  unfold Chain.shoot
  rw [hT, segment_rayPt_neg _ (by linarith [h.lt])]
  grind
