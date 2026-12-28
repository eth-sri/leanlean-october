module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks
public import Chazelle.Core.SweepIoRec
public import Chazelle.Core.SweepMachine5

/-!
# The sweep (WP-D), stage 2: the attachments of a chord seen from a point (mathematics)

For a point `a` off the domain of a chain `C` (not above its top) with a free direction `σ`, the
chord `e = shoot C a σ` runs from `a` to its far end `w = farPt C a σ`.

* `shoot_off_dom`: the points of `e` off the domain are `a` and `w`;
* `attach_of_origin`, `attach_of_far`: the arrival positions of `a` (direction `-σ`) and of `w`
  (direction `σ`) are attachments of `e`;
* `attach_cases`: every attachment of `e` is one of them;
* `lend_shoot`, `rend_shoot`: the ends of `e`;
* `aug_eq_of_lend`, `aug_eq_of_rend`: two augmented chords with the same left (right) end are
  equal (the dedupe of the stop list).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
namespace SweepStop

open Sweep

variable {σ s t δ ε : ℝ} {x a : Point} {e c c' : Set Point} {p : ℕ}

variable {C : Chain}

/-- **The far end of the chord seen from `a`** in the direction `σ`. -/
noncomputable def farPt (C : Chain) (a : Point) (σ : ℝ) : Point := rayPt a σ (C.hitParam a σ)

theorem dirOf_cases' (v : ℕ) : dirOf v = 1 ∨ dirOf v = -1 := by
  grind [dirOf]

theorem neg_cases (hσ : σ = 1 ∨ σ = -1) : -σ = 1 ∨ -σ = -1 := by
  grind

/-- The points of the ray up to the first hit lie on the chord. -/
theorem rayPt_mem_shoot (C : Chain) (a : Point) (σ : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ C.hitParam a σ) : rayPt a σ s ∈ C.shoot a σ := by
  unfold Chain.shoot
  rw [Geometry.mem_segment_iff_lerp]
  rcases hs0.lt_or_eq with hs0 | rfl
  · refine ⟨s / C.hitParam a σ, div_nonneg hs0.le (lt_of_lt_of_le hs0 hs).le, (div_le_one (lt_of_lt_of_le hs0 hs)).2 hs, ?_⟩
    grind
  grind

/-- The chord seen from `a` is the segment of the ray points up to the first hit. -/
theorem mem_shoot_iff (C : Chain) (a : Point) (_hσ : σ = 1 ∨ σ = -1)
    (hT : 0 ≤ C.hitParam a σ) :
    x ∈ C.shoot a σ ↔ ∃ s, 0 ≤ s ∧ s ≤ C.hitParam a σ ∧ x = rayPt a σ s := by
  constructor
  · intro hx
    unfold Chain.shoot at hx
    obtain ⟨u, hu0, hu1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
    refine ⟨u * C.hitParam a σ, mul_nonneg hu0 hT, by nlinarith, ?_⟩
    grind
  grind [rayPt_mem_shoot]

/-- **The points of the chord off the domain** are its two ends. -/
theorem shoot_off_dom (C : Chain) (ha : a.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1) (hf : C.FreeAt a σ) (hx : x ∈ C.shoot a σ)
    (hxD : x ∉ C.dom) : x = a ∨ x = farPt C a σ := by
  obtain ⟨hT, -, hin⟩ := auto Merge.hit_of_freeAt C
  grind [mem_shoot_iff, farPt]

/-- **The sector of an attachment** contains the direction of the chord from the position's point. -/
theorem sideLeft_of_attach {W : Polygon}
    (hA : W.SideAttach e p t) (hδ : δ = 1 ∨ δ = -1) (hε : 0 < ε)
    (hin : ∀ s, 0 < s → s < ε → rayPt (W.sidePt p t) δ s ∈ e) :
    sideLeft W p t (rayPt (W.sidePt p t) δ 1) := by
  obtain ⟨-, -, -, -, r, hr, hsec⟩ := hA
  set s := min (r / 2) (ε / 2) with hsdef
  have hs : 0 < s := by grind
  have hsr : s ≤ r / 2 := min_le_left _ _
  have hsε : s ≤ ε / 2 := min_le_right _ _
  exact (Sweep.sideLeft_rayPt_iff W p t δ one_pos hs).2 (auto hsec _ (hin s hs (by linarith)) _ (by rw [Sweep.dist_rayPt _ hδ hs.le]; linarith))

variable (hP : C.P.Simple)
include hP

section
variable (ha : a.2 ≤ C.top.2) (haD : a ∉ C.dom) (hσ : σ = 1 ∨ σ = -1) (hf : C.FreeAt a σ)
include ha haD hσ hf

/-- **The arrival position of the origin** (direction `-σ`) is an attachment of the chord. -/
theorem attach_of_origin
    (hA : Arrival C.model.W a (-σ) p t) : C.model.W.SideAttach (C.shoot a σ) p t := by
  obtain ⟨hp, ht0, ht1, hpt, hsec⟩ := hA
  rw [neg_neg] at hsec
  obtain ⟨hT, -⟩ := auto Merge.hit_of_freeAt C
  refine sideAttach_of_along C hP (auto Merge.shoot_mem_augChords C) hp ht0 ht1 hσ (by grind) ?_
  rw [hpt]
  filter_upwards_Ioo_mem_nhdsGT
  grind [rayPt_mem_shoot]

/-- **The arrival position of the far end** (direction `σ`) is an attachment of the chord. -/
theorem attach_of_far
    (hA : Arrival C.model.W (farPt C a σ) σ p t) :
    C.model.W.SideAttach (C.shoot a σ) p t := by
  obtain ⟨hp, ht0, ht1, hpt, hsec⟩ := hA
  obtain ⟨hT, -⟩ := auto Merge.hit_of_freeAt C
  refine sideAttach_of_along C hP (auto Merge.shoot_mem_augChords C) hp ht0 ht1 (neg_cases hσ) (by grind) ?_
  rw [hpt]
  filter_upwards_Ioo_mem_nhdsGT
  unfold farPt
  rw [Sweep.rayPt_back]
  grind [rayPt_mem_shoot]

end

/-- **Every attachment of the chord** is the arrival position of its origin or of its far end. -/
theorem attach_cases (ha : a.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1) (hf : C.FreeAt a σ)
    (hA : C.model.W.SideAttach (C.shoot a σ) p t) :
    (C.model.W.sidePt p t = a ∧ Arrival C.model.W a (-σ) p t) ∨
      (C.model.W.sidePt p t = farPt C a σ ∧
        Arrival C.model.W (farPt C a σ) σ p t) := by
  obtain ⟨hT, -⟩ := auto Merge.hit_of_freeAt C
  rcases shoot_off_dom C ha hσ hf hA.2.2.2.1 ((FactsChain.walkAx C hP).trace p hA.1 t hA.2.1 hA.2.2.1.le) with h | h
  · refine Or.inl ⟨h, hA.1, hA.2.1, hA.2.2.1, h, ?_⟩
    grind [sideLeft_of_attach, rayPt_mem_shoot]
  · refine Or.inr ⟨h, hA.1, hA.2.1, hA.2.2.1, h, ?_⟩
    have := sideLeft_of_attach hA (neg_cases hσ) hT fun s hs0 hs => by
      rw [h]; unfold farPt; rw [Sweep.rayPt_back]
      grind [rayPt_mem_shoot]
    grind

omit hP in
/-- The ends of the chord seen in the direction `1`. -/
theorem ends_shoot_pos (C : Chain) (hT : 0 ≤ C.hitParam a 1) :
    Merge.lend (C.shoot a 1) = a ∧ Merge.rend (C.shoot a 1) = farPt C a 1 := by
  unfold Chain.shoot farPt
  rw [Merge.segment_rayPt_pos a hT, Merge.lend_hseg (by linarith), Merge.rend_hseg (by linarith)]
  grind

omit hP in
/-- The ends of the chord seen in the direction `-1`. -/
theorem ends_shoot_neg (C : Chain) (hT : 0 ≤ C.hitParam a (-1)) :
    Merge.lend (C.shoot a (-1)) = farPt C a (-1) ∧ Merge.rend (C.shoot a (-1)) = a := by
  unfold Chain.shoot farPt
  rw [Merge.segment_rayPt_neg a hT, Merge.lend_hseg (by linarith), Merge.rend_hseg (by linarith)]
  grind

section
variable (hc : c ∈ C.augChords)
include hc

omit hP in
/-- **Two augmented chords with the same left end are equal.** -/
theorem aug_eq_of_lend
    (hc' : c' ∈ C.augChords) (h : Merge.lend c = Merge.lend c') : c = c' := by
  obtain ⟨y, a, b, hH, -, rfl, hl, -⟩ := Merge.augChords_spec hc
  obtain ⟨y', a', b', hH', -, rfl, hl', -⟩ := Merge.augChords_spec hc'
  rw [hl, hl'] at h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  rcases lt_trichotomy b b' with hb | rfl | hb
  · exact absurd (hH'.open_mem b hH.lt hb) hH.right_not
  · rfl
  · exact absurd (hH.open_mem b' hH'.lt hb) hH'.right_not

omit hP in
/-- **Two augmented chords with the same right end are equal.** -/
theorem aug_eq_of_rend
    (hc' : c' ∈ C.augChords) (h : Merge.rend c = Merge.rend c') : c = c' := by
  obtain ⟨y, a, b, hH, -, rfl, -, hr⟩ := Merge.augChords_spec hc
  obtain ⟨y', a', b', hH', -, rfl, -, hr'⟩ := Merge.augChords_spec hc'
  rw [hr, hr'] at h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  rcases lt_trichotomy a a' with ha | rfl | ha
  · exact absurd (hH.open_mem a' ha hH'.lt) hH'.left_not
  · rfl
  · exact absurd (hH'.open_mem a ha hH.lt) hH.left_not

omit hP in
/-- The ends of an augmented chord are distinct. -/
theorem lend_ne_rend : Merge.lend c ≠ Merge.rend c := by
  obtain ⟨y, a, b, hH, -, rfl, hl, hr⟩ := Merge.augChords_spec hc
  rw [hl, hr]
  intro h
  have := congrArg Prod.fst h
  linarith [hH.lt]
