module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM

/-!
# The sweep (WP-D), stage 2: the origins of the stop chords (mathematics)

A stop record `(e, h, kind, k, b)` names the chord `stopSet J Q N kind k b`, the chord of `C` seen
from the origin `stOrig J Q N kind k b` (the shared vertex, the end of chord `k` of `N₂` in the
direction `dirOf b`, or the top of `C₂`) in the direction `dirOf b` (`stopSet_eq`).

* `StOK`: the admissible codes (the end of a wall chord lies on a vertical side of the box);
* `stOrig_facts`: the origin is off the domain of `C`, not above the top of `C₂`, a point of `C`
  or of a vertical side of the box;
* `stop_mem`: a free direction gives a chord of `F₂⁺` that is a stop chord;
* `stop_complete`: every stop chord is the chord of some admissible code;
* `free_left`, `free_right`: freeness for `C` gives freeness for `C₁` and `C₂`;
* `hit_cases`, `hit_min`: the first hit of `C` is that of `C₂` or (not above the top of `C₁`)
  that of `C₁`, and the least of a set of candidates off the domain containing it.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace SweepStop

open Sweep SweepIo

variable {M : Model} {Q P : Polygon} {N : NF} {k s b kind : ℕ} {z a : Point} {σ τm : ℝ}
  {c e : Set Point}

variable {J : Merge.Junction}

/-- **The origin of a stop record.** -/
noncomputable def _root_.Chazelle.Merge.Junction.stOrig (J : Merge.Junction) (Q : Polygon) (N : NF) (kind k b : ℕ) : Point :=
  if kind = 0 then J.shared
  else if kind = 1 then J.endOrigin Q N (2 * k + (if dirOf b = 1 then 0 else 1))
  else J.right.top

theorem stopSet_eq (J : Merge.Junction) (Q : Polygon) (N : NF) (kind k b : ℕ) :
    J.stopSet Q N kind k b = J.whole.shoot (J.stOrig Q N kind k b) (dirOf b) := by
  unfold Merge.Junction.stopSet Merge.Junction.stOrig
  grind

theorem dirOf_one : dirOf 1 = 1 := by simp [dirOf]

theorem dirOf_zero : dirOf 0 = -1 := by simp [dirOf]

/-- **The admissible codes** of a stop record. -/
def StOK (_P : Polygon) (J : Merge.Junction) (N : NF) (kind k b : ℕ) : Prop :=
  kind ≤ 2 ∧ b ≤ 1 ∧ (kind = 1 → k < N.nChords ∧ (endPos N k (1 - b)).edge < 6) ∧
    (kind = 2 → J.right.topIdx ≠ 0)

/-- The chord records of a normal form are chords of its family. -/
theorem chord_mem (hk : k < N.nChords) :
    (N.chord k).toSet M Q ∈ N.F M Q := by
  refine_chord
  grind

/-- A position on a vertical side of the box has the abscissa `±R`. -/
theorem wall_abs (C : Chain) (Q : Polygon) {x : WPos} (h : x.edge = 1 ∨ x.edge = 3) :
    |(C.model.pos Q x).1| = C.radius := by
  show |(C.model.W.sidePt x.edge (C.model.param Q x)).1| = _
  obtain ⟨-, b1, -, b3, -⟩ := C.sidePt_box C.sideBeta (C.model.param Q x)
  rw [cm_W]
  rcases h with h | h
  · rw [h, b1]; rw [abs_neg, abs_of_pos C.radius_pos]
  · rw [h, b3]; rw [abs_of_pos C.radius_pos]

/-- A point with abscissa `±R` is off the chain. -/
theorem not_mem_set_of_abs (C : Chain) (h : |z.1| = C.radius) : z ∉ C.set := by
  intro hm
  have := (C.abs_le_coordBound_of_mem_set hm).1
  have := C.coordBound_lt_radius
  linarith

set_option hygiene false

local macro "rw_heq_3" : tactic => `(tactic| (
    rw [heq] at hpt
    have hyy := hpt.1
    have hboxy : |y| < J.right.radius := by
      exact (J.right.dom_subset_box (hH.open_mem ((l + r) / 2) (by linarith [hH.lt]) (by linarith [hH.lt]))).2))

local macro "refine_b_2" : tactic => `(tactic| (
    refine ⟨0, 0, b, ⟨by norm_num, hb, by grind⟩, ?_, ?_⟩
    all_goals grind [Merge.Junction.stopSet, Merge.Junction.stOrig]))

/-- **The end of a chord record off `C₂`**: its walk edge is below `6` (a vertical side of the
box), and conversely; the end is a position of the class of `convS`. -/
theorem end_off_iff
    (hN : J.right.model.IsNF P.sheared N) (hk : k < N.nChords) :
    PosClass J.right P.sheared (endPos N k s) ∧
    (J.right.model.pos P.sheared (endPos N k s) ∉ J.right.set ↔ (endPos N k s).edge < 6) := by
  have hA := hN.2.2.1 k hk
  have hatt : J.right.model.W.SideAttach ((N.chord k).toSet J.right.model P.sheared)
      (endPos N k s).edge (J.right.model.param P.sheared (endPos N k s)) := by
    unfold endPos; split_ifs
    · exact hA.1
    · exact hA.2
  obtain ⟨y, l, r, hH, hy, heq, -⟩ := Merge.augChords_spec (hN.1.2.1 (chord_mem hk))
  have hpt : J.right.model.pos P.sheared (endPos N k s) ∈
      (N.chord k).toSet J.right.model P.sheared := hatt.2.2.2.1
  rw_heq_3
  have hcl := auto posClass_of hatt.1 hatt.2.1 hatt.2.2.1
  refine ⟨hcl, ⟨fun hn => ?_, fun h6 => ?_⟩⟩
  · rcases hcl with (h | h) | ⟨h6, hlt⟩ | ⟨h6, hz⟩
    · omega
    · omega
    · exfalso; apply hn
      have hm := auto J.right.sideWalk_tour_pt_mem J.right.sideBeta (i := (endPos N k s).edge - 6) _
        _ hatt.2.1 hatt.2.2.1
      rwa [show (endPos N k s).edge - 6 + 6 = (endPos N k s).edge by omega] at hm
    · exfalso; apply hn
      have hm := J.right.sideWalk_tour_pt_mem J.right.sideBeta
        le_rfl (fun _ => rfl) le_rfl one_pos
      show J.right.model.W.sidePt _ _ ∈ _
      rw [cm_W, h6, hz]
      omega
  grind [PosClass, wall_abs, not_mem_set_of_abs]

/-! ## The origins -/

/-- The radius of the box of `C₂` is that of `C`. -/
theorem radius_right : J.right.radius = J.whole.radius := rfl

/-- The origin of a wall record is the end `1 - b` of the chord `k`. -/
theorem stOrig_wall (hN : J.right.model.IsNF Q N)
    (hk : k < N.nChords) (hb : b ≤ 1) :
    J.stOrig Q N 1 k b = J.right.model.pos Q (endPos N k (1 - b)) ∧
      ((b = 1 ∧ J.stOrig Q N 1 k b = Merge.lend ((N.chord k).toSet J.right.model Q)) ∨
        (b = 0 ∧ J.stOrig Q N 1 k b = Merge.rend ((N.chord k).toSet J.right.model Q))) := by
  have hj : 2 * k + (1 - b) < 2 * N.nChords := by omega
  obtain ⟨hEO, -⟩ := endOrigin_eq J hN hj
  have e2 : (2 * k + (1 - b)) % 2 = 1 - b := by omega
  rw [show (2 * k + (1 - b)) / 2 = k by omega, e2] at hEO
  have hs : J.stOrig Q N 1 k b = J.endOrigin Q N (2 * k + (1 - b)) := by
    grind [Merge.Junction.stOrig, dirOf]
  grind [Merge.Junction.endOrigin]

section
variable (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N) (hok : StOK P J N kind k b)
include hP hN hok

/-- **The facts of an origin**: off the domain of `C`, not above the top of `C₂`, strictly inside
the height band of the box, a point of `C` (shared vertex, top) or of a vertical side of the box
(wall ends). -/
theorem stOrig_facts :
    J.stOrig P.sheared N kind k b ∉ J.whole.dom ∧
      (J.stOrig P.sheared N kind k b).2 ≤ J.right.top.2 ∧
      |(J.stOrig P.sheared N kind k b).2| < J.whole.radius ∧
      (kind ≠ 1 → J.stOrig P.sheared N kind k b ∈ J.right.set) ∧
      (kind = 1 → |(J.stOrig P.sheared N kind k b).1| = J.whole.radius) := by
  obtain ⟨hk2, hb, hw, -⟩ := hok
  have hset : ∀ z ∈ J.right.set, z ∉ J.whole.dom ∧ z.2 ≤ J.right.top.2 ∧
      |z.2| < J.whole.radius := fun z hz =>
    ⟨fun hd => J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset hz),
      J.right.snd_le_top_of_mem_set hz, by
        exact lt_of_le_of_lt (J.right.abs_le_coordBound_of_mem_set hz).2
          J.right.coordBound_lt_radius⟩
  by_cases h1 : kind = 1
  · subst h1
    obtain ⟨hkN, h6⟩ := hw rfl
    obtain ⟨hcl⟩ := end_off_iff hN hkN (s := 1 - b)
    obtain ⟨hpos, -⟩ := auto stOrig_wall
    rw [hpos]
    have hx := wall_abs J.right P.sheared (show (endPos N k (1 - b)).edge = 1 ∨ (endPos N k (1 - b)).edge = 3 by
        grind [PosClass])
    -- the end lies on the chord: its height
    have hA := hN.2.2.1 k hkN
    obtain ⟨y, l, r, hH, hy, heq, -⟩ := Merge.augChords_spec (hN.1.2.1 (chord_mem (M := J.right.model) (Q := P.sheared) hkN))
    have hpt : J.right.model.pos P.sheared (endPos N k (1 - b)) ∈
        (N.chord k).toSet J.right.model P.sheared := (show J.right.model.W.SideAttach ((N.chord k).toSet J.right.model P.sheared)
        (endPos N k (1 - b)).edge (J.right.model.param P.sheared (endPos N k (1 - b))) by
        unfold endPos; split_ifs
        · exact hA.1
        · exact hA.2).2.2.2.1
    rw_heq_3
    refine ⟨fun hd => ?_, by grind, by rw [hyy, ← radius_right]; omega,
      by omega, fun _ => by rw [← radius_right]; omega⟩
    have hb' := (J.whole.dom_subset_box hd).1
    rw [← radius_right, hx] at hb'
    grind
  · have hmem : J.stOrig P.sheared N kind k b ∈ J.right.set := by
      unfold Merge.Junction.stOrig
      split_ifs
      · exact J.shared_mem_right
      · exact J.right.top_mem_set
    grind

/-- **The chord of an admissible code with a free direction** is a stop chord of `F₂⁺`. -/
theorem stop_mem
    (hf : J.whole.FreeAt (J.stOrig P.sheared N kind k b) (dirOf b)) :
    J.stopSet P.sheared N kind k b ∈ J.F₂plus (N.F J.right.model P.sheared) ∧
      StopChord2 J (N.F J.right.model P.sheared) (J.stopSet P.sheared N kind k b) := by
  rw [stopSet_eq]
  obtain ⟨hk2, hb, hw, -⟩ := hok
  have hσ := dirOf_cases' b
  by_cases h0 : kind = 0
  · subst h0
    have hv : J.stOrig P.sheared N 0 k b = J.whole.vertex J.m₁ := by
      unfold Merge.Junction.stOrig; rfl
    refine ⟨Or.inl (Or.inr ⟨dirOf b, hσ, (Merge.freeAt_vertex _ _ _).1 hf, rfl⟩),
      Or.inl (Or.inl ⟨dirOf b, hσ, hf, rfl⟩)⟩
  by_cases h1 : kind = 1
  · subst h1
    obtain ⟨hkN, h6⟩ := hw rfl
    obtain ⟨-, hiff⟩ := end_off_iff hN hkN (s := 1 - b)
    obtain ⟨hpos, hcase⟩ := auto stOrig_wall
    have hc := chord_mem (M := J.right.model) (Q := P.sheared) hkN
    have hoff : J.stOrig P.sheared N 1 k b ∉ J.right.set := by grind
    have ha : (dirOf b = 1 ∧ J.stOrig P.sheared N 1 k b =
          Merge.lend ((N.chord k).toSet J.right.model P.sheared)) ∨
        (dirOf b = -1 ∧ J.stOrig P.sheared N 1 k b =
          Merge.rend ((N.chord k).toSet J.right.model P.sheared)) := by
      rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨dirOf_one, h⟩
      · exact Or.inr ⟨dirOf_zero, h⟩
    exact ⟨auto shoot_end_mem, Or.inl (auto Or.inr)⟩
  · have h2 : kind = 2 := by omega
    subst h2
    have hv : J.stOrig P.sheared N 2 k b = J.whole.vertex (J.m₁ + J.right.topIdx) := by
      unfold Merge.Junction.stOrig; rwd [ite_eq_right, ite_eq_right, Merge.Junction.whole_vertex_add]
      rfl
    have hf' := hf
    rw [hv] at hf'
    refine ⟨Or.inr ⟨dirOf b, hσ, (Merge.freeAt_vertex _ _ _).1 hf', by rw [hv]; rfl⟩,
      Or.inr ⟨dirOf b, hσ, ?_, ?_⟩⟩
    all_goals grind [Merge.Junction.stOrig]

end

/-- A code `b ≤ 1` for a direction. -/
theorem code_of_dir (hσ : σ = 1 ∨ σ = -1) :
    ∃ b, b ≤ 1 ∧ dirOf b = σ := by
  grind [dirOf_one, dirOf_zero]

/-- A chord of a normal form is a chord record. -/
theorem chord_of_mem (hc : c ∈ N.F M Q) :
    ∃ k, k < N.nChords ∧ c = (N.chord k).toSet M Q := by
  obtain ⟨r, hr, rfl⟩ := hc
  obtain_k_3
  refine_k_2
  grind [NF.chord]

/-- **Every stop chord is the chord of an admissible code** with a free direction. -/
theorem stop_complete
    (hN : J.right.model.IsNF P.sheared N)
    (hs : StopChord2 J (N.F J.right.model P.sheared) e) :
    ∃ kind k b, StOK P J N kind k b ∧ J.whole.FreeAt (J.stOrig P.sheared N kind k b) (dirOf b) ∧
      e = J.stopSet P.sheared N kind k b := by
  rcases hs with (⟨σ, hσ, hf, rfl⟩ | ⟨c, hc, a, σ, ha, hoff, hf, rfl⟩) | ⟨σ, hσ, hf, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := code_of_dir hσ
    refine_b_2
  · obtain ⟨k, hk, rfl⟩ := chord_of_mem hc
    obtain ⟨b, hb, rfl⟩ := code_of_dir (show σ = 1 ∨ σ = -1 by grind)
    obtain ⟨hpos⟩ := auto stOrig_wall
    obtain ⟨-, hiff⟩ := end_off_iff hN hk (s := 1 - b)
    grind [stopSet_eq, StOK, dirOf]
  · obtain ⟨b, hb, rfl⟩ := code_of_dir hσ
    by_cases ht : J.right.topIdx = 0
    · have hv : J.right.top = J.shared := by
        show J.right.vertex J.right.topIdx = _
        rw [ht, ← Merge.Junction.whole_vertex_add, Nat.add_zero]; rfl
      refine_b_2
    · refine ⟨2, 0, b, ⟨le_rfl, hb, by omega, fun _ => ht⟩, ?_, ?_⟩
      all_goals grind [Merge.Junction.stopSet, Merge.Junction.stOrig]

/-! ## The first hit of `C` -/

section
variable (hf : J.whole.FreeAt a σ)
include hf

/-- **Freeness for `C`** gives freeness for `C₁` (not above its top). -/
theorem free_left (ha : a.2 ≤ J.left.top.2) :
    J.left.FreeAt a σ := by
  filter_upwards [hf] with t ht
  exact auto J.mem_left_dom_of_whole

/-- **Freeness for `C`** gives freeness for `C₂` (not above its top). -/
theorem free_right (ha : a.2 ≤ J.right.top.2) :
    J.right.FreeAt a σ := by
  filter_upwards [hf] with t ht
  exact auto J.mem_right_dom_of_whole

end

/-- **The first hit of `C`** is that of `C₂`, or (not above the top of `C₁`) that of `C₁`. -/
theorem hit_cases (ha : a.2 ≤ J.right.top.2) (hσ : σ = 1 ∨ σ = -1) :
    J.whole.hitParam a σ = J.right.hitParam a σ ∨
      (a.2 ≤ J.left.top.2 ∧ J.whole.hitParam a σ = J.left.hitParam a σ) := by
  rw [whole_hitParam_eq_min J (le_trans ha J.right_top_le) hσ, right_hitParam_eq J ha]
  by_cases h₁ : a.2 ≤ J.left.top.2
  · rw [left_hitParam_eq J h₁]
    grind
  · push Not at h₁
    left
    rw [rayHit_eq_empty_of_above J.left h₁, ← right_hitParam_eq J ha]
    apply min_eq_right
    exact csInf_le_csInf (Merge.rayHitSet_bddBelow _ _ _ _) (auto Merge.rayHitSet_nonempty)
      (by grind [Merge.rayHitSet])

/-- **The least candidate is the first hit**: candidates are positive parameters of points off
the domain of `C`, and the first hit is a candidate. -/
theorem hit_min (hσ : σ = 1 ∨ σ = -1) (ha : a.2 ≤ J.whole.top.2)
    (hf : J.whole.FreeAt a σ) {L : Set ℝ} (hL : ∀ τ ∈ L, 0 < τ ∧ rayPt a σ τ ∉ J.whole.dom)
    (hmem : J.whole.hitParam a σ ∈ L) (hτm : τm ∈ L) (hmin : ∀ τ' ∈ L, τm ≤ τ') :
    τm = J.whole.hitParam a σ := by
  obtain ⟨-, -, hin⟩ := auto Merge.hit_of_freeAt J.whole
  grind
