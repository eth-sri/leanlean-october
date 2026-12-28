module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopRC
public import Chazelle.Core.RestoreTShot

/-!
# The sweep (WP-D), stage 2: mathematics for the per-origin step (part 4)

* `h6_of_abs`: a position strictly inside the height band at height code `0` is a tour position;
* `onCB_not_dom_left/right`: points of `C₁`, `C₂` or of the box are off the domain of `C`;
* `far_free`: the far end of a chord sees the origin back;
* `win_only2`, `win_min`: the first hit of `C` from the candidates of `C₁` and `C₂`;
* `right_v_pos`, `right_top_pos`, `top_not_left`: the origins of the shared and top codes in the
  walk of `C₂`;
* `parent_key_iff`: the parent of a shared or top chord from the keys of the walk of `C₂`.
-/

namespace Chazelle.Core

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
@[expose] public section

namespace SweepStop

open Sweep

variable {z a : Point} {σ τ₂ τ₁ τ : ℝ} {P : Polygon} {N : NF} {i b p h : ℕ}

variable {J : Merge.Junction}

/-- **Height code `0` strictly inside the height band** is a tour position. -/
theorem h6_of_abs (C : Chain) (Q : Polygon) {x : WPos}
    (hy : |(C.model.pos Q x).2| < C.radius) (h0 : x.hgt = 0) : 6 ≤ x.edge := by
  obtain ⟨e, h⟩ := x
  subst h0
  by_contra hlt
  push Not at hlt
  rw [show C.model.pos Q ⟨e, 0⟩ = C.model.W.vtx e by
      show Polygon.sidePt _ e (C.model.param Q ⟨e, 0⟩) = _
      grind [Polygon.sidePt, Model.param], Restore.chain_box_vtx_abs C hlt] at hy
  grind

/-- Points of `C₁` or of the box are off the domain of `C`. -/
theorem onCB_not_dom_left (h : J.left.OnCB z) : z ∉ J.whole.dom := by
  intro hd
  have hb := J.whole.dom_subset_box hd
  rcases_h
  · exact J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset h)
  · have := hb.1; grind [Merge.Junction.left, Merge.Junction.whole, Chain.radius]
  · have := hb.2; grind [Merge.Junction.left, Merge.Junction.whole, Chain.radius]

/-- Points of `C₂` or of the box are off the domain of `C`. -/
theorem onCB_not_dom_right (h : J.right.OnCB z) : z ∉ J.whole.dom := by
  intro hd
  have hb := J.whole.dom_subset_box hd
  rcases_h
  · exact J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset h)
  · have := hb.1; grind [Merge.Junction.right, Merge.Junction.whole, Chain.radius]
  · have := hb.2; grind [Merge.Junction.right, Merge.Junction.whole, Chain.radius]

/-- **The far end sees the origin back.** -/
theorem far_free (C : Chain) (ha : a.2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hf : C.FreeAt a σ) : C.FreeAt (farPt C a σ) (-σ) := by
  obtain ⟨hT, -, hin⟩ := auto Merge.hit_of_freeAt C
  filter_upwards_Ioo_mem_nhdsGT
  unfold farPt
  rw [Sweep.rayPt_back]
  grind

section
variable (ha : a.2 ≤ J.right.top.2) (hσ : σ = 1 ∨ σ = -1) (hf : J.whole.FreeAt a σ)
include ha hσ hf

/-- **Only the candidate of `C₂`**: without a first hit of `C₁` it is the first hit of `C`. -/
theorem win_only2
    (hno : ¬ (J.left.FreeAt a σ ∧ a.2 ≤ J.left.top.2))
    (h2 : τ₂ = J.right.hitParam a σ) : τ₂ = J.whole.hitParam a σ := by
  rcases hit_cases ha hσ with h | ⟨h1, h⟩
  · grind
  · exact absurd ⟨free_left hf h1, h1⟩ hno

/-- **The nearer candidate** is the first hit of `C`. -/
theorem win_min
    (h1 : 0 < τ₁) (h1o : J.left.OnCB (rayPt a σ τ₁))
    (h1g : J.left.FreeAt a σ ∧ a.2 ≤ J.left.top.2 → τ₁ = J.left.hitParam a σ)
    (h2 : 0 < τ₂) (h2o : J.right.OnCB (rayPt a σ τ₂)) (h2g : τ₂ = J.right.hitParam a σ)
    (hτ : τ = τ₁ ∨ τ = τ₂) (hτ1 : τ ≤ τ₁) (hτ2 : τ ≤ τ₂) : τ = J.whole.hitParam a σ := by
  refine hit_min hσ (le_trans ha J.right_top_le) hf (L := {τ₁, τ₂}) ?_ ?_ ?_ ?_
  · grind [onCB_not_dom_left, onCB_not_dom_right]
  · rcases hit_cases ha hσ with h | ⟨hl, h⟩
    · grind
    · rw [h, ← h1g ⟨free_left hf hl, hl⟩]; grind
  all_goals grind

end

/-! ## The origins in the walk of `C₂` -/

theorem right_v_pos (Q : Polygon) :
    J.right.model.pos Q ⟨6 + J.right.tpos 0, 0⟩ = J.shared := by
  show Polygon.sidePt _ _ (J.right.model.param Q ⟨6 + J.right.tpos 0, 0⟩) = _
  rw [show J.right.model.param Q ⟨6 + J.right.tpos 0, 0⟩ = 0 from rfl,
    Chazelle.Chain.sidePt_zero, vtx_tpos' J.right (Nat.zero_le _), J.right_vertex_zero]

theorem right_top_pos (Q : Polygon) : J.right.model.pos Q ⟨6, 0⟩ = J.right.top := by
  show Polygon.sidePt _ _ (J.right.model.param Q ⟨6, 0⟩) = _
  exact (sidePt_top_copies J.right).1

/-- The top of `C₂` is off `C₁` unless it is the shared vertex. -/
theorem top_not_left (hP : J.P.Simple) (ht : J.right.topIdx ≠ 0) : J.right.top ∉ J.left.set :=
  J.right_vertex_not_mem_left hP (Nat.pos_of_ne_zero ht) J.right.topIdx_le

/-! ## The parent of a shared or top chord -/

section
variable (hN : J.right.model.IsNF P.sheared N) (hi : i < N.nChords)
include hN hi

/-- The point of the end `1 - b` of a chord record. -/
theorem endPos_pt
    (hb : b ≤ 1) :
    J.right.model.pos P.sheared (endPos N i (1 - b)) =
      (if b = 1 then Merge.lend ((N.chord i).toSet J.right.model P.sheared)
        else Merge.rend ((N.chord i).toSet J.right.model P.sheared)) := by
  have hj : 2 * i + (1 - b) < 2 * N.nChords := by omega
  obtain ⟨hEO, -⟩ := endOrigin_eq J hN hj
  grind [Merge.Junction.endOrigin]

/-- The attachment of a chord record at its end. -/
theorem endPos_attach
    (s : ℕ) :
    J.right.model.W.SideAttach ((N.chord i).toSet J.right.model P.sheared)
      (endPos N i s).edge (J.right.model.param P.sheared (endPos N i s)) := by
  have hA := hN.2.2.1 i hi
  unfold endPos; split_ifs
  · exact hA.1
  · exact hA.2

end

/-- **The parent of a shared or top chord**: the chord record `i` contains the chord of `a` in the
direction of code `b` iff its end `1 - b` has the key of the arrival position of `a` in the walk
of `C₂`. -/
theorem parent_key_iff (hP : J.P.Simple)
    (hN : J.right.model.IsNF P.sheared N) (haR : a ∈ J.right.set)
    (hb : b ≤ 1) (hf : J.whole.FreeAt a (dirOf b))
    (hA : Arrival J.right.model.W a (-dirOf b) p (J.right.model.param P.sheared ⟨p, h⟩))
 (hi : i < N.nChords) :
    J.right.model.key P.sheared (endPos N i (1 - b)) =
        J.right.model.key P.sheared ⟨p, h⟩ ↔
      J.whole.shoot a (dirOf b) ⊆ (N.chord i).toSet J.right.model P.sheared := by
  have hc := chord_mem (M := J.right.model) (Q := P.sheared) hi
  have hAt := endPos_attach hN hi (1 - b)
  have hpt := auto endPos_pt
  have hiff := auto parent_vt_iff hN.1.2.1
  set c := (N.chord i).toSet J.right.model P.sheared with hcdef
  unfold Model.key
  constructor
  · intro hk
    obtain ⟨he, ht⟩ := Chazelle.Chain.sideKey_inj hAt.2.1 hAt.2.2.1 hA.2.1 hA.2.2.1 hk
    have hpa : J.right.model.pos P.sheared (endPos N i (1 - b)) = a := by
      show Polygon.sidePt _ _ _ = _
      rw [he, ht]; exact hA.2.2.2.1
    grind
  · intro hsub
    have hend := hiff.1 hsub
    -- the chord is the chord of `C₂` seen from `a`
    obtain ⟨y, l, r, hH, -, heq, hl, hr⟩ := Merge.augChords_spec (hN.1.2.1 hc)
    have hay := J.right.snd_le_top_of_mem_set haR
    have hA' := attach_of_origin hP hay (fun hd => J.right.not_mem_set_of_mem_dom hd haR) (dirOf_cases' b) (free_right hf hay) hA
    rw [← show c = J.right.shoot a (dirOf b) by
        rcases hend with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · rw [dirOf_one, ← h, hl, heq]; exact Merge.hseg_eq_shoot J.right hH
        · rw [dirOf_zero, ← h, hr, heq]; exact Merge.hseg_eq_shoot_neg J.right hH] at hA'
    obtain ⟨e1⟩ := (FactsChain.walkAx J.right hP).attach_unique (hN.1.2.1 hc) hAt hA' (by rw [show J.right.model.W.sidePt (endPos N i (1 - b)).edge
        (J.right.model.param P.sheared (endPos N i (1 - b))) = a by
                                                                 show J.right.model.pos P.sheared (endPos N i (1 - b)) = a
                                                                 grind, hA.2.2.2.1])
    grind
