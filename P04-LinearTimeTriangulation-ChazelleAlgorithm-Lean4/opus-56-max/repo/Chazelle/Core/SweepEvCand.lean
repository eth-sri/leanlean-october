module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvMap3
public import Chazelle.Core.SweepEvStep

/-!
# The sweep (WP-D), stage 3: soundness of a candidate (mathematics)

A candidate of the event loop is the hit `w = rayPt a σ τ` in the model of `C₁` of the ray from
an end `a` of a chord `c ∈ S₂` (on `C₂`, not the shared vertex), along `c`.  If the hit is
genuine for `C₁` and strictly before the far end of `c`, the chord of `C` seen from `a` ends at
`w`, and its attachment there is the image (`mEdge`) of the arrival position of `w` in `M₁`.

* `right_hit_end`: the chord of `C₂` seen from an end of `c ∈ augChords C₂` is `c`;
* `whole_free_end`: the direction along `c` is free for `C`;
* `whole_hit_lt`, `whole_hit_right`: the first hit of `C` is the earlier of those of `C₁`, `C₂`;
* `cand_sound`: the attachment of the chord of `C` at the candidate.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)
namespace Sweep

variable {c : Set Point} {a : Point} {σ τ t : ℝ} {S₂ : Set (Set Point)}

variable {J : Merge.Junction}

/-- **The chord of `C₂` seen from an end** of an augmented chord `c`, along `c`: the direction is
free and the first hit is the far end (at distance the length of `c`). -/
theorem right_hit_end (hc : c ∈ J.right.augChords)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) :
    J.right.FreeAt a σ ∧ a.2 ≤ J.right.top.2 ∧
      0 < (Merge.rend c).1 - (Merge.lend c).1 ∧
      J.right.hitParam a σ = (Merge.rend c).1 - (Merge.lend c).1 ∧
      (Merge.lend c).2 = a.2 ∧ (Merge.rend c).2 = a.2 := by
  obtain ⟨y, l, r, hH, hy, -, hl, hr⟩ := Merge.augChords_spec hc
  rw [hl, hr]
  have hlr := hH.lt
  rcases_ha
  · rw [hl]
    refine ⟨Merge.freeAt_of_isHChordIn_left _ hH, hy, by grind, ?_, rfl, rfl⟩
    refine J.right.hitParam_eq_of_first _ 1 (by grind) ?_ fun s hs1 hs2 => ?_
    · rw [show rayPt ((l, y) : Point) 1 (r - l) = ((r, y) : Point) by
          grind]; exact hH.right_not
    · exact auto hH.open_mem _ (by linarith)
  · rw [hr]
    refine ⟨Merge.freeAt_of_isHChordIn_right _ hH, hy, by grind, ?_, rfl, rfl⟩
    refine J.right.hitParam_eq_of_first _ (-1) (by grind) ?_ fun s hs1 hs2 => ?_
    · rw [show rayPt ((r, y) : Point) (-1) (r - l) = ((l, y) : Point) by
          grind]; exact hH.left_not
    · exact auto hH.open_mem _ _ (by linarith)

section
variable (hP : J.P.Simple) (ha : a ∈ J.right.set) (hv : a ≠ J.shared)
include hP ha hv

/-- A point of `C₂` other than the shared vertex is off `C₁`. -/
theorem not_mem_left_of_right : a ∉ J.left.set := fun h => hv (by
  have : a ∈ J.left.set ∩ J.right.set := by grind
  rw [Merge.Junction.left_inter_right J hP] at this
  grind)

/-- **The direction along a chord of `C₂` from an end on `C₂`** (not the shared vertex) is free for
`C`. -/
theorem whole_free_end
    (hfree : J.right.FreeAt a σ) : J.whole.FreeAt a σ := by
  have ha₂ := J.right.snd_le_top_of_mem_set ha
  rw [freeAt_whole_iff J (J.whole.snd_le_top_of_mem_set (J.right_set_subset ha))]
  have hR₂ : J.right.radius = J.whole.radius := rfl
  filter_upwards [hfree, (show ∀ᶠ t in nhdsWithin 0 (Ioi 0), rayPt a σ t ∉ J.left.set by
      by_cases h₁ : a.2 ≤ J.left.top.2
      · filter_upwards [Merge.freeAt_of_mem_dom J.left (by
            by_contra hn
            rcases (Merge.not_mem_dom_iff J.left h₁).1 hn with hb | hs
            · exact hb (J.right.set_subset_box ha)
            grind [not_mem_left_of_right]) σ] with t ht
        intro hs
        exact J.left.not_mem_set_of_mem_dom ht hs
      · push Not at h₁
        exact Filter.Eventually.of_forall fun t hs => by
          have := J.left.snd_le_top_of_mem_set hs
          grind)] with t ht hl
  have hnd := (Merge.not_mem_dom_iff J.right (show (rayPt a σ t).2 ≤ J.right.top.2 by grind))
  grind

end

/-- **The first hit of `C`** when the genuine hit of `C₁` comes strictly before that of `C₂`. -/
theorem whole_hit_lt (ha₁ : a.2 ≤ J.left.top.2) (ha₂ : a.2 ≤ J.right.top.2)
    (hσ : σ = 1 ∨ σ = -1) (hg : Genuine J.left a σ τ)
    (hlt : τ < J.right.hitParam a σ) : J.whole.hitParam a σ = τ := by
  rw [whole_hitParam_eq_min J (le_trans ha₁ J.left_top_le) hσ, left_hitParam_eq J ha₁, right_hitParam_eq J ha₂, ((genuine_iff J.left ha₁ hσ).1 hg).2]
  grind

/-- **The first hit of `C`** when that of `C₂` is not later than that of `C₁` (or `a` is above
the top of `C₁`). -/
theorem whole_hit_right (ha₂ : a.2 ≤ J.right.top.2) (hσ : σ = 1 ∨ σ = -1)
    (h : a.2 ≤ J.left.top.2 → J.right.hitParam a σ ≤ J.left.hitParam a σ)
    (hbox : J.right.hitParam a σ ≤ Merge.rayHit J.whole.radius ∅ a σ) :
    J.whole.hitParam a σ = J.right.hitParam a σ := by
  rw [whole_hitParam_eq_min J (le_trans ha₂ J.right_top_le) hσ, right_hitParam_eq J ha₂]
  apply min_eq_right
  by_cases h₁ : a.2 ≤ J.left.top.2
  · rw [left_hitParam_eq J h₁]; grind
  · push Not at h₁
    rw [rayHit_eq_empty_of_above J.left h₁]
    omega

/-- **The chord seen from an end of a chord of `S₂`** belongs to `F₂⁺`. -/
theorem shoot_end_mem (hc : c ∈ S₂)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) (hfree : J.whole.FreeAt a σ) :
    J.whole.shoot a σ ∈ J.F₂plus S₂ := by
  grind [Merge.Junction.F₂plus, Merge.Junction.fusion]

theorem lerp_rayPt (a : Point) (σ τ s : ℝ) : lerp a (rayPt a σ τ) s = rayPt a σ (s * τ) := by
  grind

/-- **Soundness of a candidate.**  The hit `rayPt a σ τ` of `C₁`, genuine and strictly before the
far end of `c`, arriving at the `b₁`-offset `d` of the walk of `C₁` (a valid offset): the chord of
`C` seen from `a` belongs to `F₂⁺`, ends there, and is attached at `(mEdge d, t)`, on the `C₁`
part. -/
theorem cand_sound (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) (hc : c ∈ S₂)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) (haR : a ∈ J.right.set)
    (hv : a ≠ J.shared) (ha₁ : a.2 ≤ J.left.top.2) (hg : Genuine J.left a σ τ)
    (hlt : τ < (Merge.rend c).1 - (Merge.lend c).1) {d : ℕ}
    (hMV : d < E₁ J ∧ ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ) ∧
      ¬ (0 < J.lδ ∧ d = lL1 J ∧ t ≠ 0))
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ ((b₁ J + d) % J.left.model.W.n) t) :
    J.whole.FreeAt a σ ∧ J.whole.hitParam a σ = τ ∧ J.whole.shoot a σ ∈ J.F₂plus S₂ ∧
      J.whole.model.W.SideAttach (J.whole.shoot a σ) (mEdge J d) t ∧
      J.whole.model.W.sidePt (mEdge J d) t = rayPt a σ τ ∧
      J.oW ((mEdge J d) + t) = (Lst J) + ψ J d + t := by
  have_hσ_2
  obtain ⟨hfr, ha₂, -, hR, -⟩ := right_hit_end (hS₂ hc) ha
  have hfree := auto whole_free_end
  have hτ := hg.1
  have hhit := auto whole_hit_lt
  -- the hit point is in the open chord `c`, hence not the shared vertex
  have hwv : rayPt a σ τ ≠ J.shared := fun h =>
    J.right.not_mem_set_of_mem_dom (show rayPt a σ τ ∈ J.right.dom by
      obtain ⟨-, -, hdom⟩ := auto Merge.hit_of_freeAt J.right
      grind) (by rw [h]; exact J.shared_mem_right)
  obtain ⟨hS, hO⟩ := map_sound hP hσ hτ hhit ⟨hMV.1, hMV.2.1, hMV.2.2, fun ht => by
      have hpt := hA.2.2.2.1
      grind⟩ hA
  exact ⟨hfree, hhit, auto shoot_end_mem, hS, by
      have hnd : J.whole.model.W.sidePt (mEdge J d) t ∉ J.whole.dom :=
        (FactsChain.walkAx J.whole hP).trace _ hS.1 t hS.2.1 hS.2.2.1.le
      refine seg_end (show J.whole.model.W.sidePt (mEdge J d) t ∈
        Chazelle.segment a (rayPt a σ τ) by
          have := hS.2.2.2.1
          unfold Chain.shoot at this; grind) hnd (fun s hs => ?_) fun h => ?_
      · rw [lerp_rayPt]
        obtain ⟨-, -, hdom⟩ := Merge.hit_of_freeAt J.whole
          (le_trans ha₂ J.right_top_le) hσ hfree
        exact hdom _ (mul_pos hs.1 hτ) (by nlinarith [hs.2])
      · have := auto off_right_pt J hP hS₂ hS₂f hS.1 hS.2.1 hS.2.2.1
        have h2 : J.oW ((mEdge J d) + t) < Lst J := by
          exact_mod_cast this.2
        rw [hO] at h2
        linarith [hS.2.1], hO⟩
