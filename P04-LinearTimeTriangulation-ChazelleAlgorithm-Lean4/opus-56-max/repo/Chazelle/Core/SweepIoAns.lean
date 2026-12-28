module

public import Chazelle.Auto
public import Chazelle.Core.SweepIface

/-!
# The sweep (WP-D), answers: side-generic lemmas, candidates, records from arrival positions

The answer stage of the sweep computes, for every query point `z` and direction `σ`, a set of
**candidate hits** (shots at arc lists in the models of `C₁` and `C₂`, chord ends read from the
records, stop and table chords) and answers the earliest one.  This file collects the
side-generic facts the answer lemmas share.

* `sideChain_one`, `seesInWhole_hit`, `seesInWhole_notFree'`: `SeesInWhole` for either side,
  from the first hit of `C` and the record data (`RecordData`), or for a direction that is not
  free.
* `whole_firstHit_of_mem` (**the candidate principle**): a set of points of the ray, each off the
  domain of `C`, `C₁` or `C₂` (below the respective top), containing the exit point of `C`, has
  its first hit at the exit point.
* `whole_of_genuine_above₁`: above the top of `C₁` the first hit of `C` is the one of `C₂`.
* `recordData_of_arrival`: the record of the chord of `C` seen from `z` from the arrival
  positions of its two ends in the walk of `C` (any height code at the right height).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideLeftOf sideCcw sideCross sideDot)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp point_ext)
namespace Sweep

section Gen

variable {z : Point} {σ T τ₂ : ℝ}

variable (J : Merge.Junction)

section
variable (Q : Polygon) (i : ℕ) (q : ℕ × ℕ × ℕ)
  (hzq : (J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩ = z) (hσq : dirOf q.2.2 = σ)
include hzq hσq

/-- **Answer of a free direction, either side**: flag `1`, the first hit parameter `T` of `C`, and
the record data. -/
theorem seesInWhole_hit
    (hzt : z.2 ≤ J.whole.top.2) (hhit : J.whole.FreeAt z σ ∧ J.whole.hitParam z σ = T)
    {h pz pw lp rp : ℕ} (hR : RecordData J Q z σ T h pz pw lp rp) :
    SeesInWhole J Q i q (1, h, lp, rp) := by
  obtain ⟨hh, hz, hw, hAz, hAw, hl, hr⟩ := hR
  obtain ⟨hT0, -⟩ := Merge.hit_of_freeAt J.whole hzt (hσq ▸ dirOf_cases q.2.2) hhit.1
  rw [hhit.2] at hT0
  obtain ⟨hs⟩ := record_ok J.whole.model Q (hσq ▸ dirOf_cases q.2.2) hT0 hh hz hw hAz hAw ⟨hl, hr⟩
  grind [SeesInWhole, Chain.shoot]

/-- **Answer of a direction that is not free, either side**: any flag other than `1`. -/
theorem seesInWhole_notFree'
    (hnf : ¬ J.whole.FreeAt z σ) (r : ℕ × ℕ × ℕ × ℕ) (hr : r.1 ≠ 1) : SeesInWhole J Q i q r := by
  grind [SeesInWhole]

end

/-! ## The candidate principle -/

/-- **The first hit of `C` above the top of `C₁`** is the first hit of `C₂`. -/
theorem whole_of_genuine_above₁ (hz₂ : z.2 ≤ J.right.top.2)
    (hz₁ : J.left.top.2 < z.2) (hσ : σ = 1 ∨ σ = -1)
    (h₂ : Genuine J.right z σ τ₂) : J.whole.FreeAt z σ ∧ J.whole.hitParam z σ = τ₂ := by
  obtain ⟨hf₂, he₂⟩ := (genuine_iff J.right hz₂ hσ).1 h₂
  refine ⟨?_, ?_⟩
  · rw [freeAt_whole_iff J (hz₂.trans J.right_top_le)]
    filter_upwards [hf₂] with t ht2
    refine ⟨J.right.dom_subset_box ht2, fun hmem => ?_, J.right.not_mem_set_of_mem_dom ht2⟩
    have := J.left.snd_le_top_of_mem_set hmem
    grind
  · have e : J.whole.hitParam z σ = J.right.hitParam z σ := by
      rw [whole_hitParam_eq_min J (hz₂.trans J.right_top_le) hσ,
        rayHit_eq_empty_of_above J.left hz₁, right_hitParam_eq J hz₂]
      refine min_eq_right ?_
      rw [← right_hitParam_eq J hz₂]
      exact Merge.rayHit_anti (empty_subset _) z hσ
    grind

end Gen

/-! ## Records from arrival positions -/

section Record

/-- **No horizontal ray in the left sector inside a horizontal edge.** -/
theorem not_sideLeft_horizontal {W : Polygon} {p : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hh : (W.vtx p).2 = (W.vtx ((p + 1) % W.n)).2) (σ : ℝ) :
    ¬ sideLeft W p t (rayPt (W.sidePt p t) σ 1) := by
  intro hs
  unfold sideLeft sideLeftOf at hs
  rw [show W.sidePrev p t = W.vtx p by grind [Polygon.sidePrev]] at hs
  set a := W.vtx p with ha
  set b := W.sideNext p with hb
  have hb' : b = W.vtx ((p + 1) % W.n) := rfl
  set v := W.sidePt p t with hv
  have eB2 : (b - v).2 = 0 := by simp only [Prod.snd_sub]; grind [Polygon.sidePt]
  have eA2 : (a - v).2 = 0 := by simp only [Prod.snd_sub]; grind [Polygon.sidePt]
  have eX2 : (rayPt v σ 1 - v).2 = 0 := by simp only [Prod.snd_sub, rayPt_snd]; ring
  have hdot : sideDot (b - v) (a - v) ≤ 0 := by
    unfold sideDot; rw [show (b - v).1 = (1 - t) * (b.1 - a.1) by simp only [Prod.fst_sub]; grind [Polygon.sidePt], eB2, show (a - v).1 = -t * (b.1 - a.1) by simp only [Prod.fst_sub]; grind [Polygon.sidePt], eA2]
    have h1 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) ht0.le
    nlinarith [sq_nonneg (b.1 - a.1)]
  unfold sideCcw at hs
  grind [sideCross]

variable {M : Model}

/-- **The height code of a point**: at a position `(p, t)` whose point has the height of vertex
`h` of `Q`, the position with the height code `h + 1` on edge `p` is the same position (inside a
horizontal edge only the start vertex has a horizontal ray in its left sector). -/
theorem param_of_arrival (Q : Polygon) {p : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {h : ℕ}
    (hy : (Q.vtx h).2 = (M.W.sidePt p t).2) {σ : ℝ}
    (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1)) :
    M.param Q ⟨p, h + 1⟩ = t := by
  grind [Model.wa, Polygon.sidePt, Model.wb, Model.param, not_sideLeft_horizontal]

theorem pos_of_arrival (Q : Polygon) {p : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {h : ℕ}
    (hy : (Q.vtx h).2 = (M.W.sidePt p t).2) {σ : ℝ}
    (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1)) :
    M.pos Q ⟨p, h + 1⟩ = M.W.sidePt p t := by
  unfold Model.pos
  rw [auto param_of_arrival Q]
  rfl

end Record

section RecordJ

variable (J : Merge.Junction)

/-- **The record of a chord of `C` from the arrival positions of its ends**: `(pz, tz)` a position
of the query point `z` whose left sector contains the ray, `(pw, tw)` an arrival position of the
hit point `w = rayPt z σ T`, `h` a vertex of `Q` at the height of `z`. -/
theorem recordData_of_arrival (Q : Polygon) {z : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {T : ℝ}
    (hT : 0 < T) {h : ℕ} (hh : (Q.vtx h).2 = z.2) {pz pw : ℕ} {tz tw : ℝ}
    (hAz : Arrival J.whole.model.W z (-σ) pz tz)
    (hAw : Arrival J.whole.model.W (rayPt z σ T) σ pw tw) :
    RecordData J Q z σ T h pz pw (if σ = 1 then pz else pw) (if σ = 1 then pw else pz) := by
  set M := J.whole.model
  obtain ⟨hpz, htz0, htz1, hptz, hsecz⟩ := hAz
  obtain ⟨hpw, htw0, htw1, hptw, hsecw⟩ := hAw
  rw [neg_neg] at hsecz
  have ez := param_of_arrival Q htz0 htz1 (show (Q.vtx h).2 = (M.W.sidePt pz tz).2 by grind) (show sideLeft M.W pz tz (rayPt (M.W.sidePt pz tz) σ 1) by grind)
  have ew := param_of_arrival Q htw0 htw1 (show (Q.vtx h).2 = (M.W.sidePt pw tw).2 by grind) (show sideLeft M.W pw tw (rayPt (M.W.sidePt pw tw) (-σ) 1) by grind)
  -- the attachments
  have att_z := auto attach_left_of_arrival _ hT (show Arrival M.W (rayPt (rayPt z σ T) (-σ) T) (-σ) pz tz by
      grind [Arrival])
  rw [show rayPt (rayPt z σ T) (-σ) T = z by
      grind, Geometry.segment_comm] at att_z
  have att_w := attach_left_of_arrival hσ hT ⟨hpw, htw0, htw1, hptw, hsecw⟩
  grind [RecordData, pos_of_arrival]
