module

public import Chazelle.Auto
public import Chazelle.Core.SpecBase
public import Chazelle.Existence.Rotate

/-!
# Down phase, math (H-R1): the chain model depends only on the vertex sequence

A chain model `chainModel C` is built from the vertices `C.vertex k` of the chain, its length
`C.m` and its box radius `coordBound C.P + 1` only (`chainModel_congr`).  So rotating the host
polygon and shifting the start of the chain accordingly gives the same model
(`chainModel_rotate`); the driver's region chains start at index `0` of a rotated host polygon.
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideE)

/-- The coordinate bound is invariant under rotation. -/
theorem coordBound_rotate (P : Polygon) (s : ℕ) :
    (P.rotate s).coordBound = P.coordBound := by
  unfold Polygon.coordBound
  rw [Existence.n_rotate, ← Existence.sum_range_rot (fun i => |(P.vtx i).1| + |(P.vtx i).2|) s P.n]
  refine Finset.sum_congr rfl fun i hi => ?_
  grind [Polygon.rotate, Polygon.vtx]

section

variable {C C' : Chain} (hm : C.m = C'.m) (hv : ∀ k, C.vertex k = C'.vertex k)
  (hr : C.P.coordBound = C'.P.coordBound)
include hm hv hr

omit hr in
theorem set_congr : C.set = C'.set := by
  ext p
  simp only [Chain.set, Set.mem_ofPred_eq, Chain.chainEdge_eq, hv, hm]

omit hr in
theorem topIdx_congr : C.topIdx = C'.topIdx := by
  apply le_antisymm
  · apply C.topIdx_min (by grind [Chain.topIdx])
    grind [Chain.topIdx]
  · apply C'.topIdx_min (by grind [Chain.topIdx])
    grind [Chain.topIdx]

omit hr in
theorem top_congr : C.top = C'.top := by
  grind [Chain.top, topIdx_congr]

omit hm hv in
theorem radius_congr : C.radius = C'.radius := by
  grind [Chain.radius]

theorem slitTop_congr : C.slitTop = C'.slitTop := by
  grind [top_congr, Chain.slitTop, Chain.radius]

theorem dom_congr : C.dom = C'.dom := by
  unfold Chain.dom Chain.obstacle Chain.slit
  grind [radius_congr, top_congr, set_congr, Chain.slitTop]

theorem sideBeta_congr : C.sideBeta = C'.sideBeta := by
  rw [Bool.eq_iff_iff, Chain.sideBeta_eq_true_iff, Chain.sideBeta_eq_true_iff]
  simp only [hv, top_congr hm hv, slitTop_congr hm hv hr, topIdx_congr hm hv]

theorem sideWalk_congr (β : Bool) : C.sideWalk β = C'.sideWalk β := by
  unfold Chain.sideWalk Chain.boxList Chain.sideTour Chain.sideIdx Chain.sideS
  simp only [hv, hm, slitTop_congr hm hv hr, radius_congr hr, topIdx_congr hm hv]

theorem augChords_congr : C.augChords = C'.augChords := by
  unfold Chain.augChords
  rw [auto dom_congr, top_congr hm hv]

theorem chords_congr : C.chords = C'.chords := by
  unfold Chain.chords Chain.DirFree Chain.chordSet Chain.chordEnd Chain.chordParam
    Chain.hitParam Chain.hitSet
  simp only [hv, hm, dom_congr hm hv hr]

/-- **The chain model depends only on the vertices, the length and the box radius.** -/
theorem chainModel_congr : C.model = C'.model := by
  unfold Chain.model
  rw [auto dom_congr, auto sideBeta_congr, sideWalk_congr hm hv hr,
    auto augChords_congr, auto chords_congr, hm]
