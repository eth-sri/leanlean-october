module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBGeo
public import Chazelle.Core.DownPhaseBaseFull
public import Chazelle.Core.DownPhaseMathHost

/-!
# Down-phase base (D9), geometry part 2: the far end of a vertex chord, and its record

The base case shoots from a vertex `v_i` of `Q` in a direction `σ = ±1` entering the interior.
The far end `z = chordEnd Q i σ` of the vertex chord is found by a scan over a set of edges of
`Q` that contains the edge carrying `z`: a **candidate** edge `q` straddles the height of `v_i`
strictly and crosses it strictly on the side `σ` (`Cand`), at the symbolic point `.onEdge q i`.

* `cand_le`: every candidate crossing is on `∂Q`, hence not strictly before `z` (the open chord is
  interior);
* `far_cand`: `z` lies in the open part of an edge `q*` of `Q`, which is a candidate crossing
  at `z` (distinct heights);
* `cand_min`: a candidate that is not after `z` crosses at `z`, in the open part of its edge;
  **`scan_min`**: a σ-nearest candidate among a set of walk edges containing the walk edge of `z`
  carries `z`.

The record of the chord (`vtrip`): the height vertex `i`, the walk edge `ivB i` starting at the
vertex, and the walk edge `w` carrying `z`, in the order (left end, right end).  **`vtrip_ok`**:
the record describes the chord, is attached at both ends (`WalkAx.ends` and the uniqueness of
walk positions), and both ends are proper positions.
-/

namespace Chazelle.Core.DrvB

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Visibility (DirInterior rayPt chordEnd chordSet chordParam chords hseg OpenEdgePt edgeBot edgeTop NonHoriz)
open Chazelle.Jordan (simple_three_le simple_vtx_ne simple_vtx_succ_ne)
open DrvR (ivB qE)

variable {q i q' n w w' w₀ d : ℕ} {z : Point} {σ : ℝ} {li : Bool}

/-- The direction of the code `d`: `1` for `d = 0`, `-1` otherwise. -/
def sgnD (d : ℕ) : ℝ := if d = 0 then 1 else -1

theorem sgnD_cases (d : ℕ) : sgnD d = 1 ∨ sgnD d = -1 := by
  grind [sgnD]

/-! ## Candidates -/

variable {Q : Polygon}

/-- Edge `q` of `Q` straddles the height of vertex `i` strictly. -/
def Strad (Q : Polygon) (q i : ℕ) : Prop :=
  ((Q.vtx q).2 < (Q.vtx i).2 ∧ (Q.vtx i).2 < (Q.vtx ((q + 1) % Q.n)).2) ∨
    ((Q.vtx ((q + 1) % Q.n)).2 < (Q.vtx i).2 ∧ (Q.vtx i).2 < (Q.vtx q).2)

/-- **A candidate** for the far end of the chord of vertex `i` in direction `σ`: edge `q`
straddles the height of `v_i` strictly and crosses it strictly on the side `σ`. -/
def Cand (Q : Polygon) (i : ℕ) (σ : ℝ) (q : ℕ) : Prop :=
  q < Q.n ∧ Strad Q q i ∧ 0 < σ * (edgeXAt Q q i - (Q.vtx i).1)

section
variable (h : Strad Q q i)
include h

theorem strad_nonHoriz : NonHoriz Q q := by
  grind [NonHoriz, Strad]

/-- A straddling edge crosses the height of `v_i` in its open part. -/
theorem strad_open :
    OpenEdgePt Q q ((edgeXAt Q q i, (Q.vtx i).2)) := by
  rw [Visibility.openEdgePt_iff_edgeX (strad_nonHoriz h)]
  grind [edgeXAt, edgeTop, edgeBot, Strad]

end

section
variable (hQ : Q.Simple)
include hQ

/-- A point of the open part of edge `q` is in no other open edge part. -/
theorem openEdge_unique (hq : q < Q.n) (hq' : q' < Q.n)
    (h : OpenEdgePt Q q z) (h' : OpenEdgePt Q q' z) : q = q' := by
  by_contra hne
  obtain ⟨t, ht, rfl⟩ := h
  exact Chazelle.Jordan.simple_openEdge_not_mem_other hQ hq ht hq' (Ne.symm hne) h'.mem_edge

/-- **No candidate crossing is strictly before the far end.** -/
theorem cand_le (hi : i < Q.n) (hσ : σ = 1 ∨ σ = -1)
    (hdir : DirInterior Q i σ) (hc : Cand Q i σ q) :
    σ * (chordEnd Q i σ).1 ≤ σ * edgeXAt Q q i := by
  obtain ⟨hq, hs, hside⟩ := hc
  have hX : ((edgeXAt Q q i, (Q.vtx i).2) : Point) ∈ Q.boundary :=
    (strad_open hs).mem_boundary hq
  have hle : chordParam Q i σ ≤ σ * (edgeXAt Q q i - (Q.vtx i).1) := by
    by_contra hlt
    push Not at hlt
    have := auto (Visibility.chord_spec hQ hi hdir).2.2
    grind
  have e : σ * (chordEnd Q i σ).1 = σ * (Q.vtx i).1 + chordParam Q i σ := by
    grind [chordEnd]
  grind

/-- **The far end is a candidate crossing**, in the open part of its edge. -/
theorem far_cand (hDH : Q.DistinctHeights) (hi : i < Q.n)
    (hσ : σ = 1 ∨ σ = -1) (hdir : DirInterior Q i σ) :
    ∃ q, Cand Q i σ q ∧ edgeXAt Q q i = (chordEnd Q i σ).1 ∧ OpenEdgePt Q q (chordEnd Q i σ) := by
  set z := chordEnd Q i σ with hz
  have hzb : z ∈ Q.boundary := auto Visibility.chordEnd_mem_boundary
  have hnv : ∀ j, j < Q.n → z ≠ Q.vtx j := by
    intro j hj e
    have hji : j = i := by
      by_contra hne; exact hDH _ _ hj hi hne (by rw [← e]; rfl)
    subst hji
    exact auto Visibility.chordEnd_ne_vtx
  obtain ⟨q, hq, t, ht, hzt⟩ := Chazelle.Jordan.exists_openEdge_of_mem_boundary Q hzb hnv
  have hn3 := simple_three_le hQ
  obtain ⟨⟨hb, ht'⟩, hx⟩ := (Visibility.openEdgePt_iff_edgeX (by
      refine hDH _ _ hq (auto Nat.mod_lt) ?_
      grind)).1 ⟨t, ht, hzt⟩
  rw [show z.2 = (Q.vtx i).2 from rfl] at hb ht' hx
  refine ⟨q, ⟨hq, ?_, ?_⟩, hx.symm, ⟨t, ht, hzt⟩⟩
  · unfold edgeBot at hb
    unfold edgeTop at ht'
    grind [Strad]
  · rw [show edgeXAt Q q i = z.1 from hx.symm, hz, Visibility.chordEnd_fst, add_sub_cancel_left, ← mul_assoc, show σ * σ = 1 by grind, one_mul]
    exact auto Visibility.chordParam_pos

/-- **A candidate not after the far end carries it.** -/
theorem cand_min (hi : i < Q.n) (hσ : σ = 1 ∨ σ = -1)
    (hdir : DirInterior Q i σ) (hc : Cand Q i σ q)
    (hmin : σ * edgeXAt Q q i ≤ σ * (chordEnd Q i σ).1) :
    OpenEdgePt Q q (chordEnd Q i σ) := by
  have hx :=
    auto mul_left_cancel₀ _ (le_antisymm hmin (auto cand_le))
  have := strad_open hc.2.1
  grind [chordEnd]

end

/-! ## Walk edges -/

/-- `qE` on walk edges is injective. -/
theorem qE_inj (hw : w < n) (hw' : w' < n) (h : qE li n w = qE li n w') :
    w = w' := by
  unfold qE at h; grind

/-- The walk edge of an edge of `Q`. -/
def qEi (li : Bool) (n q : ℕ) : ℕ := if li then q else if q + 1 < n then n - 2 - q else n - 1

theorem qEi_lt (li : Bool) (hq : q < n) : qEi li n q < n := by
  grind [qEi]

theorem qE_qEi (li : Bool) (hn : 2 ≤ n) (hq : q < n) : qE li n (qEi li n q) = q := by
  grind [qE, qEi]

/-- **A σ-nearest candidate among walk edges** (a set `ES` containing a walk edge whose edge of
`Q` carries the far end) carries the far end. -/
theorem scan_min (hQ : Q.Simple) (hDH : Q.DistinctHeights) (hi : i < Q.n)
    (hσ : σ = 1 ∨ σ = -1) (hdir : DirInterior Q i σ) {ES : ℕ → Prop}
    (hw₀ : w₀ < Q.n) (hw₀E : ES w₀) (hz₀ : OpenEdgePt Q (qE li Q.n w₀) (chordEnd Q i σ))
    (_hwE : ES w) (hc : Cand Q i σ (qE li Q.n w))
    (hmin : ∀ w', ES w' → w' < Q.n → Cand Q i σ (qE li Q.n w') →
      σ * edgeXAt Q (qE li Q.n w) i ≤ σ * edgeXAt Q (qE li Q.n w') i) :
    OpenEdgePt Q (qE li Q.n w) (chordEnd Q i σ) := by
  obtain ⟨q, hcq, hxq, hoq⟩ := far_cand hQ hDH hi hσ hdir
  have hq₀ :=
    openEdge_unique hQ hcq.1 (DownMath.qE_lt li hw₀) hoq hz₀
  grind [cand_min]

/-! ## The record of a vertex chord -/

/-- **The record of the vertex chord** of `i` in direction `sgnD d` whose far end is on walk edge
`w`: height vertex `i`, the walk edge starting at `v_i` and `w`, as (left end, right end). -/
def vtrip (li : Bool) (n i d w : ℕ) : ℕ × ℕ × ℕ :=
  if d = 0 then (i, ivB li n i, w) else (i, w, ivB li n i)

theorem ivB_ivB (li : Bool) (hi : i < n) : ivB li n (ivB li n i) = i := by
  grind [ivB]

/-- A point of the open part of edge `qE w` of `Q` is a point of walk edge `w` at a parameter in
`(0, 1)`. -/
theorem openEdge_walk (hli : li = true ↔ Q.LeftInside) (hn : 3 ≤ Q.n)
 (hw : w < Q.n) (hz : OpenEdgePt Q (qE li Q.n w) z) :
    ∃ t ∈ Ioo 0 1, Q.interiorWalk.sidePt w t = z := by
  obtain ⟨s, hs, rfl⟩ := hz
  have hw1 : (w + 1) % Q.n < Q.n := auto Nat.mod_lt
  have hv0 := DownMath.walk_vtx hli hw
  have hv1 := DownMath.walk_vtx hli hw1
  have hWn := DownMath.walk_n Q
  rcases auto DownMath.edge_ends li _ hw with ⟨h1⟩ | ⟨h1⟩
  · grind [Polygon.sidePt]
  · refine ⟨1 - s, by grind, ?_⟩
    grind [Polygon.sidePt]

/-- **The record of a vertex chord.**  If the far end of the chord of vertex `i` in direction
`sgnD d` lies in the open part of edge `qE w` of `Q`, the record `vtrip li n i d w` describes the
chord, is attached at both ends, and both of its ends are proper positions. -/
theorem vtrip_ok (hQ : Q.Simple) (hDH : Q.DistinctHeights)
    (hli : li = true ↔ Q.LeftInside) (hi : i < Q.n)
    (hdir : DirInterior Q i (sgnD d)) (hw : w < Q.n)
    (hz : OpenEdgePt Q (qE li Q.n w) (chordEnd Q i (sgnD d))) :
    (recOf (vtrip li Q.n i d w)).toSet Q.interiorModel Q = chordSet Q i (sgnD d) ∧
      (recOf (vtrip li Q.n i d w)).Attached Q.interiorModel Q ∧
      Q.interiorModel.ProperPos Q Q.n (recOf (vtrip li Q.n i d w)).lpos ∧
      Q.interiorModel.ProperPos Q Q.n (recOf (vtrip li Q.n i d w)).rpos ∧
      (vtrip li Q.n i d w).1 < Q.n := by
  set I := Q.interiorModel with hI
  set W := Q.interiorWalk with hWdef
  set σ := sgnD d with hσdef
  have hWs : W.Simple := (FactsInterior.interiorWalk_spec hQ).1
  set wv := ivB li Q.n i with hwv
  have hwvn : wv < Q.n := DownMath.ivB_lt li hi
  -- the vertex end
  have hWv : W.vtx wv = Q.vtx i := by
    grind [Polygon.n, ivB, Polygon.vtx, Polygon.interiorWalk]
  have hparv : I.param Q ⟨wv, i + 1⟩ = 0 := by
    grind [Model.wa, Polygon.interiorModel, Model.param]
  -- the far end
  set z := chordEnd Q i σ with hzdef
  obtain ⟨t, ht, hzt⟩ := openEdge_walk hli (simple_three_le hQ) hw hz
  have hd0 : (I.wb w).2 - (I.wa w).2 ≠ 0 := sub_ne_zero.2 (DownBase.wa_wb_snd_ne hQ hDH hli hw).symm
  have hzt' : Geometry.lerp (I.wa w) (I.wb w) t = z := hzt
  have hpart : I.param Q ⟨w, i + 1⟩ = t := by
    rw [DownBase.param_eq hQ hDH hli hw]
    have hz2 : z.2 = (Q.vtx i).2 := rfl
    grind
  have hposz : I.pos Q ⟨w, i + 1⟩ = z := by
    grind [Model.pos]
  -- the chord as a segment between its two ends
  have hHC := FullDegInt.hc_full hQ ⟨i, σ, hi, sgnD_cases d, hdir, rfl⟩
  have hadm : chordSet Q i σ ∈ I.Adm := hHC
  have hM := walkAx_interiorModel hQ
  obtain ⟨A, B, hAB, hcAB, -, hopen⟩ := hM.ends _ hadm
  have hpos := Visibility.chordParam_pos hQ hi hdir
  have hD : I.D = Q.filled \ Q.boundary := rfl
  have hend : ∀ x ∈ chordSet Q i σ, x ∈ Q.boundary → x = A ∨ x = B := by
    intro x hx hxb
    rw [hcAB] at hx
    obtain ⟨s⟩ := Geometry.mem_segment_iff_lerp.1 hx
    grind
  have hvA := hend _ (Geometry.left_mem_segment _ _) ⟨i, hi, Geometry.left_mem_segment _ _⟩
  have hzA := hend _ (Geometry.right_mem_segment _ _) (Visibility.chordEnd_mem_boundary hQ hi hdir)
  have hIW : I.W = W := rfl
  have attv : W.SideAttach (chordSet Q i σ) wv 0 := by
    obtain ⟨p, s, hA, hps⟩ := (show WalkEnd I.W (chordSet Q i σ) (Q.vtx i) by
        grind).1
    rw [hIW] at hA hps
    obtain ⟨hp, hs0, hs1, -⟩ := id hA
    have := FactsInterior.pos_unique hWs hp (by rwa [DownMath.walk_n Q]) hs0 hs1 le_rfl one_pos
      (by rw [hps, Chazelle.Chain.sidePt_zero, hWv])
    obtain ⟨rfl, rfl⟩ := this
    exact hA
  have attz : W.SideAttach (chordSet Q i σ) w t := by
    obtain ⟨p, s, hA, hps⟩ := (show WalkEnd I.W (chordSet Q i σ) z by
        grind).1
    rw [hIW] at hA hps
    obtain ⟨hp, hs0, hs1, -⟩ := id hA
    have := FactsInterior.pos_unique hWs hp (by rw [DownMath.walk_n Q]; exact hw) hs0 hs1 ht.1.le ht.2
      (by rw [hps, hzt])
    obtain ⟨rfl, rfl⟩ := this
    exact hA
  have pv : I.ProperPos Q Q.n ⟨wv, i + 1⟩ := ⟨by grind, by grind, hi⟩
  have pz : I.ProperPos Q Q.n ⟨w, i + 1⟩ := ⟨by grind,
    by grind, hi⟩
  unfold vtrip
  by_cases hd0 : d = 0
  · rw [ite_eq_left hd0]
    have hlt : (Q.vtx i).1 < z.1 := by
      rw [hzdef, Visibility.chordEnd_fst,
        show σ * chordParam Q i σ = chordParam Q i σ by grind [sgnD]]
      linarith
    have hset : (recOf (i, wv, w)).toSet I Q = chordSet Q i σ := by
      show hseg (Q.vtx i).2 (I.pos Q ⟨wv, i + 1⟩).1 (I.pos Q ⟨w, i + 1⟩).1 = _
      rw [DownBase.pos_start hQ hDH hli hwvn (by grind [DownBase.wStart, ivB]), hposz, Visibility.chordSet_eq_hseg, ← hzdef, min_eq_left hlt.le,
        max_eq_right hlt.le]
    grind_rpos
  · rw [ite_eq_right hd0]
    have hlt : z.1 < (Q.vtx i).1 := by
      rw [hzdef, Visibility.chordEnd_fst,
        show σ * chordParam Q i σ = -chordParam Q i σ by grind [sgnD]]
      linarith
    have hset : (recOf (i, w, wv)).toSet I Q = chordSet Q i σ := by
      show hseg (Q.vtx i).2 (I.pos Q ⟨w, i + 1⟩).1 (I.pos Q ⟨wv, i + 1⟩).1 = _
      rw [DownBase.pos_start hQ hDH hli hwvn (by grind [DownBase.wStart, ivB]), hposz, Visibility.chordSet_eq_hseg, ← hzdef, min_eq_right hlt.le,
        max_eq_left hlt.le]
    grind_rpos
