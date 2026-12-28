module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand1E

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, the classes of a query

Geometry of the classes of a side-1 query position `x` in the model of `C₂`:

* `tour_set`: a position of the class off the box walls is a point of `C₂`;
* `shared_iffR`, `top_iffR`: the shared vertex and the top of `C₂` among the positions (index
  tests);
* `shared_posL`: the vertex position of the shared vertex in the model of `C₁`;
* `lhGeo_boxL`: the box twin in the model of `C₁`; `lhGeo_arr`: an arrival position;
* `endQ_facts`: an endpoint query starts at `endOrigin` in the direction `endDir`;
* `whole_mem`: the first hit of `C` from those of `C₂` and (below the top of `C₁`) `C₁`.
-/

namespace Chazelle.Core.SweepIo

open Set SweepRam SweepPrim WalkEmbed Sweep
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

namespace Cand1

variable {x : WPos} {W W' P Q : Polygon} {p p' d h j e : ℕ} {t σ : ℝ} {z : Point}

variable {J : Merge.Junction}

/-- **A position of the class off the box walls** is a point of the chain, on a tour edge. -/
theorem tour_set (C : Chain) (Q : Polygon) (hc : PosClass C Q x)
    (hb : ¬ (x.edge = 1 ∨ x.edge = 3)) (h0 : 0 ≤ C.model.param Q x)
    (h1 : C.model.param Q x < 1) :
    C.model.pos Q x ∈ C.set ∧ 6 ≤ x.edge ∧
      ((6 ≤ x.edge ∧ x.edge < 2 * C.m + 6) ∨
        (x.edge = 2 * C.m + 6 ∧ C.model.param Q x = 0)) := by
  rcases hc with hc | hc | hc
  · omega
  · refine ⟨?_, hc.1, Or.inl hc⟩
    rw [pos_eq_sidePt' C Q x, show x.edge = (x.edge - 6) + 6 by omega]
    exact auto C.sideWalk_tour_pt_mem C.sideBeta
  · refine ⟨?_, by omega, Or.inr hc⟩
    rw [pos_eq_sidePt' C Q x, hc.1, hc.2]
    exact C.sideWalk_tour_pt_mem C.sideBeta le_rfl (fun _ => rfl) le_rfl one_pos

/-- **The shared vertex in the model of `C₂`**: parameter `0`, and the edge is `cstR 1` or the
last walk edge when `cstR 1 = 6`. -/
theorem shared_iffR (hP : J.P.Simple) (Q : Polygon)
    (hx : x.edge < J.right.model.W.n) (h0 : 0 ≤ J.right.model.param Q x)
    (h1 : J.right.model.param Q x < 1) :
    J.right.model.pos Q x = J.shared ↔ J.right.model.param Q x = 0 ∧
      (x.edge = cstR J 1 ∨ (x.edge + 1 = 2 * J.m₂ + 7 ∧ cstR J 1 = 6)) := by
  rw [← J.right_vertex_zero, auto atEnd_iff J.right hP (Or.inl rfl) Q]
  grind [cstR, Merge.Junction.right]

/-- **The top of `C₂`** among the positions of its model. -/
theorem top_iffR (hP : J.P.Simple) (Q : Polygon)
    (hx : x.edge < J.right.model.W.n) (h0 : 0 ≤ J.right.model.param Q x)
    (h1 : J.right.model.param Q x < 1) :
    J.right.model.pos Q x = J.right.top ↔ J.right.model.param Q x = 0 ∧
      (x.edge = 6 ∨ x.edge + 1 = 2 * J.m₂ + 7 ∨ x.edge = 6 + midT J.right) := by
  rw [auto atTop_iff J.right hP Q]
  grind [Merge.Junction.right]

theorem param_hgt0 (M : Model) (Q : Polygon) (e : ℕ) : M.param Q ⟨e, 0⟩ = 0 := rfl

/-- **The vertex position of the shared vertex in the model of `C₁`.** -/
theorem shared_posL (hP : J.P.Simple) (Q : Polygon) (n : ℕ) :
    cstL J 1 < J.left.model.W.n ∧ J.left.model.ProperPos Q n ⟨cstL J 1, 0⟩ ∧
      J.left.model.pos Q ⟨cstL J 1, 0⟩ = J.shared := by
  have hp0 := param_hgt0 J.left.model Q (cstL J 1)
  have hn := cm_n J.left
  have ht := tpos_lt J.left J.m₁
  have e : cstL J 1 = 6 + J.left.tpos J.m₁ := rfl
  have hlt : cstL J 1 < J.left.model.W.n := by omega
  refine_hlt
  rw [show J.shared = J.left.vertex J.left.m from rfl,
    auto atEnd_iff J.left hP (Or.inr rfl) Q]
  grind [Merge.Junction.left]

/-- `sideLeft` at a position depends only on the edge ends when the parameter is positive. -/
theorem sideLeft_congr (ht : t ≠ 0)
    (ha : W.vtx p = W'.vtx p') (hb : W.vtx ((p + 1) % W.n) = W'.vtx ((p' + 1) % W'.n))
    (x : Point) : sideLeft W p t x ↔ sideLeft W' p' t x := by
  grind [Polygon.sidePrev, Polygon.sidePt, Polygon.sideNext, sideLeft]

/-- **The box twin**: a query position on a vertical side of the box satisfies `LHGeo` in the
model of `C₁` when it is not above the top of `C₁`. -/
theorem lhGeo_boxL (he : x.edge = 1 ∨ x.edge = 3)
    (hg : LHGeo P J.right x d)
    (hy : |(J.right.model.pos P.sheared x).2| < J.right.radius)
    (h₁ : (J.right.model.pos P.sheared x).2 ≤ J.left.top.2) :
    LHGeo P J.left x d ∧
      J.left.model.pos P.sheared x = J.right.model.pos P.sheared x ∧
      J.left.model.param P.sheared x = J.right.model.param P.sheared x := by
  obtain ⟨ha, hb, hpar, hpos⟩ := boxTwin_pos (C₁ := J.right) (C₂ := J.left) rfl he P.sheared x.hgt
  obtain ⟨h, hxh, hhn, hyz, hsec, -⟩ := hg
  have hR := J.right.radius_pos
  have hx := hpos.symm
  refine ⟨⟨h, hxh, hhn, ?_, ?_, ?_⟩, hx, hpar.symm⟩
  · rw [hx]; omega
  · rw [hx, show J.left.model.param P.sheared x = J.right.model.param P.sheared x from hpar.symm]
    exact (sideLeft_congr (by
        intro h0
        rw [show J.right.model.pos P.sheared x = J.right.model.wa x.edge by
            grind [Model.pos]] at hy
        unfold Model.wa at hy
        rw [show J.right.model.W = J.right.sideWalk J.right.sideBeta from rfl] at hy
        rcases he with h' | h' <;> rw [h'] at hy
        · rw [J.right.sideWalk_vtx_one] at hy; grind
        · rw [J.right.sideWalk_vtx_three] at hy; grind) ha hb _).1 hsec
  · rw [hx]; omega

/-- **An arrival position** at a point with a height code naming its height satisfies `LHGeo`
with that code. -/
theorem lhGeo_arr {C : Chain}
    (harr : Arrival C.model.W z (-σ) p t) (hh : h < P.n)
    (hhz : (P.sheared.vtx h).2 = z.2) (htop : z.2 ≤ C.top.2) (hd : dirOf d = σ) :
    LHGeo P C ⟨p, h + 1⟩ d ∧ C.model.pos P.sheared ⟨p, h + 1⟩ = z ∧
      C.model.param P.sheared ⟨p, h + 1⟩ = t := by
  obtain_hp
  have epos := auto pos_of_arrival P.sheared
  grind [LHGeo]

/-- **An endpoint query** starts at the origin `endOrigin j` in the direction `endDir j`. -/
theorem endQ_facts {N : NF} (hN : J.right.model.IsNF Q N)
    (hj : j < 2 * N.nChords)
    (hq : (e, h, d) = (sweepEndQ N.chords).getD j (0, 0, 0)) :
    J.right.model.pos Q ⟨e, h⟩ = J.endOrigin Q N j ∧ dirOf d = endDir j := by
  obtain ⟨h1⟩ := endOrigin_eq J hN hj
  have hl : N.nChords = N.chords.length := rfl
  unfold sweepEndQ at hq
  grind [CRec.rpos, NF.chord, endPos, endDir, dirOf, CRec.lpos]

/-- **The first hit of `C`** is a candidate when that of `C₂` is and, below the top of `C₁`,
that of `C₁` is. -/
theorem whole_mem (hσ : σ = 1 ∨ σ = -1) (hz₂ : z.2 ≤ J.right.top.2)
    (hf : J.whole.FreeAt z σ) {L : Set ℝ} (h2 : J.right.hitParam z σ ∈ L)
    (h1 : z.2 ≤ J.left.top.2 → J.left.hitParam z σ ∈ L) : J.whole.hitParam z σ ∈ L := by
  by_cases hz₁ : z.2 ≤ J.left.top.2
  · rcases auto whole_hit_cases J with e | e <;> grind
    all_goals grind
  · rw [whole_hit_above J hσ hz₂ (not_le.1 hz₁) (freeAt_right_of J hz₂ hf)]
    omega

/-- A point of `C₂` other than the shared vertex is not a point of `C₁`. -/
theorem not_mem_left (hP : J.P.Simple) (h2 : z ∈ J.right.set) (hs : z ≠ J.shared) :
    z ∉ J.left.set := fun h1 => by
  have h : z ∈ J.left.set ∩ J.right.set := by grind
  rw [J.left_inter_right hP] at h
  grind

/-- A point of `C₂` is strictly inside the box. -/
theorem abs_lt_whole (h : z ∈ J.right.set) :
    |z.1| < J.whole.radius ∧ |z.2| < J.whole.radius := by
  have h' := J.whole.abs_le_coordBound_of_mem_set (J.right_set_subset h)
  grind [Chain.radius]
