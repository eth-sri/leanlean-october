module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSpec
public import Chazelle.Core.RestoreTestMath

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `0`, mathematics

Facts used by the driver `cand0` (`SweepIoCand0.lean`):

* `onCB_left`, `onCB_right`: candidates of `C₁`, `C₂` are candidates of `C`;
* `whole_eq_min`, `whole_eq_left`: the first hit of `C` from the first hits of `C₁`, `C₂`
  (both bits `1`; above the top of `C₂`);
* `logIdx_exists`: the log entry of a key on the `C₁` part exists;
* `shared_iff₁`: the shared vertex among the positions of the model of `C₁` (index tests);
* `lhGeo_query`, `lhGeo_box`, `lhGeo_arr`: the geometric conditions of the local hit at the
  query position, at its box twin, at an arrival position.
-/

namespace Chazelle.Core.SweepIo

open SweepRam SweepPrim WalkEmbed Sweep
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {x : WPos} {z : Point} {σ t : ℝ} {Q P W W' : Polygon} {p p' d h : ℕ} {C : Chain}

variable {J : Merge.Junction}

/-! ## Candidates -/

theorem onCB_left {x : Point} (h : J.left.OnCB x) : J.whole.OnCB x := by
  rcases_h
  · exact Or.inl (J.left_set_subset h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem onCB_right {x : Point} (h : J.right.OnCB x) : J.whole.OnCB x := by
  rcases_h
  · exact Or.inl (J.right_set_subset h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

section
variable (h₁ : z.2 ≤ J.left.top.2)
include h₁

/-- **Both bits `1`**: the first hit of `C` is the earlier of the first hits of `C₁`, `C₂`. -/
theorem whole_eq_min (h₂ : z.2 ≤ J.right.top.2)
    (hσ : σ = 1 ∨ σ = -1) :
    J.whole.hitParam z σ = min (J.left.hitParam z σ) (J.right.hitParam z σ) := by
  rw [whole_hitParam_eq_min J (h₁.trans J.left_top_le) hσ, left_hitParam_eq J h₁,
    right_hitParam_eq J h₂]

/-- **Above the top of `C₂`**: the first hit of `C` is the first hit of `C₁`. -/
theorem whole_eq_left (h₂ : J.right.top.2 < z.2)
    (hσ : σ = 1 ∨ σ = -1) : J.whole.hitParam z σ = J.left.hitParam z σ := by
  rw [whole_hitParam_eq_min J (h₁.trans J.left_top_le) hσ, left_hitParam_eq J h₁,
    rayHit_eq_empty_of_above J.right h₂]
  refine min_eq_left ?_
  rw [← left_hitParam_eq J h₁]
  exact Merge.rayHit_anti (Set.empty_subset _) z hσ

/-- A membership of the first hit of `C` from those of `C₁` and `C₂` (both bits `1`). -/
theorem whole_mem_of_both (h₂ : z.2 ≤ J.right.top.2)
 (hσ : σ = 1 ∨ σ = -1) {L : Set ℝ} (hl : J.left.hitParam z σ ∈ L)
    (hr : J.right.hitParam z σ ∈ L) : J.whole.hitParam z σ ∈ L := by
  grind [whole_eq_min]

end

/-- Freeness for `C` gives freeness for `C₂` below the top of `C₂`. -/
theorem freeAt_right_of_whole (h₂ : z.2 ≤ J.right.top.2)
    (h : J.whole.FreeAt z σ) : J.right.FreeAt z σ := by
  filter_upwards [h] with t ht
  exact auto dom_right J

/-! ## The log entry -/

/-- **The log entry of a key on the `C₁` part exists.** -/
theorem logIdx_exists {N : NF} {S₂ : Set (Set Point)}
    {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} (hlog : LogOK J S₂ (logOf J Q N ls)) {x : ℝ}
    (hx : (Lst J) ≤ J.oW x) : ∃ i, LogIdx J Q N ls x i := by
  obtain ⟨hne, -, hhead, -⟩ := hlog
  have hlen : 0 < ls.length := by
    grind [logOf]
  classical
  set p : ℕ → Prop := fun i => J.oW (logKey J Q N ls i) ≤ J.oW x
  refine ⟨Nat.findGreatest p (ls.length - 1), by
    have := Nat.findGreatest_le (P := p) (ls.length - 1); omega,
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) (by
      rcases ls with _ | ⟨a⟩
      all_goals grind [logOf, logKey]), fun hi => ?_⟩
  have := Nat.findGreatest_is_greatest (P := p) (n := ls.length - 1) (k := Nat.findGreatest p (ls.length - 1) + 1)
    (by omega) (by omega)
  grind

/-! ## The shared vertex among the positions of `M₁` -/

theorem cstL_one : cstL J 1 = 6 + J.left.tpos J.m₁ := rfl
theorem cstR_one : cstR J 1 = 6 + J.right.tpos 0 := rfl

/-- **The shared vertex in the model of `C₁`**: parameter `0`, and the edge is `cstL 1` or the
last walk edge when `cstL 1 = 6`. -/
theorem shared_iff₁ (hP : J.P.Simple) (Q : Polygon)
    (hx : x.edge < J.left.model.W.n) (h0 : 0 ≤ J.left.model.param Q x)
    (h1 : J.left.model.param Q x < 1) :
    J.left.model.pos Q x = J.shared ↔ J.left.model.param Q x = 0 ∧
      (x.edge = cstL J 1 ∨ (x.edge + 1 = 2 * J.m₁ + 7 ∧ cstL J 1 = 6)) := by
  rw [show J.shared = J.left.vertex J.left.m from rfl, auto atEnd_iff J.left hP (Or.inr rfl) Q, cstL_one]
  grind [Merge.Junction.left]

/-! ## The geometric conditions of the local hits -/

theorem sideChain_zero' : J.sideChain 0 = J.left := ite_eq_left rfl

/-- **The query position** of side `0` satisfies `LHGeo` in the model of `C₁`. -/
theorem lhGeo_query {q : ℕ × ℕ × ℕ} (hq : QueryOK J P.sheared 0 q)
    (hht : (J.left.model.pos P.sheared ⟨q.1, q.2.1⟩).2 = (P.sheared.vtx (q.2.1 - 1)).2) :
    LHGeo P J.left ⟨q.1, q.2.1⟩ q.2.2 := by
  have_hQn
  grind [Merge.Junction.sideChain, QueryOK, LHGeo]

/-- `sideLeft` at a position depends only on the edge ends when the parameter is positive. -/
theorem sideLeft_congr (ht : t ≠ 0)
    (ha : W.vtx p = W'.vtx p') (hb : W.vtx ((p + 1) % W.n) = W'.vtx ((p' + 1) % W'.n))
    (x : Point) : sideLeft W p t x ↔ sideLeft W' p' t x := by
  grind [Polygon.sidePrev, Polygon.sidePt, Polygon.sideNext, sideLeft]

/-- **The box twin**: a query position on a vertical side of the box satisfies `LHGeo` in the
model of `C₂` when it is not above the top of `C₂`. -/
theorem lhGeo_box (he : x.edge = 1 ∨ x.edge = 3)
    (hg : LHGeo P J.left x d)
    (hy : |(J.left.model.pos P.sheared x).2| < J.left.radius)
    (h₂ : (J.left.model.pos P.sheared x).2 ≤ J.right.top.2) :
    LHGeo P J.right x d ∧
      J.right.model.pos P.sheared x = J.left.model.pos P.sheared x := by
  obtain ⟨ha, hb, hpar, hpos⟩ := boxTwin_pos (C₁ := J.left) (C₂ := J.right) rfl he P.sheared x.hgt
  obtain ⟨h, hxh, hhn, hyz, hsec, -⟩ := hg
  have hR := J.left.radius_pos
  have hx := hpos.symm
  refine ⟨⟨h, hxh, hhn, ?_, ?_, ?_⟩, hx⟩
  · rw [hx]; omega
  · rw [hx, show J.right.model.param P.sheared x = J.left.model.param P.sheared x
      from hpar.symm]
    exact (sideLeft_congr (by
        intro h0
        rw [show J.left.model.pos P.sheared x = J.left.model.wa x.edge by
            grind [Model.pos]] at hy
        unfold Model.wa at hy
        rw [show J.left.model.W = J.left.sideWalk J.left.sideBeta from rfl] at hy
        rcases he with h' | h' <;> rw [h'] at hy
        · rw [J.left.sideWalk_vtx_one] at hy; grind
        · rw [J.left.sideWalk_vtx_three] at hy; grind) ha hb _).1 hsec
  · rw [hx]; omega

/-- **An arrival position** at a point with a height code naming its height satisfies `LHGeo`
with that code. -/
theorem lhGeo_arr
    (harr : Arrival C.model.W z (-σ) p t) (hh : h < P.n)
    (hhz : (P.sheared.vtx h).2 = z.2) (htop : z.2 ≤ C.top.2) (hd : dirOf d = σ) :
    LHGeo P C ⟨p, h + 1⟩ d ∧ C.model.pos P.sheared ⟨p, h + 1⟩ = z ∧
      C.model.param P.sheared ⟨p, h + 1⟩ = t := by
  obtain_hp
  have epos := auto pos_of_arrival P.sheared
  grind [LHGeo]


/-! ## Positions -/

/-- A position of the class off the box is a point of the chain. -/
theorem posClass_mem (hx : PosClass C Q x) (h6 : 6 ≤ x.edge)
    (h0 : 0 ≤ C.model.param Q x) (h1 : C.model.param Q x < 1) :
    C.model.pos Q x ∈ C.set := by
  rw [pos_eq_sidePt' C Q x, show C.model.W = C.sideWalk C.sideBeta from rfl]
  rcases hx with (h | h) | ⟨-, hlt⟩ | ⟨hend, hz⟩
  · omega
  · omega
  · have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := x.edge - 6)
    grind
  · rw [hend, hz]
    exact C.sideWalk_tour_pt_mem C.sideBeta le_rfl (fun _ => rfl) le_rfl
      one_pos

/-- **The shared vertex in the model of `C₂`**: the position `(cstR 1, h + 1)` (`cstR 1` the tour
edge starting at vertex `0` of `C₂`) with a height code naming the height of the shared vertex. -/
theorem shared_pos₂ (hP : J.P.Simple) (Q : Polygon) (hh : (Q.vtx h).2 = J.shared.2) :
    cstR J 1 < J.right.model.W.n ∧
      J.right.model.param Q ⟨cstR J 1, h + 1⟩ = 0 ∧
      J.right.model.pos Q ⟨cstR J 1, h + 1⟩ = J.shared := by
  have hn := cm_n J.right
  have hτ := tpos_lt J.right 0
  have hlt : cstR J 1 < J.right.model.W.n := by grind [cstR_one]
  have hwa : J.right.model.wa (cstR J 1) = J.shared := by
    have := (vtx_pos_iff J.right hP (Nat.zero_le _) hlt le_rfl
      one_pos).2 ⟨rfl, J.right.tpos 0, by omega, by grind [cstR],
        (endIdx J.right (Or.inl rfl) (by omega)).2 (Or.inl rfl)⟩
    rw [Chazelle.Chain.sidePt_zero] at this
    exact this
  grind [Model.pos, Model.param]


/-- A position on a vertical side of the box is not a point of the chain. -/
theorem box_not_mem (he : x.edge = 1 ∨ x.edge = 3)
    (hm : C.model.pos Q x ∈ C.set) : False := by
  have hb := (C.abs_le_coordBound_of_mem_set hm).1
  have hc := C.coordBound_lt_radius
  rw [pos_eq_sidePt' C Q x] at hb
  obtain ⟨-, b1, -, b3, -⟩ := C.sidePt_box C.sideBeta (C.model.param Q x)
  grind [Chain.model]
