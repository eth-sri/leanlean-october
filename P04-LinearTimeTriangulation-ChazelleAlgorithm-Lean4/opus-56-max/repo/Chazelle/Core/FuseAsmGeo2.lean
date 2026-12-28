module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmGeo
public import Chazelle.Core.FuseAsmCover

/-!
# WP-F fusion assembly, part 16: the input positions of the point queries

* A chain vertex `k` is the point of the walk position `(6 + tpos C k, 0)` (`vpos`).
* The cap origin is the point of the walk position `(e, h + 1)` on the far arm, where `h` is a
  vertex of `Q` at the height of the nearer neighbour: on `C₁` (walk edge from `v` to `u`) if the
  nearer arm is `w` (`capPos₀`), on `C₂` (walk edge from `v` to `w`) otherwise (`capPos₁`).
  The position is proper and the origin lies on the chain.
-/

namespace Chazelle.Core.FuseAsm

@[expose] public section

open WalkEmbed
open Chazelle.Chain (sideE)

variable {k h ρ : ℕ} {t a b : ℝ}

section
variable (C : Chain)

theorem walk_vtx_tpos (hk : k ≤ C.m) :
    C.model.W.vtx (6 + C.tpos k) = C.vertex k := by
  have hn := cm_n C
  have hτ := tpos_lt C k
  have := auto walk_tour C k 0
  rwd [Nat.add_zero, Nat.mod_eq_of_lt] at this
  rw [this]
  unfold Chain.tourV
  rwd [Nat.add_zero, Nat.mod_eq_of_lt]
  grind

/-- **A chain vertex as a walk position.** -/
theorem vpos (Q : Polygon) (hk : k ≤ C.m) :
    C.model.pos Q ⟨6 + C.tpos k, 0⟩ = C.vertex k := by
  grind [Model.wa, Model.pos, Model.param, walk_vtx_tpos]

theorem vpos_edge (k : ℕ) : 6 + C.tpos k < C.model.W.n := by
  have := tpos_lt C k; rw [cm_n]; omega

theorem lerp_mem_set (hk : k < C.m) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Geometry.lerp (C.vertex k) (C.vertex (k + 1)) t ∈ C.set :=
  ⟨k, hk, by rw [C.chainEdge_eq]; exact auto Geometry.lerp_mem_segment⟩

theorem lerp_mem_set' (hk : k < C.m) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Geometry.lerp (C.vertex (k + 1)) (C.vertex k) t ∈ C.set :=
  ⟨k, hk, by rw [C.chainEdge_eq, Geometry.segment_comm]; exact auto Geometry.lerp_mem_segment⟩

theorem abs_snd_lt_radius {p : Point} (hp : p ∈ C.set) : |p.2| < C.radius :=
  lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set hp).2 C.coordBound_lt_radius

end

variable (J : Merge.Junction)

theorem sharedV_left : J.sharedV = J.left.vertex J.m₁ := rfl

theorem sharedU_left : J.sharedU = J.left.vertex (J.m₁ - 1 + 1 - 1) := by
  rfl

theorem sharedV_right : J.sharedV = J.right.vertex 0 := by
  unfold Merge.Junction.sharedV; rw [← Merge.Junction.whole_vertex_add, Nat.add_zero]

theorem sharedW_right : J.sharedW = J.right.vertex 1 := by
  unfold Merge.Junction.sharedW; rw [Merge.Junction.whole_vertex_add]

/-- The ratio of the nearer arm to the far arm is in `(0, 1)`. -/
theorem ratio_mem (hab : 0 < a * b) (hle : |b| ≤ |a|) (hne : a ≠ b) :
    0 ≤ b / a ∧ b / a < 1 := by
  rcases lt_or_gt_of_ne (show a ≠ 0 by rintro rfl; simp at hab) with ha | ha
  · have hb : b < 0 := by
      by_contra h; nlinarith
    rw [abs_of_neg ha, abs_of_neg hb] at hle
    refine ⟨le_of_lt (div_pos_of_neg_of_neg hb ha), ?_⟩
    rw [div_lt_one_of_neg ha]
    grind
  · have hb : 0 < b := by
      by_contra h; nlinarith
    rw [abs_of_pos ha, abs_of_pos hb] at hle
    refine ⟨le_of_lt (div_pos hb ha), ?_⟩
    rw [div_lt_one ha]
    grind

section
variable (Q : Polygon) (hgen : SharedGeneric J) (hx : SharedExtremum J)
include hgen hx

/-- **The cap query on `C₁`** (the nearer arm is `w`, the far arm `[v, u]` is on `C₁`). -/
theorem capPos₀ (hu : ¬ NearU J)
 (hh : (Q.vtx h).2 = J.capNear.2) :
    J.left.model.pos Q ⟨6 + J.left.tpos J.m₁, h + 1⟩ = J.capOrigin ∧
      0 ≤ J.left.model.param Q ⟨6 + J.left.tpos J.m₁, h + 1⟩ ∧
      J.left.model.param Q ⟨6 + J.left.tpos J.m₁, h + 1⟩ < 1 ∧
      J.capOrigin ∈ J.left.set := by
  obtain ⟨g1, g2⟩ := hgen
  have hnear : J.capNear = J.sharedW := by exact ite_eq_right hu
  have hfar : J.capFar = J.sharedU := by exact ite_eq_right hu
  have hm := J.one_le_m₁
  set M := J.left.model
  have ha : M.W.vtx (6 + J.left.tpos J.m₁) = J.sharedV := walk_vtx_tpos J.left (by grind [Merge.Junction.left])
  have hb : M.W.vtx ((6 + J.left.tpos J.m₁ + 1) % M.W.n) = J.sharedU := by
    have := tpos_lt J.left J.m₁
    have_hlm
    rw [hlm] at this
    rw [Nat.mod_eq_of_lt (by rw [cm_n, hlm]; omega)]
    exact left_next J
  have hpos := pos_edge (Q := Q) (h := h) ha hb (Ne.symm g1)
  have hpar : M.param Q ⟨6 + J.left.tpos J.m₁, h + 1⟩ =
      (J.sharedW.2 - J.sharedV.2) / (J.sharedU.2 - J.sharedV.2) := by
    grind [Model.wa, Model.wb, Model.param]
  have hr := auto ratio_mem
    hx (not_lt.1 hu)
  have hco : J.capOrigin = Geometry.lerp J.sharedV J.sharedU
      ((J.sharedW.2 - J.sharedV.2) / (J.sharedU.2 - J.sharedV.2)) := by
    grind [Merge.Junction.capOrigin]
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [hco, sharedV_left, sharedU_left]
  have := lerp_mem_set' J.left (k := J.m₁ - 1) (by grind [Merge.Junction.left]) hr.1 hr.2.le
  rw [show J.m₁ - 1 + 1 = J.m₁ by omega] at this ⊢; assumption

/-- **The cap query on `C₂`** (the nearer arm is `u`, the far arm `[v, w]` is on `C₂`). -/
theorem capPos₁ (hu : NearU J)
 (hh : (Q.vtx h).2 = J.capNear.2) :
    J.right.model.pos Q ⟨6 + J.right.tpos 0, h + 1⟩ = J.capOrigin ∧
      0 ≤ J.right.model.param Q ⟨6 + J.right.tpos 0, h + 1⟩ ∧
      J.right.model.param Q ⟨6 + J.right.tpos 0, h + 1⟩ < 1 ∧
      J.capOrigin ∈ J.right.set := by
  obtain ⟨g1, g2, g3⟩ := hgen
  have hnear : J.capNear = J.sharedU := by exact ite_eq_left hu
  have hfar : J.capFar = J.sharedW := by exact ite_eq_left hu
  set M := J.right.model
  have ha : M.W.vtx (6 + J.right.tpos 0) = J.sharedV := by
    rw [sharedV_right]; grind [walk_vtx_tpos]
  have hb : M.W.vtx ((6 + J.right.tpos 0 + 1) % M.W.n) = J.sharedW := by
    have := tpos_lt J.right 0
    have_hrm
    rw [hrm] at this
    rw [Nat.mod_eq_of_lt (by rw [cm_n, hrm]; omega)]
    exact right_next J
  have hpos := pos_edge (Q := Q) (h := h) ha hb (Ne.symm g2)
  have hpar : M.param Q ⟨6 + J.right.tpos 0, h + 1⟩ =
      (J.sharedU.2 - J.sharedV.2) / (J.sharedW.2 - J.sharedV.2) := by
    grind [Model.wa, Model.wb, Model.param]
  have hr := auto ratio_mem
    (by grind [SharedExtremum]) (le_of_lt hu)
  have hco : J.capOrigin = Geometry.lerp J.sharedV J.sharedW
      ((J.sharedU.2 - J.sharedV.2) / (J.sharedW.2 - J.sharedV.2)) := by
    grind [Merge.Junction.capOrigin]
  refine ⟨by grind, by grind, by grind, ?_⟩
  grind [Merge.Junction.right, sharedV_right, lerp_mem_set, sharedW_right]

end

/-- The cap direction from the direction bit of `capPrim`. -/
theorem capDir_eq (h : ρ ≤ 1 ∧ (ρ = 1 ↔ ¬ J.capNear.1 < J.capOrigin.1)) :
    dirOf ρ = J.capDir := by
  grind [Merge.Junction.capDir, dirOf]
