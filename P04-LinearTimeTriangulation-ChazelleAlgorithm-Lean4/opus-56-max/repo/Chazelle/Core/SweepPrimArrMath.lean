module

public import Chazelle.Auto
public import Chazelle.Core.SweepPrimLeft

/-!
# Sweep RAM primitives (WP-D2), part 7: the mathematics of `arrivalPos`

`arrivalPos` (design-merge-v2 §9.6 item 1) finds, for a walk position `x` of `chainModel C` and
a direction `σ`, a walk position `(p, h)` of the point `w = pos x` whose left sector contains the
arriving ray (`Sweep.Arrival`), or reports that there is none.  The positions of `w` on the walk:

* `w` inside a walk edge: the edge, and its **twin** (the same piece of the boundary traversed
  backwards: the other side of a chain edge on the tour, the other slit edge `5 ↔ 2m + 6`), at the
  same height code (`twin_pos_param`, `tour_twin`, `slit_twin`); an open vertical side of the box
  has no twin (`wall_unique`).  Exactly one of the edge and its twin has the arriving ray in its
  (half-plane) sector.
* `w` a vertex `v_k` of the chain: the tour vertices `6 + i` with `sideIdx i = k`, which are
  `candIdx m S k`, `candIdx m S (2m - k)` and, for the top vertex, `2m` (`cand_complete`,
  `vertex_positions`).  `candIdx m S j` inverts `i ↦ (S + i) mod 2m` without leaving `[0, 2m]`.
-/

namespace Chazelle.Core.SweepPrim

open Chazelle.Chain (sideE sideLeft)

@[expose] public section

/-! ## Inverting the tour index -/

variable {m S j k i p p' h e : ℕ} {t₀ t : ℝ}

/-- The tour step whose tour position is `j`, by one conditional subtraction. -/
def candIdx (m S j : ℕ) : ℕ := if j < S then j + (2 * m - S) else j - S

attribute [grind =] candIdx

theorem candIdx_mod (hS : S ≤ 2 * m) (hj : j < 2 * m) :
    (S + candIdx m S j) % (2 * m) = j ∧ candIdx m S j < 2 * m := by
  unfold candIdx
  split_ifs with h
  · refine ⟨?_, by omega⟩
    rw [show S + (j + (2 * m - S)) = j + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · exact ⟨by rw [show S + (j - S) = j by omega, Nat.mod_eq_of_lt hj], by omega⟩

section
variable (C : Chain) (β : Bool)

/-- The tour index of a candidate is the chain vertex of the tour position. -/
theorem sideIdx_candIdx (hj : j ≤ 2 * C.m) :
    candIdx C.m (C.sideS β) j ≤ 2 * C.m ∧ C.sideIdx β (candIdx C.m (C.sideS β) j) = sideE C.m j := by
  have hS := C.sideS_lt β
  rcases hj.lt_or_eq with hj | rfl
  · grind [candIdx_mod, Chain.sideIdx]
  · unfold candIdx
    rwd [ite_eq_right]
    refine ⟨by omega, ?_⟩
    rw [C.sideIdx_eq, show C.sideS β + (2 * C.m - C.sideS β) = 2 * C.m by omega, Nat.mod_self]
    grind

/-- **The candidate tour steps of a chain vertex.** -/
theorem cand_vertex (hk : k ≤ C.m) :
    (candIdx C.m (C.sideS β) k ≤ 2 * C.m ∧ C.sideIdx β (candIdx C.m (C.sideS β) k) = k) ∧
      (candIdx C.m (C.sideS β) (2 * C.m - k) ≤ 2 * C.m ∧
        C.sideIdx β (candIdx C.m (C.sideS β) (2 * C.m - k)) = k) := by
  grind [sideIdx_candIdx]

/-- **Every tour step of a chain vertex is a candidate.** -/
theorem cand_complete (hi : i ≤ 2 * C.m)
    (hk : C.sideIdx β i = k) :
    i = candIdx C.m (C.sideS β) k ∨ i = candIdx C.m (C.sideS β) (2 * C.m - k) ∨ i = 2 * C.m := by
  have hS := C.sideS_lt β
  have hm := C.one_le
  rcases hi.lt_or_eq with hi | hi
  · rw [C.sideIdx_eq] at hk
    have hj := Nat.mod_lt (C.sideS β + i) (show 0 < 2 * C.m by omega)
    set j := (C.sideS β + i) % (2 * C.m) with hjdef
    have hji : i = candIdx C.m (C.sideS β) j := by
      unfold candIdx
      by_cases h : C.sideS β + i < 2 * C.m
      · rw [Nat.mod_eq_of_lt h] at hjdef
        grind
      · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] at hjdef
        grind
    grind
  omega

end

/-! ## Twin edges -/

/-- **Twin edges**: an edge whose ends are those of `p` swapped carries the same points at the same
height codes, with the complementary parameter. -/
theorem twin_pos_param (M : Model) (Q : Polygon) (hh : 1 ≤ h)
    (h1 : M.wa p' = M.wb p) (h2 : M.wb p' = M.wa p) (hne : (M.wa p).2 ≠ (M.wb p).2) :
    M.pos Q ⟨p', h⟩ = M.pos Q ⟨p, h⟩ ∧ M.param Q ⟨p', h⟩ = 1 - M.param Q ⟨p, h⟩ := by
  grind [Model.pos, Model.param]

/-- The two slit edges are twins. -/
theorem slit_twin (C : Chain) :
    C.model.wa 5 = C.model.wb (2 * C.m + 6) ∧
      C.model.wb 5 = C.model.wa (2 * C.m + 6) := by
  simp only [Model.wa, Model.wb, Chain.model]
  refine ⟨?_, ?_⟩
  · rw [C.sideWalk_next_last, C.sideWalk_vtx_five, C.sideWalk_vtx_zero]
  · rwd [C.sideWalk_n C.sideBeta, Nat.mod_eq_of_lt, C.sideWalk_vtx_six, C.sideWalk_vtx_tour _ le_rfl,
      C.sideTour_two_m]

theorem slit_twin' (C : Chain) :
    C.model.wa (2 * C.m + 6) = C.model.wb 5 ∧
      C.model.wb (2 * C.m + 6) = C.model.wa 5 :=
  ⟨(slit_twin C).2.symm, (slit_twin C).1.symm⟩

/-- The twin tour step of tour edge `i`: the reversed tour position `2m - 1 - j`. -/
noncomputable def tourTwin (C : Chain) (i : ℕ) : ℕ :=
  candIdx C.m (C.sideS C.sideBeta) (2 * C.m - 1 - (C.sideS C.sideBeta + i) % (2 * C.m))

section
variable (C : Chain)

/-- **The twin of a tour edge.** -/
theorem tour_twin (hi : i < 2 * C.m) :
    tourTwin C i < 2 * C.m ∧
      C.model.wa (tourTwin C i + 6) = C.model.wb (i + 6) ∧
      C.model.wb (tourTwin C i + 6) = C.model.wa (i + 6) := by
  have hm := C.one_le
  have hj := Nat.mod_lt (C.sideS C.sideBeta + i) (show 0 < 2 * C.m by omega)
  set j := (C.sideS C.sideBeta + i) % (2 * C.m) with hjdef
  obtain ⟨h1, h2⟩ := auto candIdx_mod (j := 2 * C.m - 1 - j) (C.sideS_lt C.sideBeta)
  rw [← show tourTwin C i = candIdx C.m (C.sideS C.sideBeta) (2 * C.m - 1 - j) from rfl] at h1 h2
  refine ⟨h2, ?_, ?_⟩
  · simp only [Model.wa, Model.wb]
    rwd [show C.model.W = C.sideWalk C.sideBeta from rfl, C.sideWalk_next_tour _ hi,
      C.sideWalk_vtx_tour _ h2.le, C.sideWalk_vtx_tour]
    unfold Chain.sideTour
    congr 1
    rw [C.sideIdx_eq, h1, C.sideIdx_succ, ← hjdef]
    grind
  · simp only [Model.wa, Model.wb]
    rwd [show C.model.W = C.sideWalk C.sideBeta from rfl, C.sideWalk_next_tour _ h2,
      C.sideWalk_vtx_tour, C.sideWalk_vtx_tour _ hi.le]
    unfold Chain.sideTour
    congr 1
    rw [C.sideIdx_succ, h1, C.sideIdx_eq, ← hjdef]
    grind

/-! ## The positions of a point of a vertical side of the box -/

/-- **A point inside an open vertical side of the box has one position.** -/
theorem wall_unique (hP : C.P.Simple) (he : e = 1 ∨ e = 3)
    (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1) (hp : p < C.model.W.n) (ht : 0 ≤ t)
    (ht1 : t < 1) (heq : C.model.W.sidePt p t = C.model.W.sidePt e t₀) :
    p = e ∧ t = t₀ := by
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at heq hp
  have hR := C.radius_pos
  have hcb := C.coordBound_lt_radius
  obtain ⟨-, e1, -, e3, -⟩ := C.sidePt_box C.sideBeta t₀
  have hw : |((C.sideWalk C.sideBeta).sidePt e t₀).1| = C.radius ∧
      |((C.sideWalk C.sideBeta).sidePt e t₀).2| < C.radius ∧
      ((e = 1 ∧ ((C.sideWalk C.sideBeta).sidePt e t₀).1 = -C.radius) ∨
        (e = 3 ∧ ((C.sideWalk C.sideBeta).sidePt e t₀).1 = C.radius)) := by
    rcases he with rfl | rfl
    · rw [e1]; simp only [abs_neg, abs_of_pos hR, true_and]
      refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, by simp⟩
    · rw [e3]; simp only [abs_of_pos hR, true_and]
      refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, by simp⟩
  rw [← heq] at hw
  obtain ⟨hw1⟩ := hw
  rcases C.sideWalk_pos_cases C.sideBeta hp ht with hbox | ⟨i, hi, rfl, hit⟩
  · obtain ⟨-, hside⟩ := auto C.sideWalk_box_pt C.sideBeta
    have hpe' : p = e := by
      grind
    subst hpe'
    refine ⟨rfl, ?_⟩
    exact Geometry.lerp_injective (C.sideWalk_nd hP C.sideBeta p hp) heq
  · exfalso
    have := (C.abs_le_coordBound_of_mem_set (auto C.sideWalk_tour_pt_mem C.sideBeta)).1
    linarith

/-! ## The positions of a chain vertex -/

/-- **The positions of a vertex of the chain** are tour vertices of that vertex. -/
theorem vertex_positions (hP : C.P.Simple) (hk : k ≤ C.m)
    (hp : p < C.model.W.n) (ht : 0 ≤ t) (ht1 : t < 1)
    (heq : C.model.W.sidePt p t = C.vertex k) :
    t = 0 ∧ ∃ i, i ≤ 2 * C.m ∧ p = i + 6 ∧ C.sideIdx C.sideBeta i = k := by
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at heq hp
  rcases C.sideWalk_pos_cases C.sideBeta hp ht with hbox | ⟨i, hi, rfl, hit⟩
  · exact absurd (heq ▸ (C.vertex_mem_set hk)) (auto C.sideWalk_box_pt C.sideBeta).1
  · have ht0 : t = 0 := by
      rcases hi.lt_or_eq with hi' | hi'
      · by_contra h0
        obtain ⟨k', -, s, hs, hpt, -⟩ := C.sideTour_open C.sideBeta hi' (show t ∈ Set.Ioo 0 1 by grind)
        rw [hpt] at heq
        exact auto C.sideOpen_ne_vertex
      grind
    subst ht0
    refine ⟨rfl, i, hi, rfl, ?_⟩
    rw [Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_tour _ hi] at heq
    exact C.sideVertex_inj hP (C.sideIdx_le _ _) hk heq
