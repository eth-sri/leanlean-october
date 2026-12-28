module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Chain.Boundary
public import Chazelle.Jordan.Winding

/-!
# Sides of the double boundary: winding numbers, the corrected walk, and Lemma 2.1

This file applies the integer winding numbers of `Chazelle.Jordan.Winding` to the box model of
the subchain visibility map (`docs/design-subchain-model.md`, `Chazelle.Chain.Boundary`), and
proves the side-aware form of Chazelle's Lemma 2.1 for a corrected boundary walk.

## Winding numbers of the boundary walk

* `sideWindSum_boundaryWalk`: the winding number of `boundaryWalk C` equals that of the box
  polygon at every point (the doubled chain and the doubled slit cancel, now in `ℤ`);
* `sideWindSum_boxPoly`: the box polygon (counterclockwise) has winding number `1` on the
  half-open square `[-R, R) × [-R, R)` and `0` elsewhere;
* `sideWindSum_boundaryWalk_of_mem_dom` / `sideWindSum_boundaryWalk_eq_zero`: **the boundary walk
  has winding number `s₀ = 1` on `dom C` and `0` off `dom C ∪` walk.**

## The split walks of a chord

* `sideWind_chord_split`: for the two closed walks `Γ₁ = a, Q, b` and `Γ₂ = b, P, a` of
  `chord_splits_walk`, `windSum Γ₁ + windSum Γ₂ = windSum (boundaryWalk C)` everywhere, and each
  `windSum Γᵢ` is constant on every preconnected subset of `dom C \ c`.

**Warning (the values of `windSum Γ₁`).**  With `boundaryWalk C` as defined in
`Chazelle.Chain.Boundary`, the values of `windSum Γ₁` on `dom C \ c` are *not* always in
`{0, 1}`.  Example: the chain `v₀ = (1, 0)`, `v₁ = (0, 1)`, `v₂ = (-1, 0)` (top vertex `v₁`)
and the chord `c = [v₂, v₀]`.  The chain part of `boundaryWalk` is `v₁, v₂, v₁, v₀, v₁`, and
the only split at the endpoints of `c` gives `Γ₁ = v₂, v₁, v₀` (clockwise, winding `-1` in the
triangle `v₀ v₁ v₂`) and `Γ₂ = v₀, v₁, slitTop, box, slitTop, v₁, v₂` (winding `2` in the
triangle).  The reason is that at the top vertex `boundaryWalk` goes down the slit and then to
`v_{T+1}` in every case, while the geometric boundary of `dom C` must turn to the neighbour
which is first clockwise from the slit.  For the same reason the side-aware Lemma 2.1 fails for
`boundaryWalk` (the left sectors of its passages through the top vertex overlap).  The
corrected walk `sideWalk` below fixes the order at the top vertex.

## Circular order and left sectors

* `sideCcw B X A`: the direction `X` is strictly inside the counterclockwise arc from `B` to `A`
  (convex, reflex, half-turn and full-turn cases), with the sub-arc, asymmetry, rotation and
  coverage lemmas `sideCcw_sub_left`, `sideCcw_sub_right`, `sideCcw_asymm`, `sideCcw_rotate`,
  `sideCcw_or`;
* `sideLeftOf a v b x`: `x` is in the open left sector of the corner `a → v → b`;
  `sideSector` turns it into a `SectorSide` of `Chazelle.Jordan.Local`.

## Positions on a closed walk; the generic split

A *position* `(p, t)` (`p < W.n`, `0 ≤ t < 1`) of a closed walk `W` is the point
`sidePt W p t` on edge `p`; `sideLeft W p t` is its open left sector.  `SideClean`,
`SideSectorIn` and `SideAttach` (a segment leaving the position into its left sector) are the
local notions.  `sideArc_chain` chains the left sides of all positions of an arc of `W` into one
connected component, and **`sideArc_split`** shows: if a segment `[a, b]` attached at two
positions `A`, `B` separates `D₀`, the positions strictly inside the arc `A → B` face one
component `K₁` of `D₀ \ [a, b]`, those inside `B → A` face another component `K₂ ≠ K₁`.

## The corrected walk

`sideWalk β`: the box block (top of the slit, the four corners counterclockwise, top of the
slit), then the tour of the double boundary of the chain from the top vertex, leaving it towards
`v_{T+1}` (`β = true`) or `v_{T-1}` (`β = false`), and back up the slit.  `SideGood β` is the
order condition at the top vertex; `sideBeta` is the correct choice and `sideGood_sideBeta`
proves the condition for it.  `sideWalk_nd`, `sideWalk_trace`, `sideWalk_clean` and
`sideWalk_disj` are the hypotheses of the generic split for this walk.

## Main results

* **`side_lemma21`** / **`side_lemma21_sideBeta`** (side-aware Lemma 2.1): for chords `c ≠ d`
  attached at `A, B` and `D₁, D₂`, the positions `D₁` and `D₂` lie in the same arc of the walk
  cut at `A` and `B` (keys `p + t`, cyclic betweenness `sideInArc`): *no chord joins the two
  arcs of the double boundary cut by `c`*;
* **`side_attach_exists`**: every chord is attached to `sideWalk β` at two positions with
  distinct points (its endpoints); **`sideAttach_unique`**: at a given point the attaching
  position is unique;
* **`sideWindSum_sideWalk`**: the corrected walk has the winding number of `boundaryWalk` (`1` on
  `dom C`, `0` off `dom C ∪ set ∪ slit ∪ perimeter`).
-/

namespace Chazelle.Chain

@[expose] public section

open Set Filter Topology Metric Chazelle.Jordan
open Chazelle.Geometry (lerp lerp_fst lerp_snd lerp_zero lerp_one lerp_mem_segment point_ext
  point_ext_iff det_lerp det_lerp_self)

variable {u B A Y X a v b x c₀ U q q' w e e' : Point} {S D D₀ : Set Point}
  {r t₁ t₂ t t' ta tb lo hi ε s₀ : ℝ} {W : Polygon} {p N pa pb j i m k i' p' j' : ℕ} {β : Bool}

variable (C : Chain)

/-! ### The winding number of the boundary walk -/

/-! ### The split walks of a chord (Lemma 2.1, winding form) -/

/-! ### Circular order of directions -/

omit C in
/-- The cross product `u.1 v.2 - u.2 v.1`. -/
def sideCross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

omit C in
/-- The dot product. -/
def sideDot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

omit C in
/-- `X` lies strictly inside the counterclockwise arc of directions from `B` to `A`: the convex
case (`A` less than a half-turn from `B`), the reflex case, the half-turn case, and the full-turn
case (`A` in the direction of `B`: every direction except that of `B`). -/
def sideCcw (B X A : Point) : Prop :=
  (0 < sideCross B A ∧ 0 < sideCross B X ∧ 0 < sideCross X A) ∨
  (sideCross B A < 0 ∧ (0 < sideCross B X ∨ 0 < sideCross X A)) ∨
  (sideCross B A = 0 ∧ sideDot B A < 0 ∧ 0 < sideCross B X) ∨
  (sideCross B A = 0 ∧ 0 < sideDot B A ∧ (sideCross B X ≠ 0 ∨ sideDot B X < 0))

omit C in
theorem sideCross_self (u : Point) : sideCross u u = 0 := by unfold sideCross; ring

omit C in
theorem sideCross_swap (u v : Point) : sideCross v u = -sideCross u v := by unfold sideCross; ring

omit C in
theorem sideDot_comm (u v : Point) : sideDot v u = sideDot u v := by unfold sideDot; ring

omit C in
/-- The Plücker relation for four vectors of the plane. -/
theorem side_plucker (B X Y A : Point) :
    sideCross B X * sideCross Y A = sideCross B Y * sideCross X A + sideCross B A * sideCross Y X := by
  unfold sideCross; ring

omit C in
theorem side_dotCross (B X A : Point) :
    sideDot B X * sideCross B A = sideDot B B * sideCross X A + sideCross B X * sideDot B A := by
  unfold sideCross sideDot; ring

omit C in
theorem side_lagrange (B X : Point) :
    sideCross B X ^ 2 + sideDot B X ^ 2 = sideDot B B * sideDot X X := by
  unfold sideCross sideDot; ring

omit C in
theorem sideDot_self_pos (h : u ≠ 0) : 0 < sideDot u u := by
  unfold sideDot
  by_contra h'
  apply h
  exact Prod.ext (show u.1 = 0 by nlinarith [sq_nonneg u.1, sq_nonneg u.2]) (show u.2 = 0 by nlinarith [sq_nonneg u.1, sq_nonneg u.2])

omit C in
/-- `B` is not in the direction of `A` (the arc from `B` to `A` is not a full turn). -/
def sideNonSpike (B A : Point) : Prop := ¬ (sideCross B A = 0 ∧ 0 < sideDot B A)

set_option hygiene false

local macro "obtain_hx1" : tactic => `(tactic| (
    obtain ⟨hx1, hx2⟩ := hx
    rw [abs_lt] at hx1 hx2))

local macro "rw_sideLeftOf_iff_pos" : tactic => `(tactic| (
    rw [sideLeftOf_iff_pos (by simp only [det, slitTop]; nlinarith)] at hxl
    obtain ⟨h1, h2⟩ := hxl
    simp only [det, slitTop, one_mul] at h1 h2 hx))

local macro "refine_r_4" : tactic => `(tactic| (
    refine ⟨r, hr, fun x hx hxd hxl => ?_⟩))

local macro "have_hm3_2" : tactic => `(tactic| (
    have hm3 := min_le_left (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2))
    have hm4 := min_le_right (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2))))

local macro "rcases_side_mod_cases" : tactic => `(tactic| (
    rcases side_mod_cases (show 2 * C.m - C.topIdx + (2 * C.m - 1) < 2 * (2 * C.m) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind <;> grind <;> split_ifs <;> omega))

local macro "refine_i_3" : tactic => `(tactic| (
    refine ⟨i + 6, 0, by rw [sideWalk_n]; omega, le_rfl, one_pos, ?_, ?_⟩))

local macro "rcases_side_mod_cases_2" : tactic => `(tactic| (
    rcases side_mod_cases (show C.topIdx + (2 * C.m - 1) < 2 * (2 * C.m) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind <;> grind <;> split_ifs <;> omega))

local macro "rw_hq" : tactic => `(tactic| (
    rw [hq, mem_ball_iff_abs] at hx))

local macro "exact_auto" : tactic => `(tactic| (
    exact auto absurd (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' (C.sideS β) (show C.sideS β + i ≡ C.sideS β + 0 [MOD 2 * C.m] by rw [add_zero]; exact h)) hi hm2)))

local macro "have_hBB" : tactic => `(tactic| (
    have hBB := sideDot_self_pos hB
    have eBA : sideCross A B = -sideCross B A := sideCross_swap _ _
    have eBX : sideCross X B = -sideCross B X := sideCross_swap _ _))

local macro "rw_sideLeftOf_iff_pos_2" : tactic => `(tactic| (
    rw [sideLeftOf_iff_pos (by simp only [det]; nlinarith)] at hxl
    obtain ⟨h1, h2⟩ := hxl
    simp only [det, one_mul] at h1 h2 hx))

local macro "rintro_h1_3" : tactic => `(tactic| (
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)))

local macro "refine_r_5" : tactic => `(tactic| (
    refine ⟨r, hr, fun x hx hxd => ?_⟩
    rcases h x hx hxd with ⟨j, hj, hkj, hxj⟩ | ⟨hks, hxs⟩))

local macro "rcases_h1" : tactic => `(tactic| (
    rcases h1 with ⟨hbA, hbX, hxA⟩ | ⟨hbA, hX1⟩ | ⟨hbA, hdA, hbX⟩ | ⟨hbA, hdA, hX1⟩))

local macro "rcases_sideWalk_lt_cases" : tactic => `(tactic| (
    rcases C.sideWalk_lt_cases β hp with h5 | ⟨i, hi, rfl⟩ | rfl))

local macro "have_hta" : tactic => `(tactic| (
    have hta := abs_lt.1 C.abs_top_fst_lt_radius
    have htop := C.top_snd_lt_radius
    have htb := abs_le.1 (C.abs_le_coordBound_of_mem_set C.top_mem_set).2
    have hcR := C.coordBound_lt_radius
    obtain ⟨ht0, ht1⟩ := ht))

omit C in
/-- A direction on the closed ray of `A` is not strictly inside an arc ending at `A`. -/
theorem sideCcw_not_ray_right (hA : A ≠ 0) (hY : sideCross Y A = 0)
    (hYd : 0 ≤ sideDot Y A) : ¬ sideCcw B Y A := by
  have hAA := sideDot_self_pos hA
  -- `B × Y` is a nonnegative multiple of `B × A`
  have e1 : sideDot A A * sideCross B Y = sideDot Y A * sideCross B A := by
    grind [sideCross, sideDot]
  rintro_h1_3
  · grind
  · nlinarith [mul_nonneg hYd (le_of_lt (neg_pos.2 h1))]
  · grind
  · have : sideCross B Y = 0 := by
      grind
    grind
  · rw [h1, mul_zero] at e1
    have e2 : sideDot A A * sideDot B Y = sideDot Y A * sideDot B A := by
      unfold sideCross sideDot at *; grind
    rcases h3 with h3 | h3
    · grind
    · nlinarith [mul_nonneg hYd h2.le]

omit C in
theorem side_dotDot (B Y A : Point) :
    sideDot B Y * sideDot B A + sideCross B Y * sideCross B A = sideDot B B * sideDot Y A := by
  unfold sideCross sideDot; ring

section
variable (hB : B ≠ 0)
include hB

omit C in
/-- A direction on the closed ray of `B` is not strictly inside an arc starting at `B`. -/
theorem sideCcw_not_ray_left (hY : sideCross B Y = 0)
    (hYd : 0 ≤ sideDot B Y) : ¬ sideCcw B Y A := by
  have hBB := sideDot_self_pos hB
  have e1 := side_dotCross B Y A
  rw [hY, zero_mul, add_zero] at e1
  rintro_h1_3
  · grind
  · grind
  · nlinarith [mul_nonneg hYd (le_of_lt (neg_pos.2 h1))]
  all_goals grind

omit C in
/-- **Sub-arc (left part).**  If `X` is inside the arc from `B` to `A`, the arc from `B` to `X`
is contained in it. -/
theorem sideCcw_sub_left (h1 : sideCcw B X A)
    (h2 : sideCcw B Y X) : sideCcw B Y A := by
  have P1 := side_plucker B X Y A
  have D1 := side_dotCross B X A
  rcases h1 with ⟨hbA, hbX, hxA⟩ | ⟨hbA, hX⟩ | ⟨hbA, hdA, hbX⟩ | ⟨hbA, hdA⟩
  · rcases h2 with ⟨-, hbY, hyX⟩ | ⟨hbX', -⟩ | ⟨hbX', -⟩ | ⟨hbX', -⟩
    · refine Or.inl ⟨hbA, hbY, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hbY hxA, mul_pos hbA hyX, mul_nonpos_of_nonneg_of_nonpos hbX.le hc]
    all_goals grind
  · refine Or.inr (Or.inl ⟨hbA, ?_⟩)
    rcases h2 with ⟨-, hbY, -⟩ | ⟨hbX, h2⟩ | ⟨-, -, hbY⟩ | ⟨hbX, hdX, -⟩
    · grind
    · rcases h2 with hbY | hyX
      · grind
      · by_cases hbY : 0 < sideCross B Y
        · grind
        · push Not at hbY
          right
          by_contra hc
          push Not at hc
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hbY (show 0 < sideCross X A by
              grind).le, mul_pos (neg_pos.2 hbA) hyX,
            mul_nonneg (neg_pos.2 hbX).le (neg_nonneg.2 hc)]
    · grind
    · exfalso
      have hxA : 0 < sideCross X A := by
        grind
      rw [hbX, zero_mul, add_zero] at D1
      nlinarith [mul_pos hdX (neg_pos.2 hbA), mul_pos (sideDot_self_pos hB) hxA]
  all_goals grind [sideCcw, sideCcw_not_ray_left]

omit C in
/-- **Sub-arc (right part).**  If `X` is inside the arc from `B` to `A`, the arc from `X` to `A`
is contained in it. -/
theorem sideCcw_sub_right (hX : X ≠ 0) (hA : A ≠ 0)
    (h1 : sideCcw B X A) (h2 : sideCcw X Y A) : sideCcw B Y A := by
  have hBB := sideDot_self_pos hB
  have hXX := sideDot_self_pos hX
  have hAA := sideDot_self_pos hA
  have P1 := side_plucker B X Y A
  rcases_h1
  · rcases h2 with ⟨-, hxY, hyA⟩ | ⟨hxA', -⟩ | ⟨hxA', -⟩ | ⟨hxA', -⟩
    · refine Or.inl ⟨hbA, ?_, hyA⟩
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hbX hyA, mul_neg_of_pos_of_neg hbA (show sideCross Y X < 0 by grind [sideCross]),
        mul_nonpos_of_nonpos_of_nonneg hc hxA.le]
    all_goals grind
  · refine Or.inr (Or.inl ⟨hbA, ?_⟩)
    rcases h2 with ⟨-, -, hyA⟩ | ⟨hxA, h2⟩ | ⟨hxA, hdXA, hxY⟩ | ⟨hxA, hdXA, -⟩
    · grind
    · rcases h2 with hxY | hyA
      · by_cases hyA : 0 < sideCross Y A
        · grind
        · push Not at hyA
          left
          by_contra hc
          push Not at hc
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 < sideCross B X by
              grind).le hyA, mul_pos (neg_pos.2 hbA)
            (neg_pos.2 (show sideCross Y X < 0 by grind [sideCross])), mul_nonneg (neg_nonneg.2 hc) (neg_pos.2 hxA).le]
      grind
    · right
      have D := side_dotCross X A Y
      rw [hxA, zero_mul, add_zero, show sideCross A Y = -sideCross Y A from sideCross_swap _ _] at D
      nlinarith [mul_neg_of_neg_of_pos hdXA hxY]
    · exfalso
      have hbX : 0 < sideCross B X := by
        grind
      have D := side_dotCross A X B
      have e2 : sideCross A B = -sideCross B A := sideCross_swap _ _
      have e3 : sideCross X B = -sideCross B X := sideCross_swap _ _
      have e4 : sideDot A X = sideDot X A := sideDot_comm _ _
      rw [show sideCross A X = -sideCross X A from sideCross_swap _ _, e2, e3, e4, hxA] at D
      nlinarith [mul_pos hdXA (neg_pos.2 hbA)]
  · have D := side_dotCross B A X
    rw [hbA, zero_mul, add_zero, show sideCross A X = -sideCross X A from sideCross_swap _ _] at D
    have hxA : 0 < sideCross X A := by nlinarith [mul_neg_of_neg_of_pos hdA hbX]
    rcases h2 with ⟨-, hxY, hyA⟩ | ⟨hxA', -⟩ | ⟨hxA', -⟩ | ⟨hxA', -⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hbA, hdA, ?_⟩))
      have hxY' : sideCross Y X < 0 := by grind [sideCross]
      rw [hbA, zero_mul, add_zero] at P1
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hbX hyA, mul_nonpos_of_nonpos_of_nonneg hc hxA.le]
    all_goals grind
  · refine Or.inr (Or.inr (Or.inr ⟨hbA, hdA, ?_⟩))
    by_contra hc
    push Not at hc
    obtain ⟨hbY, hdY⟩ := hc
    have D := side_dotCross B Y A
    have DD := side_dotDot B Y A
    have hdYA : 0 ≤ sideDot Y A := by nlinarith [mul_nonneg hdY hdA.le]
    grind [sideCcw_not_ray_right]

omit C in
/-- **Complementary arcs are disjoint** (unless the arc is a full turn). -/
theorem sideCcw_asymm (hns : sideNonSpike B A)
    (h1 : sideCcw B X A) : ¬ sideCcw A X B := by
  have_hBB
  have eXA : sideCross A X = -sideCross X A := sideCross_swap _ _
  intro h2
  rcases h1 with ⟨hbA, hbX, hxA⟩ | ⟨hbA, hX⟩ | ⟨hbA, hdA, hbX⟩ | ⟨hbA, hdA, hX⟩
  · grind [sideCcw]
  · grind [sideCcw]
  · have D := side_dotCross B A X
    rw [hbA, zero_mul, add_zero] at D
    rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · linarith
    · linarith
    · nlinarith [mul_neg_of_neg_of_pos hdA hbX]
    grind [sideDot]
  · exact auto hns

omit C in
/-- **Rotation**: if `X` is inside the arc from `B` to `A`, then `A` is inside the arc from `X`
to `B` (unless the arc is a full turn). -/
theorem sideCcw_rotate (hX : X ≠ 0) (hns : sideNonSpike B A)
    (h1 : sideCcw B X A) : sideCcw X A B := by
  have_hBB
  rcases_h1
  · grind [sideCcw]
  · rcases lt_trichotomy (sideCross B X) 0 with hbX | hbX | hbX
    · grind [sideCcw]
    · have D := side_dotCross B X A
      have hL := side_lagrange B X
      rw [hbX] at hL
      rcases lt_trichotomy (sideDot X B) 0 with hd | hd | hd
      · grind [sideCcw]
      · exfalso
        rw [sideDot_comm] at hd
        nlinarith [mul_pos hBB (sideDot_self_pos hX)]
      grind [sideCcw]
    grind [sideCcw]
  · have D := side_dotCross B A X
    rw [hbA, zero_mul, add_zero] at D
    have eXA : sideCross A X = -sideCross X A := sideCross_swap _ _
    have hxA : 0 < sideCross X A := by nlinarith [mul_neg_of_neg_of_pos hdA hbX]
    grind [sideCcw]
  · exact auto absurd _ hns

end

/-! ### Left sectors at a corner -/

omit C in
/-- `x` lies in the open left sector of the corner `a → v → b`: the direction of `x - v` is
strictly inside the counterclockwise arc from the direction of `b - v` to that of `a - v`. -/
def sideLeftOf (a v b x : Point) : Prop := sideCcw (b - v) (x - v) (a - v)

omit C in
theorem sideCross_corner (a v b : Point) : sideCross (b - v) (a - v) = det a v b := by
  unfold sideCross det; simp only [Prod.fst_sub, Prod.snd_sub]; ring

omit C in
theorem sideCross_out (v b x : Point) : sideCross (b - v) (x - v) = det v b x := by
  unfold sideCross det; simp only [Prod.fst_sub, Prod.snd_sub]; ring

omit C in
theorem sideCross_in (a v x : Point) : sideCross (x - v) (a - v) = det a v x := by
  unfold sideCross det; simp only [Prod.fst_sub, Prod.snd_sub]; ring

omit C in
theorem sub_ne_zero_of_ne' (h : a ≠ v) : a - v ≠ 0 := sub_ne_zero.2 h

omit C in
/-- Left sector of a left turn: the intersection of the two left half-planes. -/
theorem sideLeftOf_iff_pos (h : 0 < det a v b) :
    sideLeftOf a v b x ↔ 0 < 1 * det a v x ∧ 0 < 1 * det v b x := by
  grind [sideLeftOf, sideCcw, sideCross_corner]

omit C in
/-- Left sector of a right turn: the union of the two left half-planes. -/
theorem sideLeftOf_iff_neg (h : det a v b < 0) :
    sideLeftOf a v b x ↔ 0 < (-1) * det b v x ∨ 0 < (-1) * det v a x := by
  grind [sideLeftOf, sideCcw, sideCross_corner]

omit C in
/-- Left sector of a straight corner: the left half-plane. -/
theorem sideLeftOf_iff_zero (hbv : b ≠ v) (h : det a v b = 0)
    (hd : sideDot (b - v) (a - v) < 0) : sideLeftOf a v b x ↔ 0 < 1 * det a v x := by
  have hBB := sideDot_self_pos (sub_ne_zero_of_ne' hbv)
  have D := side_dotCross (b - v) (x - v) (a - v)
  rw [sideCross_corner a v b, h, mul_zero, sideCross_out v b x, sideCross_in a v x] at D
  unfold sideLeftOf sideCcw
  rw [sideCross_corner a v b, sideCross_out v b x, sideCross_in a v x, h, one_mul]
  constructor
  · rintro_h1_2
    · grind
    · grind
    · nlinarith [mul_pos h3 (neg_pos.2 hd)]
    grind
  · intro h1
    refine Or.inr (Or.inr (Or.inl ⟨rfl, hd, ?_⟩))
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hBB h1, mul_nonneg (neg_nonneg.2 hc) (neg_pos.2 hd).le]

omit C in
/-- **Sector lemma.**  At a corner `a → v → b` with `a ≠ v ≠ b`, if no point of `S` near `v`
lies in the open left sector, then the left sector near `v` is a preconnected set avoiding `S`
which contains the left offset points of both edges near `v` (including the full-turn case
`a = b`). -/
theorem sideSector (hav : a ≠ v) (hbv : b ≠ v)
    (hr : 0 < r) (hS : ∀ x ∈ ball v r, x ∈ S → ¬ sideLeftOf a v b x) :
    SectorSide S (ball v r ∩ {x | sideLeftOf a v b x}) a v b 1 := by
  have hS0 : ∀ x ∈ ball v r, x ∈ (∅ : Set Point) →
      x ∈ Chazelle.segment a v ∨ x ∈ Chazelle.segment v b := by grind
  rcases lt_trichotomy (det a v b) 0 with hneg | hzero | hpos
  · have hss := (auto sectorSide_pos_right _ hbv hav.symm hr (show ∀ x ∈ ball v r, x ∈ (∅) →
        x ∈ Chazelle.segment b v ∨ x ∈ Chazelle.segment v a by grind)).reverse
    rw [neg_neg, show (ball v r ∩ {x | 0 < (-1) * det b v x}) ∪ (ball v r ∩ {x | 0 < (-1) * det v a x}) =
        ball v r ∩ {x | sideLeftOf a v b x} by
        ext x
        grind [sideLeftOf_iff_neg]] at hss
    grind [SectorSide]
  · by_cases hd : sideDot (b - v) (a - v) < 0
    · have hss := sectorSide_zero hzero (by
          unfold sideDot at hd; simp only [Prod.fst_sub, Prod.snd_sub] at hd; linarith) hav hr hS0 one_ne_zero
      rw [show ball v r ∩ {x | 0 < 1 * det a v x} = ball v r ∩ {x | sideLeftOf a v b x} by
          grind [sideLeftOf_iff_zero]] at hss
      grind [SectorSide]
    · -- the full turn: `b` in the direction of `a`
      push Not at hd
      have hBB := sideDot_self_pos (sub_ne_zero_of_ne' hbv)
      set B := b - v with hB
      have hL := side_lagrange B (a - v)
      rw [sideCross_corner, hzero] at hL
      have hdpos : 0 < sideDot B (a - v) := by
        rcases hd.lt_or_eq with h | h
        · omega
        · exfalso; nlinarith [mul_pos hBB (sideDot_self_pos (sub_ne_zero_of_ne' hav))]
      have hspike : ∀ x, sideLeftOf a v b x ↔ (sideCross B (x - v) ≠ 0 ∨ sideDot B (x - v) < 0) := by
        grind [sideLeftOf, sideCcw, sideCross_corner]
      -- the three convex pieces
      set J : Point := (-B.2, B.1) with hJ
      have hcrossJ : ∀ x : Point, sideCross B (x - v) = det v b x := (sideCross_out v b)
      set H1 := ball v r ∩ {x | 0 < 1 * det v b x}
      set H2 := ball v r ∩ {x | 0 < (-1) * det v b x}
      set F := ball v r ∩ {x | 0 < 1 * det v (v + J) x}
      have hU : ball v r ∩ {x | sideLeftOf a v b x} = (H1 ∪ F) ∪ (H2 ∪ F) := by
        ext x
        simp only [H1, H2, F, mem_union, mem_inter_iff, mem_ofPred_eq, hspike, hcrossJ, show ∀ x : Point, sideDot B (x - v) = -det v (v + J) x by
            intro x; unfold sideDot det; simp only [hJ, hB, Prod.fst_sub, Prod.snd_sub,
              Prod.fst_add, Prod.snd_add]; ring,
          one_mul, neg_one_mul]
        grind
      have hcF : IsPreconnected F :=
        ((convex_ball v r).inter (convex_det_pos v (v + J) 1)).isPreconnected
      -- common points
      have hBn : 0 < ‖(-B + J)‖ + ‖(-B - J)‖ + 1 := by positivity
      set ε := r / (‖(-B + J)‖ + ‖(-B - J)‖ + 1) with hε
      have hε0 : 0 < ε := div_pos hr hBn
      have hεb : ∀ w : Point, ‖w‖ ≤ ‖(-B + J)‖ + ‖(-B - J)‖ → v + ε • w ∈ ball v r := by
        intro w hw
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        calc ε * ‖w‖ ≤ ε * (‖(-B + J)‖ + ‖(-B - J)‖) :=
              mul_le_mul_of_nonneg_left hw hε0.le
          _ < ε * (‖(-B + J)‖ + ‖(-B - J)‖ + 1) := by nlinarith
          _ = r := div_mul_cancel₀ _ hBn.ne'
      have hdetvb : ∀ w : Point, det v b (v + ε • w) = ε * sideCross B w := by
        intro w; unfold det sideCross; simp only [hB, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
      have hdetJ : ∀ w : Point, det v (v + J) (v + ε • w) = -(ε * sideDot B w) := by
        intro w; unfold det sideDot; simp only [hJ, hB, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]; ring
      have hdt1 : sideDot B (-B + J) = -sideDot B B := by
        unfold sideDot; simp only [hJ, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring
      have hcr2 : sideCross B (-B - J) = -sideDot B B := by
        unfold sideCross sideDot; simp only [hJ, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
          Prod.snd_neg]; ring
      have hdt2 : sideDot B (-B - J) = -sideDot B B := by
        unfold sideDot; simp only [hJ, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
      have hp1 : v + ε • (-B + J) ∈ H1 ∩ F := by
        refine ⟨⟨hεb _ (by linarith [norm_nonneg (-B - J)]), ?_⟩,
          ⟨hεb _ (by linarith [norm_nonneg (-B - J)]), ?_⟩⟩
        · show 0 < 1 * det v b _
          rw [one_mul, hdetvb, show sideCross B (-B + J) = sideDot B B by
              unfold sideCross sideDot; simp only [hJ, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
                Prod.snd_neg]; ring]; exact mul_pos hε0 hBB
        · show 0 < 1 * det v (v + J) _
          rw [one_mul, hdetJ, hdt1]; nlinarith [mul_pos hε0 hBB]
      have hp2 : v + ε • (-B - J) ∈ H2 ∩ F := by
        refine ⟨⟨hεb _ (by linarith [norm_nonneg (-B + J)]), ?_⟩,
          ⟨hεb _ (by linarith [norm_nonneg (-B + J)]), ?_⟩⟩
        all_goals grind
      refine ⟨by grind, hU ▸ (((((convex_ball v r).inter (convex_det_pos v b 1)).isPreconnected).union _ hp1.1 hp1.2 hcF).union _ (Or.inr hp1.2) (Or.inr hp1.2) ((((convex_ball v r).inter (convex_det_pos v b (-1))).isPreconnected).union _ hp2.1 hp2.2 hcF)), ?_⟩
      -- the offset points
      have_h1
      filter_upwards [eventually_offset_mem 1 isOpen_ball hs1,
        eventually_offset_mem 1 isOpen_ball hs2, self_mem_nhdsWithin] with δ hδ1 hδ2 hδ0
      have hδ0' : 0 < δ := hδ0
      refine ⟨⟨hδ1, ?_⟩, ⟨hδ2, ?_⟩⟩
      · show sideLeftOf a v b _
        rw [hspike]
        left
        rw [hcrossJ, det_offset_gen, det_lerp, Geometry.det_self_outer, Geometry.det_cyclic a v b, hzero, show det v b (v + nrm a v) = -sideDot B (a - v) by
            unfold det nrm sideDot; simp only [hB, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
              Prod.snd_sub]; ring]
        rw [show (1 - (1 - s)) * 0 + (1 - s) * 0 + 1 * δ * -sideDot B (a - v) =
            -(δ * sideDot B (a - v)) by ring]
        exact neg_ne_zero.2 (mul_pos hδ0' hdpos).ne'
      · show sideLeftOf a v b _
        rw [hspike]
        left
        rw [hcrossJ, det_offset]
        exact (mul_pos (by linarith) (sqLen_pos hbv.symm)).ne'
  · have hss := sectorSide_pos_left hpos hav hbv.symm hr hS0
    rw [show ball v r ∩ ({x | 0 < 1 * det a v x} ∩ {x | 0 < 1 * det v b x}) =
        ball v r ∩ {x | sideLeftOf a v b x} by
        ext x
        grind [sideLeftOf_iff_pos]] at hss
    grind [SectorSide]

/-! ### Chaining left sides along edges and around corners -/

section
variable (huv : u ≠ v)
include huv

omit C in
/-- **Parallelogram lemma.**  If near every point of the segment `u v` with parameter in
`[t₁, t₂]` the set `S` lies in the closed right half-plane of `u → v`, then a thin
parallelogram of left offset points over `(t₁, t₂)` avoids `S`. -/
theorem sideEdge_par
    (hS : ∀ t ∈ Icc t₁ t₂, ∃ r > 0, ∀ x ∈ ball (lerp u v t) r, x ∈ S → det u v x ≤ 0) :
    ∃ δ₀ > 0, par u v 1 t₁ t₂ δ₀ ⊆ Sᶜ := by
  set K := lerp u v '' Icc t₁ t₂ with hK
  have hKc : IsCompact K := isCompact_Icc.image (Geometry.continuous_lerp u v)
  set O := {y | ∃ t ∈ Icc t₁ t₂, ∃ r > 0, y ∈ ball (lerp u v t) r ∧
    ∀ x ∈ ball (lerp u v t) r, x ∈ S → det u v x ≤ 0} with hO
  obtain ⟨δ', hδ', hthick⟩ := hKc.exists_thickening_subset_open (show IsOpen O by
      rw [Metric.isOpen_iff]
      rintro y ⟨t, ht, r, hr, hy, hball⟩
      obtain ⟨ε⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
      grind) (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr, hball⟩ := hS t ht
      exact ⟨t, ht, r, hr, mem_ball_self hr, hball⟩)
  have hden : 0 < ‖nrm u v‖ + 1 := by positivity
  refine ⟨δ' / (‖nrm u v‖ + 1), by positivity, ?_⟩
  rintro x ⟨t, δ, ht1, ht2, hδ1, hδ2, rfl⟩ hxS
  obtain ⟨t', -, r, -, hy, hball⟩ := hthick (show offset u v t (1 * δ) ∈ thickening δ' K by
      rw [mem_thickening_iff]
      refine ⟨lerp u v t, by grind, ?_⟩
      unfold offset
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, one_mul, abs_of_pos hδ1]
      calc δ * ‖nrm u v‖ ≤ δ * (‖nrm u v‖ + 1) := by nlinarith
        _ < δ' / (‖nrm u v‖ + 1) * (‖nrm u v‖ + 1) := mul_lt_mul_of_pos_right hδ2 hden
        _ = δ' := div_mul_cancel₀ _ hden.ne')
  have := auto hball
  rw [det_offset, one_mul] at this
  nlinarith [mul_pos hδ1 (sqLen_pos huv)]

omit C in
/-- The left offset points of the segment `u → v` at parameter `t` lie in `K` for all small
offsets. -/
def SideFaces (K : Set Point) (u v : Point) (t : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] 0, offset u v t δ ∈ K

omit C in
/-- **Along an edge.**  If the complement of `D` stays in the closed right half-plane of
`u → v` near the points of parameter in `[t₁, t₂]`, then the left offset points at all
parameters in `(t₁, t₂)` lie in one component of `D`. -/
theorem sideFaces_edge
    (hS : ∀ s ∈ Icc t₁ t₂, ∃ r > 0, ∀ x ∈ ball (lerp u v s) r, x ∉ D → det u v x ≤ 0)
    (ht : t ∈ Ioo t₁ t₂) (ht' : t' ∈ Ioo t₁ t₂)
    (h : SideFaces (connectedComponentIn D c₀) u v t) :
    SideFaces (connectedComponentIn D c₀) u v t' := by
  obtain ⟨δ₀, hδ₀, hpar⟩ := sideEdge_par huv (S := Dᶜ) hS
  obtain ⟨δ, hδK, hδ⟩ := (h.and (Ioo_mem_nhdsGT hδ₀)).exists
  have hx : offset u v t (1 * δ) ∈ par u v 1 t₁ t₂ δ₀ := offset_mem_par ht.1 ht.2 hδ.1 hδ.2
  rw [one_mul] at hx
  have hsub : par u v 1 t₁ t₂ δ₀ ⊆ connectedComponentIn D c₀ := by
    rw [connectedComponentIn_eq hδK]
    exact auto (convex_par u v 1 t₁ t₂ δ₀).isPreconnected.subset_connectedComponentIn
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ' hδ'
  grind [par]

end

omit C in
/-- **Around a corner.**  If the left sector at the corner `a → v → b` is joined by a
preconnected set avoiding `Dᶜ`, and the left offset points of `a → v` near `v` lie in a
component of `D`, then so do those of `v → b` near `v`, and the whole sector. -/
theorem sideFaces_corner {U : Set Point}
    (hU : SectorSide Dᶜ U a v b 1)
    (h : ∀ᶠ s in 𝓝[>] 0, SideFaces (connectedComponentIn D c₀) a v (1 - s)) :
    U ⊆ connectedComponentIn D c₀ ∧
      ∀ᶠ s in 𝓝[>] 0, SideFaces (connectedComponentIn D c₀) v b s := by
  obtain ⟨hUS, hUc, hoff⟩ := hU
  obtain ⟨s, hs1, hs2⟩ := (hoff.and h).exists
  obtain ⟨δ, hδ1, hδ2⟩ := (hs1.and hs2).exists
  rw [one_mul] at hδ1
  have hUK : U ⊆ connectedComponentIn D c₀ := by
    rw [connectedComponentIn_eq hδ2]
    exact auto hUc.subset_connectedComponentIn hδ1.1
  refine ⟨hUK, ?_⟩
  filter_upwards_hoff
  grind

/-! ### Positions on a closed walk and their left sectors -/

omit C in
/-- The point of the closed walk `W` at position `(p, t)`: parameter `t` on edge `p`. -/
noncomputable def _root_.Chazelle.Polygon.sidePt (W : Polygon) (p : ℕ) (t : ℝ) : Point :=
  lerp (W.vtx p) (W.vtx ((p + 1) % W.n)) t

omit C in
/-- The point before position `(p, t)`: the previous vertex if `t = 0` (a vertex of the walk),
the start of edge `p` otherwise. -/
noncomputable def _root_.Chazelle.Polygon.sidePrev (W : Polygon) (p : ℕ) (t : ℝ) : Point :=
  if t = 0 then W.vtx ((p + W.n - 1) % W.n) else W.vtx p

omit C in
/-- The point after position `(p, t)`: the end of edge `p`. -/
noncomputable def _root_.Chazelle.Polygon.sideNext (W : Polygon) (p : ℕ) : Point := W.vtx ((p + 1) % W.n)

omit C in
/-- `x` lies in the open left sector of the walk `W` at position `(p, t)`: the left sector of the
corner `sidePrev → sidePt → sideNext` (for `0 < t < 1` the open left half-plane of edge `p`). -/
def sideLeft (W : Polygon) (p : ℕ) (t : ℝ) (x : Point) : Prop :=
  sideLeftOf (W.sidePrev p t) (W.sidePt p t) (W.sideNext p) x

omit C in
/-- Position `(p, t)` is clean for `D`: near its point, no point outside `D` lies in its left
sector. -/
def SideClean (W : Polygon) (D : Set Point) (p : ℕ) (t : ℝ) : Prop :=
  ∃ r > 0, ∀ x ∈ ball (W.sidePt p t) r, x ∉ D → ¬ sideLeft W p t x

omit C in
/-- The small left sector of `W` at position `(p, t)` lies in `K`. -/
def SideSectorIn (W : Polygon) (K : Set Point) (p : ℕ) (t : ℝ) : Prop :=
  ∃ r > 0, ∀ x ∈ ball (W.sidePt p t) r, sideLeft W p t x → x ∈ K

omit C in
/-- The set `d` **attaches** to the walk `W` at position `(p, t)`: the point of the position lies
on `d`, and the points of `d` near it lie in the open left sector of the walk there. -/
def _root_.Chazelle.Polygon.SideAttach (W : Polygon) (d : Set Point) (p : ℕ) (t : ℝ) : Prop :=
  p < W.n ∧ 0 ≤ t ∧ t < 1 ∧ W.sidePt p t ∈ d ∧
    ∃ r > 0, ∀ x ∈ d, x ≠ W.sidePt p t → dist x (W.sidePt p t) < r → sideLeft W p t x

omit C in
/-- Cyclic betweenness of keys: `x` is strictly between `a` and `b` going up from `a` (and
wrapping around). -/
def sideInArc (a b x : ℝ) : Prop := if a < b then a < x ∧ x < b else (a < x ∨ x < b)

omit C in
theorem sidePt_zero (W : Polygon) (p : ℕ) : W.sidePt p 0 = W.vtx p := by
  grind [Polygon.sidePt]

omit C in
/-- At a vertex position the left sector is that of the corner of the walk. -/
theorem sideLeft_zero (W : Polygon) (p : ℕ) (x : Point) :
    sideLeft W p 0 x ↔
      sideLeftOf (W.vtx ((p + W.n - 1) % W.n)) (W.vtx p) (W.vtx ((p + 1) % W.n)) x := by
  unfold sideLeft Polygon.sidePrev Polygon.sideNext
  grind [Polygon.sidePt]

section
variable (hne : W.vtx p ≠ W.vtx ((p + 1) % W.n)) (ht : t ∈ Ioo 0 1)
include hne ht

omit C in
/-- At a position inside an edge the left sector is the open left half-plane of the edge. -/
theorem sideLeft_edge
    (x : Point) :
    sideLeft W p t x ↔ 0 < det (W.vtx p) (W.vtx ((p + 1) % W.n)) x := by
  set u := W.vtx p
  set v := W.vtx ((p + 1) % W.n)
  unfold sideLeft Polygon.sidePrev Polygon.sideNext
  rw [ite_eq_right ht.1.ne']
  unfold Polygon.sidePt
  rw [auto sideLeftOf_iff_zero ((lerp_ne_right hne ht.2).symm) _ (by
      have := sqLen_pos hne
      unfold sideDot sqLen at *
      simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd]
      nlinarith [mul_pos (mul_pos ht.1 (sub_pos.2 ht.2)) this]), one_mul, Geometry.det_lerp_mid, Geometry.det_self_left]
  constructor
  · intro h; nlinarith [ht.1]
  · intro h; nlinarith [mul_pos ht.1 h]

omit C in
/-- From the left offsets at a clean position inside an edge to the whole small sector. -/
theorem sideSectorIn_of_faces
    (hcl : SideClean W D p t)
    (hf : SideFaces (connectedComponentIn D c₀) (W.vtx p) (W.vtx ((p + 1) % W.n)) t) :
    SideSectorIn W (connectedComponentIn D c₀) p t := by
  obtain ⟨r, hr, hcl⟩ := hcl
  set H := ball (W.sidePt p t) r ∩ {x | 0 < 1 * det (W.vtx p) (W.vtx ((p + 1) % W.n)) x}
  obtain ⟨δ, h1, h2⟩ := ((show ∀ᶠ δ in 𝓝[>] 0, offset (W.vtx p) (W.vtx ((p + 1) % W.n)) t (1 * δ) ∈ H by
      filter_upwards [eventually_offset_mem 1 isOpen_ball (mem_ball_self hr), self_mem_nhdsWithin]
        with δ hδ hδ0
      refine ⟨hδ, ?_⟩
      show 0 < 1 * det _ _ _
      rw [det_offset]
      nlinarith [mul_pos hδ0 (sqLen_pos hne)]).and hf).exists
  rw [one_mul] at h1
  have hHK : H ⊆ connectedComponentIn D c₀ := by
    rw [connectedComponentIn_eq h2]
    exact (((convex_ball _ r).inter (convex_det_pos _ _ 1)).isPreconnected).subset_connectedComponentIn h1 (by grind [sideLeft_edge])
  grind [SideSectorIn, sideLeft_edge]

end

omit C in
/-- Decomposition of an arc of positions: a position strictly between `A = (pa, ta)` and
`B = (pb, tb)` lies on edge `(pa + j) % N` for some `j ≤ L = (pb + N - pa) % N`, after `A` if
`j = 0`, before `B` if `j = L`. -/
theorem sideInArc_cases (hpa : pa < N) (hpb : pb < N)
    (hp : p < N) (hab : pa ≠ pb) (hta : 0 ≤ ta) (hta1 : ta < 1) (htb : 0 ≤ tb) (htb1 : tb < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) (h : sideInArc (pa + ta) (pb + tb) (p + t)) :
    ∃ j, j ≤ (pb + N - pa) % N ∧ p = (pa + j) % N ∧ (j = 0 → ta < t) ∧
      (j = (pb + N - pa) % N → t < tb) := by
  -- natural-number consequences of real key inequalities
  have key1 : ∀ {q r : ℕ} {u w : ℝ}, 0 ≤ u → w < 1 → q + u < r + w → q ≤ r := by
    intro q r u w hu hw h
    by_contra hc
    push Not at hc
    have : (r : ℝ) + 1 ≤ q := by exact_mod_cast hc
    linarith
  have key2 : ∀ {q : ℕ} {u w : ℝ}, q + u < q + w → u < w := by
    grind
  unfold sideInArc at h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [ite_eq_left (by
        have : (pa : ℝ) + 1 ≤ pb := by exact_mod_cast hlt
        linarith)] at h
    obtain ⟨h1, h2⟩ := h
    have hp1 := key1 hta ht1 h1
    have hp2 := key1 ht htb1 h2
    have hL : (pb + N - pa) % N = pb - pa := by
      rwd [show pb + N - pa = (pb - pa) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
    refine ⟨p - pa, by omega, ?_, ?_, ?_⟩
    · rw [show pa + (p - pa) = p by omega, Nat.mod_eq_of_lt hp]
    · intro hj
      have : p = pa := by omega
      grind
    · intro hj
      rw [hL] at hj
      have : p = pb := by omega
      grind
  · rw [auto ite_eq_right] at h
    have hL : (pb + N - pa) % N = pb + N - pa := auto Nat.mod_eq_of_lt
    rcases h with h1 | h2
    · have hp1 := key1 hta ht1 h1
      refine ⟨p - pa, by omega, ?_, ?_, ?_⟩
      · rw [show pa + (p - pa) = p by omega, Nat.mod_eq_of_lt hp]
      · intro hj
        have : p = pa := by omega
        grind
      omega
    · have hp2 := key1 ht htb1 h2
      refine ⟨p + N - pa, by omega, ?_, ?_, ?_⟩
      · rw [show pa + (p + N - pa) = p + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · omega
      · intro hj
        have : p = pb := by omega
        grind

omit C in
/-- Along an edge of a walk: if all positions `(q, s)` with `s ∈ (lo, hi)` are clean for `D`,
the left offsets at all parameters in `(lo, hi)` lie in one component of `D`. -/
theorem sideFaces_walk_edge {q : ℕ}
    (hne : W.vtx q ≠ W.vtx ((q + 1) % W.n)) (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hcl : ∀ s ∈ Ioo lo hi, SideClean W D q s) (ht : t ∈ Ioo lo hi)
    (hf : SideFaces (connectedComponentIn D c₀) (W.vtx q) (W.vtx ((q + 1) % W.n)) t)
 (ht' : t' ∈ Ioo lo hi) :
    SideFaces (connectedComponentIn D c₀) (W.vtx q) (W.vtx ((q + 1) % W.n)) t' := by
  set t₁ := (lo + min t t') / 2
  set t₂ := (hi + max t t') / 2
  have h4 : t₁ < t' := by grind
  have h6 : t' < t₂ := by grind
  refine sideFaces_edge hne ?_ ⟨(show t₁ < t by grind), (show t < t₂ by grind)⟩ (by grind) hf
  intro s hs
  obtain ⟨r, hr, hcl'⟩ := auto hcl s
  refine_r_3
  have := hcl' x hx hxD
  grind [sideLeft_edge]

omit C in
theorem side_mod_cases {x : ℕ} (hx : x < 2 * N) :
    (x < N ∧ x % N = x) ∨ (N ≤ x ∧ x % N = x - N) := by
  rcases lt_or_ge x N with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rwd [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]

omit C in
theorem side_idx_succ (_hN : 0 < N) (a j : ℕ) :
    ((a + j) % N + 1) % N = (a + (j + 1)) % N := by
  grind

omit C in
theorem side_idx_prev (hN : 0 < N) (a j : ℕ) :
    ((a + (j + 1)) % N + N - 1) % N = (a + j) % N := by
  rw [← side_idx_succ hN]
  have hy := Nat.mod_lt (a + j) hN
  rcases lt_or_eq_of_le (show (a + j) % N + 1 ≤ N by omega) with h | h
  · rw [Nat.mod_eq_of_lt h, show (a + j) % N + 1 + N - 1 = (a + j) % N + N by omega,
      Nat.add_mod_right, Nat.mod_mod]
  · rw [h, Nat.mod_self, show 0 + N - 1 = (a + j) % N by omega, Nat.mod_mod]

section
variable (hpa : pa < N)
include hpa

omit C in
theorem side_arcLen_pos (hpb : pb < N) (hab : pa ≠ pb) :
    1 ≤ (pb + N - pa) % N := by
  rcases side_mod_cases (show pb + N - pa < 2 * N by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

omit C in
theorem side_arcLen_end (hpb : pb < N) :
    (pa + (pb + N - pa) % N) % N = pb := by
  rcases side_mod_cases (show pb + N - pa < 2 * N by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    rcases side_mod_cases (show pa + (pb + N - pa) < 2 * N by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      omega
  · rw [h2]
    rcases side_mod_cases (show pa + (pb + N - pa - N) < 2 * N by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      omega

omit C in
theorem side_arc_ne_start (hj1 : 1 ≤ j) (hjN : j < N) :
    (pa + j) % N ≠ pa := by
  rcases side_mod_cases (show pa + j < 2 * N by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

omit C in
theorem side_arc_eq_end (hpb : pb < N) (hjN : j < N)
    (hLN : (pb + N - pa) % N < N) (h : (pa + j) % N = pb) : j = (pb + N - pa) % N := by
  have e := side_arcLen_end hpa hpb
  rcases side_mod_cases (show pb + N - pa < 2 * N by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] at e hLN ⊢ <;>
    rcases side_mod_cases (show pa + j < 2 * N by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    omega

end

omit C in
/-- **Chaining the left sides of a closed walk along an arc.**  Let `A = (pa, ta)` and
`B = (pb, tb)` be positions of a closed walk `W` on distinct edges, let every other position be
clean for an open set `D`, and suppose the left offsets just after `A` lie in the component `K` of
`D`.  Then the small left sector of every position strictly between `A` and `B` lies in `K`. -/
theorem sideArc_chain (W : Polygon)
    (hnd : ∀ p < W.n, W.vtx p ≠ W.vtx ((p + 1) % W.n))
    (hpa : pa < W.n) (hpb : pb < W.n) (hab : pa ≠ pb) (hta : 0 ≤ ta) (hta1 : ta < 1)
    (htb : 0 ≤ tb) (htb1 : tb < 1)
    (hclean : ∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → (p = pa → t ≠ ta) → (p = pb → t ≠ tb) →
      SideClean W D p t)
    (hstart : ∃ s₀ > 0, ∀ s ∈ Ioo 0 s₀,
      SideFaces (connectedComponentIn D c₀) (W.vtx pa) (W.vtx ((pa + 1) % W.n)) (ta + s)) :
    ∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → sideInArc (pa + ta) (pb + tb) (p + t) →
      SideSectorIn W (connectedComponentIn D c₀) p t := by
  have hN0 : 0 < W.n := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = (pb + W.n - pa) % W.n := by grind
  have hLlt := hL ▸ Nat.mod_lt _ hN0
  have hD0 : (pa + 0) % W.n = pa := by exact Nat.mod_eq_of_lt hpa
  have hDlt : ∀ j, (pa + j) % W.n < W.n := fun j => Nat.mod_lt _ hN0
  have hDne : ∀ j, 1 ≤ j → j ≤ L → (pa + j) % W.n ≠ pa := fun j h1 h2 =>
    side_arc_ne_start hpa h1 (by omega)
  have hDpb : ∀ j, j ≤ L → (pa + j) % W.n = pb → j = L := fun j hj h => by
    rw [hL]; exact auto side_arc_eq_end hpa hpb _ (hL ▸ hLlt)
  -- the base edge `pa` after `ta`
  have hbase : ∀ t ∈ Ioo ta 1, SideFaces (connectedComponentIn D c₀) (W.vtx pa)
      (W.vtx ((pa + 1) % W.n)) t := by
    obtain ⟨s₀, hs₀, hstart⟩ := hstart
    obtain ⟨s, hs⟩ : ∃ s, s = min s₀ (1 - ta) / 2 := by grind
    have hs0 : 0 < s := by rw [hs]; positivity
    have hss : s < s₀ := by rw [hs]; have := min_le_left s₀ (1 - ta); linarith
    have hs1 : s < 1 - ta := by rw [hs]; have := min_le_right s₀ (1 - ta); linarith
    intro t ht
    exact auto sideFaces_walk_edge (hnd pa hpa) hta le_rfl _ (t := ta + s)
  -- the induction along the arc
  have hstep : ∀ j, 1 ≤ j → j ≤ L → (j < L ∨ 0 < tb) →
      SideSectorIn W (connectedComponentIn D c₀) ((pa + j) % W.n) 0 ∧
        ∀ t ∈ Ioo 0 (if j < L then (1 : ℝ) else tb),
          SideFaces (connectedComponentIn D c₀) (W.vtx ((pa + j) % W.n))
            (W.vtx (((pa + j) % W.n + 1) % W.n)) t := by
    intro j hj1
    induction j with
    | zero => omega
    | succ i ih =>
      intro hjL hcase
      -- the edge before the vertex
      have hprev : ∀ᶠ s in 𝓝[>] 0,
          SideFaces (connectedComponentIn D c₀) (W.vtx ((pa + i) % W.n))
            (W.vtx (((pa + i) % W.n + 1) % W.n)) (1 - s) := by
        rcases Nat.eq_zero_or_pos i with hi0 | hi0
        · subst hi0
          rw [hD0]
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hta1)] with s hs
          grind
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
          grind
      rw [side_idx_succ hN0] at hprev
      -- the corner
      have hcl0 : SideClean W D ((pa + (i + 1)) % W.n) 0 :=
        auto hclean _ (hDlt _) 0
      obtain ⟨r, hr, hcl0⟩ := hcl0
      obtain ⟨hUK, hnext⟩ := sideFaces_corner (sideSector (show W.vtx ((pa + i) % W.n) ≠ W.vtx ((pa + (i + 1)) % W.n) by
            grind) (hnd _ (hDlt _)).symm hr fun x hx hxS => by
          have := hcl0 x (by grind [Polygon.sidePt]) hxS
          rwa [sideLeft_zero, side_idx_prev hN0] at this) hprev
      refine ⟨⟨r, hr, fun x hx hxl => hUK ⟨by grind [Polygon.sidePt], ?_⟩⟩, ?_⟩
      · grind [sideLeft_zero, side_idx_prev]
      · have hhi1 : (if i + 1 < L then 1 else tb) ≤ 1 := by
          split_ifs
          all_goals grind
        obtain ⟨s, hs1, hs2⟩ := (hnext.and (Ioo_mem_nhdsGT (show 0 < (if i + 1 < L then 1 else tb) by
            split_ifs with h
            all_goals grind))).exists
        intro t ht
        refine sideFaces_walk_edge (hnd _ (hDlt _)) le_rfl hhi1 ?_ hs2 hs1 ht
        intro s' hs'
        refine hclean _ (hDlt _) s' hs'.1.le (lt_of_lt_of_le hs'.2 hhi1)
          (by grind) fun h => ?_
        have := auto hDpb
        rw [ite_eq_right (show ¬ (i + 1 < L) by omega)] at hs'
        exact hs'.2.ne
  -- conclusion
  intro p hp t ht ht1 harc
  obtain ⟨j, hjL, hpj, hj0, hjL'⟩ := sideInArc_cases hpa hpb hp hab hta hta1 htb htb1 ht ht1 harc
  rw [← hL] at hjL hjL'
  subst hpj
  rcases ht.lt_or_eq with htpos | htz
  · -- inside an edge
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      grind [sideSectorIn_of_faces]
    · exact auto sideSectorIn_of_faces _ _ (by
          refine hclean _ (hDlt _) t ht ht1 (fun h => ?_) fun h => ?_
          all_goals grind) ((auto hstep j).2 t ⟨htpos, by
          split_ifs with h
          all_goals grind⟩)
  · -- a vertex
    subst htz
    rcases Nat.eq_zero_or_pos j with h0 | h0
    all_goals grind

omit C in
/-- The circular order depends only on the direction of the middle vector. -/
theorem sideCcw_smul (hε : 0 < ε) :
    sideCcw B (ε • X) A ↔ sideCcw B X A := by
  unfold sideCcw
  rw [show sideCross B (ε • X) = ε * sideCross B X by
      unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, show sideCross (ε • X) A = ε * sideCross X A by
      unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, show sideDot B (ε • X) = ε * sideDot B X by
      unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]
  simp only [show ∀ x : ℝ, 0 < ε * x ↔ 0 < x from fun x => mul_pos_iff_of_pos_left hε, show ∀ x : ℝ, ε * x < 0 ↔ x < 0 from fun x => by
      constructor
      · intro h; by_contra h'; nlinarith
      · intro h; nlinarith, show ∀ x : ℝ, ε * x ≠ 0 ↔ x ≠ 0 by grind]

omit C in
/-- Reparametrising offsets on a final piece of a segment. -/
theorem offset_lerp_left (u v : Point) (t s δ : ℝ) :
    offset (lerp u v t) v s δ = offset u v (t + s * (1 - t)) (δ * (1 - t)) := by
  apply point_ext <;> simp only [offset_fst, offset_snd, lerp_fst, lerp_snd] <;> ring

omit C in
/-- **Cutting the walk at an attachment.**  Let the segment `c = [q, q']` (`q ≠ q'`) attach to
the walk `W` at the position `A = (p, t)` of point `q`, and let `A` be clean for `D₀`.  Then
there is a component `K` of `D₀ \ c` containing the left offsets of the walk just after `A` and
the left offsets of `q' → q` near `q`. -/
theorem sideCut
    (hA : W.SideAttach (Chazelle.segment (W.sidePt p t) q') p t) (hq : W.sidePt p t ≠ q')
    (hne : W.vtx p ≠ W.vtx ((p + 1) % W.n)) (hcl : SideClean W D₀ p t) :
    ∃ c₀,
      (∃ s₀ > 0, ∀ s ∈ Ioo 0 s₀,
        SideFaces (connectedComponentIn (D₀ \ Chazelle.segment (W.sidePt p t) q') c₀)
          (W.vtx p) (W.vtx ((p + 1) % W.n)) (t + s)) ∧
      ∀ᶠ s in 𝓝[>] 0,
        SideFaces (connectedComponentIn (D₀ \ Chazelle.segment (W.sidePt p t) q') c₀)
          q' (W.sidePt p t) (1 - s) := by
  set q := W.sidePt p t with hqdef
  set c := Chazelle.segment q q' with hc
  set D := D₀ \ c with hD
  obtain ⟨hp, ht0, ht1, -, ra, hra, hatt⟩ := hA
  obtain ⟨rc, hrc, hcl⟩ := hcl
  have hnext : W.sideNext p ≠ q := by
    unfold Polygon.sideNext; rw [hqdef]; exact (lerp_ne_right hne ht1).symm
  -- the direction of `c` is in the left sector at `A`
  have hsec : SectorSide Dᶜ (ball q rc ∩ {x | sideLeftOf q' q (W.sideNext p) x}) q' q
      (W.sideNext p) 1 := by
    refine sideSector hq.symm hnext hrc ?_
    intro x hx hxS hxl
    by_cases hx0 : x ∈ D₀
    · obtain ⟨μ, hμ0, hμ1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 (show x ∈ c by
          grind)
      apply sideCcw_not_ray_right (by grind) ?_ ?_ hxl
      · rw [show lerp q q' μ - q = μ • (q' - q) by
            apply point_ext <;> simp [lerp]]; unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      · rw [show lerp q q' μ - q = μ • (q' - q) by
            apply point_ext <;> simp [lerp]]; unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [sq_nonneg (q' - q).1, sq_nonneg (q' - q).2]
    · apply hcl x hx hx0
      exact sideCcw_sub_left (sub_ne_zero_of_ne' hnext) (by
          set ε := min ra 1 / (2 * (‖q' - q‖ + 1)) with hε
          have hε0 : 0 < ε := by
            positivity
          have hεx : q + ε • (q' - q) ∈ c := by
            rw [hc, Geometry.mem_segment_iff_lerp]
            refine ⟨ε, hε0.le, ?_, ?_⟩
            · rw [hε, div_le_one (by positivity)]
              have := min_le_right ra 1
              nlinarith [norm_nonneg (q' - q)]
            · apply point_ext <;> simp [lerp]
          have := hatt _ hεx (by
              intro h
              have : ε • (q' - q) = 0 := by
                grind
              rcases smul_eq_zero.1 this with h1 | h1
              all_goals grind) (by
              rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
              calc ε * ‖q' - q‖ < ε * (2 * (‖q' - q‖ + 1)) := by
                    nlinarith [norm_nonneg (q' - q)]
                _ = min ra 1 := by grind
                _ ≤ ra := min_le_left ra 1)
          unfold sideLeft sideLeftOf at this
          grind [Polygon.sidePrev, Polygon.sidePt, sideCcw_smul]) hxl
  obtain ⟨hUS, hUc, hoff⟩ := hsec
  obtain ⟨s, hs⟩ := hoff.exists
  obtain ⟨δ, hδ⟩ := hs.exists
  set c₀ := offset q' q (1 - s) (1 * δ) with hc₀
  have hUK : ball q rc ∩ {x | sideLeftOf q' q (W.sideNext p) x} ⊆ connectedComponentIn D c₀ :=
    auto hUc.subset_connectedComponentIn hδ.1
  refine ⟨c₀, ?_, ?_⟩
  · -- the walk just after `A`, reparametrised
    obtain ⟨s₁, hs₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hoff
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    refine ⟨s₁ * (1 - t), mul_pos (mem_Ioi.1 hs₁) h1t, fun s' hs' => ?_⟩
    have hs'' : s' / (1 - t) ∈ Ioo 0 s₁ :=
      ⟨div_pos hs'.1 h1t, (div_lt_iff₀ h1t).2 hs'.2⟩
    obtain ⟨δ₁, hδ₁, hsubδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hsub hs'')
    refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨δ₁ * (1 - t), mul_pos (mem_Ioi.1 hδ₁) h1t,
      fun δ' hδ' => ?_⟩
    have hδ'' : δ' / (1 - t) ∈ Ioo 0 δ₁ :=
      ⟨div_pos hδ'.1 h1t, (div_lt_iff₀ h1t).2 hδ'.2⟩
    grind [Polygon.sidePt, offset_lerp_left, Polygon.sideNext]
  · filter_upwards_hoff
    grind

section
variable (hne : W.vtx p ≠ W.vtx ((p + 1) % W.n)) (ht1 : t < 1)
include hne ht1

omit C in
theorem sideNext_ne_pt : W.sideNext p ≠ W.sidePt p t := by
  exact (lerp_ne_right hne ht1).symm

omit C in
/-- The point of a position is not in its own open left sector. -/
theorem sideLeft_not_self : ¬ sideLeft W p t (W.sidePt p t) := by
  unfold sideLeft sideLeftOf
  exact sideCcw_not_ray_left (sub_ne_zero_of_ne' (sideNext_ne_pt hne ht1))
    (by unfold sideCross; simp) (by unfold sideDot; simp)

end

omit C in
/-- The left offsets of a segment whose open part lies in the open set `D₀` all lie in one
component of `D₀ \ segment`. -/
theorem sideFaces_chord (hD₀ : IsOpen D₀) (hab : a ≠ b)
    (hopen : ∀ s ∈ Ioo 0 1, lerp a b s ∈ D₀)
    (ht : t ∈ Ioo 0 1) (ht' : t' ∈ Ioo 0 1)
    (h : SideFaces (connectedComponentIn (D₀ \ Chazelle.segment a b) c₀) a b t) :
    SideFaces (connectedComponentIn (D₀ \ Chazelle.segment a b) c₀) a b t' := by
  set t₁ := min t t' / 2
  set t₂ := (max t t' + 1) / 2
  have h4 : t₁ < t' := by grind
  have h6 : t' < t₂ := by grind
  refine sideFaces_edge hab ?_ ⟨(show t₁ < t by grind), (show t < t₂ by grind)⟩ (by grind) h
  intro s hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD₀ _ (hopen s ⟨by grind, by grind⟩)
  refine_r_3
  grind [segment]

omit C in
/-- **Splitting a closed walk by a chord (generic form of the side-aware Lemma 2.1).**
Let `W` be a closed walk with nondegenerate edges, `D₀` an open set avoiding the walk in which
every position of `W` is clean, and `c = [a, b]` a segment whose open part lies in `D₀`, meeting
the walk only at `a` and `b`, attached to the walk at positions `A` (point `a`) and `B` (point
`b`).  Suppose that the other positions at `a` (resp. `b`) have left sectors disjoint near `a`
(resp. `b`) from that of `A` (resp. `B`), and that the two sides of `c` at its midpoint lie in
different components of `D₀ \ c`.  Then there are two distinct components `K₁ ≠ K₂` of
`D₀ \ c` such that the small left sector of every position strictly between `A` and `B` lies in
`K₁`, and that of every position strictly between `B` and `A` lies in `K₂`; moreover `K₁` is on
the left of `b → a` and `K₂` on the left of `a → b` (at the midpoint of `c`). -/
theorem sideArc_split (W : Polygon) (hD₀ : IsOpen D₀)
    (hab : a ≠ b) (hnd : ∀ p < W.n, W.vtx p ≠ W.vtx ((p + 1) % W.n))
    (htrace : ∀ p < W.n, ∀ t, 0 ≤ t → t ≤ 1 → W.sidePt p t ∉ D₀)
    (hclean0 : ∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → SideClean W D₀ p t)
    (hopen : ∀ s ∈ Ioo 0 1, lerp a b s ∈ D₀)
    (hA : W.SideAttach (Chazelle.segment a b) pa ta) (hAa : W.sidePt pa ta = a)
    (hB : W.SideAttach (Chazelle.segment a b) pb tb) (hBb : W.sidePt pb tb = b)
    (hdisjA : ∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → (p = pa → t ≠ ta) → W.sidePt p t = a →
      ∃ r > 0, ∀ x ∈ ball a r, sideLeft W pa ta x → ¬ sideLeft W p t x)
    (hdisjB : ∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → (p = pb → t ≠ tb) → W.sidePt p t = b →
      ∃ r > 0, ∀ x ∈ ball b r, sideLeft W pb tb x → ¬ sideLeft W p t x)
    (hsep : ∀ᶠ δ in 𝓝[>] 0,
      connectedComponentIn (D₀ \ Chazelle.segment a b) (offset a b (1 / 2) δ) ≠
        connectedComponentIn (D₀ \ Chazelle.segment a b) (offset b a (1 / 2) δ)) :
    ∃ K₁ K₂, K₁ ≠ K₂ ∧
      (∃ c₁, K₁ = connectedComponentIn (D₀ \ Chazelle.segment a b) c₁) ∧
      (∃ c₂, K₂ = connectedComponentIn (D₀ \ Chazelle.segment a b) c₂) ∧
      (∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → sideInArc (pa + ta) (pb + tb) (p + t) →
        SideSectorIn W K₁ p t) ∧
      (∀ p < W.n, ∀ t, 0 ≤ t → t < 1 → sideInArc (pb + tb) (pa + ta) (p + t) →
        SideSectorIn W K₂ p t) ∧
      SideFaces K₁ b a (1 / 2) ∧ SideFaces K₂ a b (1 / 2) := by
  set c := Chazelle.segment a b with hc
  set D := D₀ \ c with hD
  obtain ⟨hpa, hta, hta1, haA, ra, hra, hattA⟩ := hA
  obtain ⟨hpb, htb, htb1, hbB, rb, hrb, hattB⟩ := hB
  -- `A` and `B` are on distinct edges
  have hpab : pa ≠ pb := by
    intro h
    have hmid := hopen (1 / 2) ⟨by norm_num, by norm_num⟩
    apply htrace pa hpa ((ta + tb) / 2) (by linarith) (by linarith)
    grind [Polygon.sidePt]
  -- cleanness for `D`
  have hclean : ∀ p < W.n, ∀ t : ℝ, 0 ≤ t → t < 1 → (p = pa → t ≠ ta) → (p = pb → t ≠ tb) →
      SideClean W D p t := by
    intro p hp t ht ht1 hnA hnB
    obtain ⟨r0, hr0, hcl0⟩ := hclean0 p hp t ht ht1
    by_cases hpc : W.sidePt p t ∈ c
    · -- the point is an endpoint of `c`
      have hcpt : W.sidePt p t = a ∨ W.sidePt p t = b := by
        obtain ⟨μ, hμ0, hμ1⟩ := Geometry.mem_segment_iff_lerp.1 hpc
        rcases hμ0.lt_or_eq with hμ0 | hμ0
        all_goals grind [Polygon.sidePt]
      rcases hcpt with hq | hq
      · obtain ⟨r1, hr1, hdis⟩ := auto hdisjA p hp t
        refine ⟨min r0 (min r1 ra), lt_min hr0 (lt_min hr1 hra), fun x hx hxD hxl => ?_⟩
        have hx0 := ball_subset_ball (min_le_left _ _) hx
        rw [hq] at hx
        by_cases hxD0 : x ∈ D₀
        · by_cases hxa : x = a
          · -- the point itself is not in any open sector
            grind
          · refine hdis x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) ?_ hxl
            refine hattA x (by grind) (by grind) ?_
            rw [hAa]
            exact lt_of_lt_of_le (mem_ball.1 hx) ((min_le_right _ _).trans (min_le_right _ _))
        grind
      · obtain ⟨r1, hr1, hdis⟩ := auto hdisjB p hp t
        refine ⟨min r0 (min r1 rb), lt_min hr0 (lt_min hr1 hrb), fun x hx hxD hxl => ?_⟩
        have hx0 := ball_subset_ball (min_le_left _ _) hx
        rw [hq] at hx
        by_cases hxD0 : x ∈ D₀
        · by_cases hxb : x = b
          · grind
          · refine hdis x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) ?_ hxl
            refine hattB x (by grind) (by grind) ?_
            rw [hBb]
            exact lt_of_lt_of_le (mem_ball.1 hx) ((min_le_right _ _).trans (min_le_right _ _))
        grind
    · -- away from `c`
      obtain ⟨r1, hr1, hball⟩ := Metric.isOpen_iff.1
        (Geometry.isClosed_segment a b).isOpen_compl _ hpc
      refine ⟨min r0 r1, lt_min hr0 hr1, fun x hx hxD hxl => ?_⟩
      have hx0 := ball_subset_ball (min_le_left _ _) hx
      have hx1 : x ∉ c := hball (ball_subset_ball (min_le_right _ _) hx)
      grind
  -- cutting at `A` and at `B`
  have hsegA : Chazelle.segment (W.sidePt pa ta) b = c := by grind
  have hsegB : Chazelle.segment (W.sidePt pb tb) a = c := by rw [hBb, hc, segment_comm]
  have hA' : W.SideAttach (Chazelle.segment (W.sidePt pa ta) b) pa ta :=
    ⟨hpa, hta, hta1, by grind, ra, hra, by grind⟩
  have hB' : W.SideAttach (Chazelle.segment (W.sidePt pb tb) a) pb tb :=
    ⟨hpb, htb, htb1, by grind, rb, hrb, by grind⟩
  obtain ⟨c₁, hstart₁, hleft₁⟩ := auto sideCut hA' _ (hnd pa hpa)
    (hclean0 pa hpa ta hta hta1)
  obtain ⟨c₂, hstart₂, hleft₂⟩ := auto sideCut hB' _ (hnd pb hpb)
    (hclean0 pb hpb tb htb htb1)
  rw [hsegA] at hstart₁
  rw [hsegA, hAa] at hleft₁
  rw [hsegB] at hstart₂
  rw [hsegB, hBb] at hleft₂
  -- the two sides of the chord
  have hDba : D₀ \ Chazelle.segment b a = D := by grind
  obtain ⟨s₁, hs₁⟩ := (hleft₁.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨s₂, hs₂, hs₂'⟩ := (hleft₂.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have h1 : SideFaces (connectedComponentIn D c₁) b a (1 / 2) := by
    have := auto sideFaces_chord (c₀ := c₁) hD₀ hab.symm (by
        intro s hs
        have : lerp b a s = lerp a b (1 - s) := by
          grind
        grind)
      (t := 1 - s₁) (t' := 1 / 2) _
      ⟨by norm_num, by norm_num⟩
    grind
  have h2 : SideFaces (connectedComponentIn D c₂) a b (1 / 2) :=
    auto sideFaces_chord hD₀ hab hopen _
      ⟨by norm_num, by norm_num⟩ hs₂
  refine ⟨connectedComponentIn D c₁, connectedComponentIn D c₂, ?_, by grind, by grind, ?_, ?_,
    h1, h2⟩
  · -- the two sides of the chord are in different components
    obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ3⟩ := ((h1.and h2).and hsep).exists
    intro heq
    apply hδ3
    rw [← connectedComponentIn_eq hδ1, ← connectedComponentIn_eq hδ2, heq]
  · exact sideArc_chain W hnd hpa hpb hpab hta hta1 htb htb1 hclean hstart₁
  · exact sideArc_chain W hnd hpb hpa hpab.symm htb htb1 hta hta1
      (by grind) hstart₂

/-! ### The corrected boundary walk -/

omit C in
/-- The Euler tour of the path `0, 1, …, m` rooted at `0`: tour position `j ≤ 2m` visits vertex
`j` for `j ≤ m` and `2m - j` for `j ≥ m`. -/
def sideE (m j : ℕ) : ℕ := if j ≤ m then j else 2 * m - j

attribute [grind =] sideE

/-- The tour position at which the box block is inserted (the top vertex `T` is visited at the
tour positions `T` and `2m - T`): `T` if `β`, else `2m - T`. -/
noncomputable def sideS (β : Bool) : ℕ := if β then C.topIdx else 2 * C.m - C.topIdx

/-- The chain vertex index at position `i ≤ 2m` of the tour of the double boundary starting (and
ending) at the top vertex. -/
noncomputable def sideIdx (β : Bool) (i : ℕ) : ℕ := sideE C.m ((C.sideS β + i) % (2 * C.m))

/-- The tour of the double boundary from the top vertex. -/
noncomputable def sideTour (β : Bool) (i : ℕ) : Point := C.vertex (C.sideIdx β i)

/-- **The corrected boundary walk of `dom C`**: the box block (as in `boundaryWalk`: top of the
slit, the four corners counterclockwise, top of the slit, down the slit) followed by the tour of
the double boundary of the chain from the top vertex, in which the top vertex is left towards
`v_{T+1}` (`β = true`, as in `boundaryWalk`) or towards `v_{T-1}` (`β = false`); the closing edge
goes up the slit.  With `β = C.sideBeta` the walk keeps `dom C` on its left at every corner. -/
noncomputable def sideWalk (β : Bool) : Polygon :=
  ⟨C.boxList ++ C.slitTop :: (List.range (2 * C.m + 1)).map (C.sideTour β)⟩

theorem sideWalk_n (β : Bool) : (C.sideWalk β).n = 2 * C.m + 7 := by
  simp [Polygon.n, sideWalk, boxList]

theorem sideWalk_vtx_zero (β : Bool) : (C.sideWalk β).vtx 0 = C.slitTop := rfl
theorem sideWalk_vtx_one (β : Bool) : (C.sideWalk β).vtx 1 = (-C.radius, C.radius) := rfl
theorem sideWalk_vtx_two (β : Bool) : (C.sideWalk β).vtx 2 = (-C.radius, -C.radius) := rfl
theorem sideWalk_vtx_three (β : Bool) : (C.sideWalk β).vtx 3 = (C.radius, -C.radius) := rfl
theorem sideWalk_vtx_four (β : Bool) : (C.sideWalk β).vtx 4 = (C.radius, C.radius) := rfl
theorem sideWalk_vtx_five (β : Bool) : (C.sideWalk β).vtx 5 = C.slitTop := rfl

theorem sideWalk_vtx_tour (β : Bool) (hi : i ≤ 2 * C.m) :
    (C.sideWalk β).vtx (i + 6) = C.sideTour β i := by
  unfold Polygon.vtx sideWalk boxList
  rw [List.getD_eq_getElem?_getD]
  simp only [List.cons_append, List.nil_append]
  simp only [List.getElem?_cons_succ]
  grind

theorem sideWalk_vtx_wrap (β : Bool) :
    (C.sideWalk β).vtx ((2 * C.m + 6 + 1) % (C.sideWalk β).n) = C.slitTop := by
  rw [sideWalk_n, show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self]; rfl

theorem two_m_pos : 0 < 2 * C.m := by have := C.one_le; omega

omit C in
theorem sideE_le (hj : j ≤ 2 * m) : sideE m j ≤ m := by
  grind

omit C in
theorem sideE_zero (m : ℕ) : sideE m 0 = 0 := by grind

omit C in
theorem sideE_two_m (m : ℕ) : sideE m (2 * m) = 0 := by
  grind

theorem sideS_lt (β : Bool) : C.sideS β ≤ 2 * C.m := by
  grind [topIdx, sideS]

theorem sideE_sideS (β : Bool) : sideE C.m (C.sideS β % (2 * C.m)) = C.topIdx := by
  have hT := C.topIdx_le
  have hm := C.two_m_pos
  unfold sideS
  cases β
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases Nat.eq_zero_or_pos C.topIdx with h0 | h0
    · rw [h0, Nat.sub_zero, Nat.mod_self, sideE_zero]
    · rwd [Nat.mod_eq_of_lt]; grind
  · simp only [↓reduceIte]
    rwd [Nat.mod_eq_of_lt]; grind

theorem sideIdx_zero (β : Bool) : C.sideIdx β 0 = C.topIdx := by
  grind [sideIdx, sideE_sideS]

theorem sideIdx_two_m (β : Bool) : C.sideIdx β (2 * C.m) = C.topIdx := by
  unfold sideIdx; rw [Nat.add_mod_right, sideE_sideS]

theorem sideIdx_le (β : Bool) (i : ℕ) : C.sideIdx β i ≤ C.m :=
  sideE_le (Nat.mod_lt _ C.two_m_pos).le

theorem sideTour_zero (β : Bool) : C.sideTour β 0 = C.top := by
  unfold sideTour top; rw [sideIdx_zero]

theorem sideTour_two_m (β : Bool) : C.sideTour β (2 * C.m) = C.top := by
  unfold sideTour top; rw [sideIdx_two_m]

/-- The tour index one step later, in terms of the tour position `j = (s + i) mod 2m`. -/
theorem sideIdx_succ (β : Bool) (i : ℕ) :
    C.sideIdx β (i + 1) = sideE C.m ((C.sideS β + i) % (2 * C.m) + 1) := by
  unfold sideIdx
  have hlt := Nat.mod_lt (C.sideS β + i) C.two_m_pos
  rw [show (C.sideS β + (i + 1)) % (2 * C.m) = ((C.sideS β + i) % (2 * C.m) + 1) % (2 * C.m) by grind]
  rcases lt_or_eq_of_le (show (C.sideS β + i) % (2 * C.m) + 1 ≤ 2 * C.m by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · rw [h, Nat.mod_self, sideE_zero, sideE_two_m]

/-! ### Local structure of the chain -/

theorem sideEdgeIdx_inj (hj : j ≤ C.m) (hk : k ≤ C.m) (h : C.edgeIdx j = C.edgeIdx k) :
    j = k := by
  have hmn := C.m_lt
  exact auto Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' C.s h)

section
variable (hP : C.P.Simple)
include hP

/-- Distinct chain vertex indices give distinct vertices. -/
theorem sideVertex_inj (hj : j ≤ C.m) (hk : k ≤ C.m)
    (h : C.vertex j = C.vertex k) : j = k :=
  C.sideEdgeIdx_inj hj hk (simple_vtx_inj hP (C.edgeIdx_lt j) (C.edgeIdx_lt k) h)

/-- Consecutive chain vertices are distinct. -/
theorem sideVertex_succ_ne (k : ℕ) : C.vertex k ≠ C.vertex (k + 1) := by
  have := simple_vtx_succ_ne hP (C.edgeIdx_lt k)
  rw [C.edgeIdx_succ] at this
  exact this

/-- A chain vertex lies exactly on its incident chain edges. -/
theorem sideVertex_mem_chainEdge_iff (hj : j ≤ C.m) (hk : k < C.m) :
    C.vertex j ∈ C.chainEdge k ↔ j = k ∨ j = k + 1 := by
  constructor
  · intro h
    rcases (simple_vtx_mem_edge_iff hP (C.edgeIdx_lt j) (C.edgeIdx_lt k)).1 h with h1 | h1
    · exact Or.inl (C.sideEdgeIdx_inj hj hk.le h1.symm)
    · right
      have h2 : (C.edgeIdx k + 1) % C.P.n = C.edgeIdx j := by
        rw [h1]; exact prevIdx_succ C.P (C.edgeIdx_lt j)
      rw [C.edgeIdx_succ] at h2
      grind [sideEdgeIdx_inj]
  · rintro (rfl | rfl)
    · exact C.vertex_mem_chainEdge j
    · exact C.vertex_succ_mem_chainEdge k

/-- A point of an open chain edge lies on no other chain edge. -/
theorem sideOpen_not_mem_chainEdge (hk : k < C.m) (hj : j < C.m)
    (hjk : j ≠ k) (ht : t ∈ Ioo 0 1) :
    lerp (C.vertex k) (C.vertex (k + 1)) t ∉ C.chainEdge j := by
  have := simple_openEdge_not_mem_other hP (C.edgeIdx_lt k) ht (C.edgeIdx_lt j)
    fun h => hjk (C.sideEdgeIdx_inj hj.le hk.le h)
  rw [C.edgeIdx_succ] at this
  exact this

/-- A point of an open chain edge is not a chain vertex. -/
theorem sideOpen_ne_vertex (ht : t ∈ Ioo 0 1) :
    lerp (C.vertex k) (C.vertex (k + 1)) t ≠ C.vertex j := by
  have := simple_openEdge_ne_vtx hP (C.edgeIdx_lt k) ht (C.edgeIdx_lt j)
  rw [C.edgeIdx_succ] at this
  exact this

end

/-- The chain meets the slit only at the top vertex. -/
theorem sideSet_inter_slit (hx : x ∈ C.set) (hs : x ∈ C.slit) : x = C.top := by
  have h1 := C.snd_le_top_of_mem_set hx
  obtain ⟨h2, h3, -⟩ := C.mem_slit_iff.1 hs
  grind

/-- **Local obstacles near a point of the box**: near `q`, the points outside the domain lie on
the chain edges through `q`, or on the slit if `q` is on it. -/
theorem sideLocal (q : Point) (hq : q ∈ box C.radius) :
    ∃ r > 0, ∀ x ∈ ball q r, x ∉ C.dom →
      (∃ k < C.m, q ∈ C.chainEdge k ∧ x ∈ C.chainEdge k) ∨ (q ∈ C.slit ∧ x ∈ C.slit) := by
  classical
  obtain ⟨r₁, hr₁⟩ := Metric.isOpen_iff.1 (isOpen_box C.radius) q hq
  set F := ⋃ k ∈ (Finset.range C.m).filter fun k => q ∉ C.chainEdge k, C.chainEdge k
    with hF
  have hFc : IsClosed F := isClosed_biUnion_finset fun k _ => isClosed_edge C.P _
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 hFc.isOpen_compl q (show q ∉ F by
      simp only [hF, mem_iUnion, Finset.mem_filter, not_exists]
      grind)
  obtain ⟨r₃, hr₃⟩ : ∃ r₃ > 0, q ∉ C.slit → ∀ x ∈ ball q r₃, x ∉ C.slit := by
    by_cases hqs : q ∈ C.slit
    · grind
    · obtain ⟨r⟩ := Metric.isOpen_iff.1 (Geometry.isClosed_segment _ _).isOpen_compl q hqs
      grind [slit]
  refine ⟨min r₁ (min r₂ r₃), by grind, fun x hx hxd => ?_⟩
  have hx1 := ball_subset_ball (min_le_left _ _) hx
  have hx2 : x ∈ ball q r₂ := auto ball_subset_ball _ hx
  have hx3 : x ∈ ball q r₃ := auto ball_subset_ball _ hx
  rw [C.mem_dom_iff] at hxd
  by_cases hxs : x ∈ C.set
  · left
    obtain ⟨k, hk, hxk⟩ := hxs
    refine ⟨k, hk, ?_, hxk⟩
    by_contra hqk
    apply hb₂ hx2
    simp only [hF, mem_iUnion, Finset.mem_filter, Finset.mem_range]
    grind
  grind

/-- Near a chain vertex, the points outside the domain lie on its (at most two) chain edges, or on
the slit if it is the top vertex. -/
theorem sideLocal_vertex (hP : C.P.Simple) (hk : k ≤ C.m) :
    ∃ r > 0, ∀ x ∈ ball (C.vertex k) r, x ∉ C.dom →
      (1 ≤ k ∧ x ∈ Chazelle.segment (C.vertex (k - 1)) (C.vertex k)) ∨
      (k < C.m ∧ x ∈ Chazelle.segment (C.vertex k) (C.vertex (k + 1))) ∨
      (k = C.topIdx ∧ x ∈ C.slit) := by
  obtain ⟨r, hr, h⟩ := C.sideLocal (C.vertex k) (C.set_subset_box (C.vertex_mem_set hk))
  refine_r_5
  · rw [C.chainEdge_eq] at hxj
    grind [topIdx, sideVertex_mem_chainEdge_iff]
  · right; right
    refine ⟨?_, hxs⟩
    exact C.sideVertex_inj hP hk C.topIdx_le (C.sideSet_inter_slit (C.vertex_mem_set hk) hks)

/-- Near a point of an open chain edge, the points outside the domain lie on that edge. -/
theorem sideLocal_open (hP : C.P.Simple) (hk : k < C.m) (ht : t ∈ Ioo 0 1) :
    ∃ r > 0, ∀ x ∈ ball (lerp (C.vertex k) (C.vertex (k + 1)) t) r, x ∉ C.dom →
      x ∈ Chazelle.segment (C.vertex k) (C.vertex (k + 1)) := by
  have hq : lerp (C.vertex k) (C.vertex (k + 1)) t ∈ C.set := by
    refine_k_2
    rw [C.chainEdge_eq]; exact lerp_mem_segment _ _ ht.1.le ht.2.le
  obtain ⟨r, hr, h⟩ := C.sideLocal _ (C.set_subset_box hq)
  refine_r_5
  · by_cases hjk : j = k
    · subst hjk; rwa [C.chainEdge_eq] at hxj
    grind [sideOpen_not_mem_chainEdge]
  · exfalso
    exact C.sideOpen_ne_vertex hP ht (C.sideSet_inter_slit hq hks)

/-! ### Left sectors and segments -/

omit C in
theorem sideCcw_zero (B A : Point) : ¬ sideCcw B 0 A := by
  unfold sideCcw sideCross sideDot
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, sub_self]
  grind

omit C in
/-- The segments of a corner are not in its open left sector. -/
theorem sideLeftOf_not_seg_prev (hav : a ≠ v)
    (hx : x ∈ Chazelle.segment a v) : ¬ sideLeftOf a v b x := by
  obtain ⟨μ, hμ0, hμ1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
  apply sideCcw_not_ray_right (sub_ne_zero_of_ne' hav)
  · unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd]; ring
  · unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd]
    nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (add_nonneg (sq_nonneg (a.1 - v.1))
      (sq_nonneg (a.2 - v.2)))]

omit C in
theorem sideLeftOf_not_seg_next (hbv : b ≠ v)
    (hx : x ∈ Chazelle.segment v b) : ¬ sideLeftOf a v b x := by
  obtain ⟨μ, hμ0, hμ1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
  apply sideCcw_not_ray_left (sub_ne_zero_of_ne' hbv)
  · unfold sideCross; simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd]; ring
  · unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd]
    nlinarith [mul_nonneg hμ0 (add_nonneg (sq_nonneg (b.1 - v.1)) (sq_nonneg (b.2 - v.2)))]

omit C in
/-- If a point `w` is not in the open left sector, neither is any point of `[v, w]`. -/
theorem sideLeftOf_not_seg (hw : ¬ sideLeftOf a v b w)
    (hx : x ∈ Chazelle.segment v w) : ¬ sideLeftOf a v b x := by
  obtain ⟨μ, hμ0, hμ1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
  unfold sideLeftOf at *
  have e : lerp v w μ - v = μ • (w - v) := by
    apply point_ext <;> simp [lerp]
  grind [sideCcw_zero, sideCcw, sideCcw_smul]

/-! ### The corners of the tour -/

theorem sideIdx_eq (β : Bool) (i : ℕ) : C.sideIdx β i = sideE C.m ((C.sideS β + i) % (2 * C.m)) :=
  rfl

theorem sideS_mod (β : Bool) :
    (C.sideS β % (2 * C.m) = C.topIdx ∧ (β = true ∨ C.topIdx = 0 ∨ C.topIdx = C.m)) ∨
      (C.sideS β % (2 * C.m) = 2 * C.m - C.topIdx ∧ 0 < C.topIdx ∧ β = false) := by
  have hT := C.topIdx_le
  have hm := C.one_le
  unfold sideS
  cases β
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases Nat.eq_zero_or_pos C.topIdx with h0 | h0
    · left; rw [h0, Nat.sub_zero, Nat.mod_self]; omega
    · right; rwd [Nat.mod_eq_of_lt]; grind
  · simp only [↓reduceIte]
    left; rwd [Nat.mod_eq_of_lt]; grind

/-- **Classification of the corners of the tour**: at an inner position of the tour the walk
passes a chain vertex `k` forwards (`k-1, k, k+1`) or backwards (`k+1, k, k-1`), or turns around
a chain endpoint. -/
theorem sideTour_corner (β : Bool) (hi0 : 0 < i) (_hi : i < 2 * C.m) :
    (0 < C.sideIdx β i ∧ C.sideIdx β i < C.m ∧ C.sideIdx β (i - 1) + 1 = C.sideIdx β i ∧
        C.sideIdx β (i + 1) = C.sideIdx β i + 1) ∨
      (0 < C.sideIdx β i ∧ C.sideIdx β i < C.m ∧ C.sideIdx β (i - 1) = C.sideIdx β i + 1 ∧
        C.sideIdx β (i + 1) + 1 = C.sideIdx β i) ∨
      (C.sideIdx β i = 0 ∧ C.sideIdx β (i - 1) = 1 ∧ C.sideIdx β (i + 1) = 1) ∨
      (C.sideIdx β i = C.m ∧ C.sideIdx β (i - 1) + 1 = C.m ∧ C.sideIdx β (i + 1) + 1 = C.m) := by
  have hj' := Nat.mod_lt (C.sideS β + (i - 1)) C.two_m_pos
  rw [show C.sideIdx β i = sideE C.m ((C.sideS β + (i - 1)) % (2 * C.m) + 1) by
      have := C.sideIdx_succ β (i - 1); grind, C.sideIdx_succ β i, C.sideIdx_eq β (i - 1), show (C.sideS β + i) % (2 * C.m) = ((C.sideS β + (i - 1)) % (2 * C.m) + 1) % (2 * C.m) by
      grind]
  generalize (C.sideS β + (i - 1)) % (2 * C.m) = j at hj' ⊢
  rcases lt_or_eq_of_le (show j + 1 ≤ 2 * C.m by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
    unfold sideE
    split_ifs <;> omega
  · rw [h, Nat.mod_self]
    grind

/-- The tour positions other than the ends that visit the top vertex: the middle passage, with
the same neighbours as the ends but traversed from the first neighbour to the last. -/
theorem sideTour_top_mid (β : Bool) (hi0 : 0 < i) (hi : i < 2 * C.m)
    (hT0 : 0 < C.topIdx) (hTm : C.topIdx < C.m) (hiT : C.sideIdx β i = C.topIdx) :
    C.sideIdx β (i - 1) = C.sideIdx β 1 ∧ C.sideIdx β (i + 1) = C.sideIdx β (2 * C.m - 1) := by
  have hm2 := C.two_m_pos
  obtain ⟨S, hSdef⟩ : ∃ S, S = C.sideS β % (2 * C.m) := by grind
  have hS : S = C.topIdx ∨ S = 2 * C.m - C.topIdx := by
    grind [sideS_mod]
  obtain ⟨j, hjdef⟩ : ∃ j, j = (C.sideS β + (i - 1)) % (2 * C.m) := by grind
  have hj2 := hjdef ▸ Nat.mod_lt _ hm2
  have e0 : C.sideIdx β (i - 1) = sideE C.m j := by grind [sideIdx]
  have hji : (C.sideS β + i) % (2 * C.m) = (j + 1) % (2 * C.m) := by
    grind [side_idx_succ]
  have e2 : C.sideIdx β (i + 1) = sideE C.m ((j + 1) % (2 * C.m) + 1) := by
    grind [sideIdx_succ]
  have hne : (j + 1) % (2 * C.m) ≠ S := by
    rw [← hji, hSdef]; intro h
    exact_auto
  rw [show C.sideIdx β i = sideE C.m (j + 1) by
      rw [hjdef]; have := C.sideIdx_succ β (i - 1); grind] at hiT
  rw [e0, e2, show C.sideIdx β 1 = sideE C.m (S + 1) by
      grind [sideIdx_succ], show C.sideIdx β (2 * C.m - 1) = sideE C.m (S - 1) by
      rw [sideIdx_eq]; congr 1
      rw [Nat.add_mod, ← hSdef, Nat.mod_eq_of_lt (show 2 * C.m - 1 < 2 * C.m by omega)]
      rcases side_mod_cases (show S + (2 * C.m - 1) < 2 * (2 * C.m) by omega) with ⟨h1⟩ | ⟨h1⟩
      · omega
      · omega]
  have hT := C.topIdx_le
  have key : j + 1 < 2 * C.m ∧ j + 1 = 2 * C.m - S := by
    rcases lt_or_eq_of_le (show j + 1 ≤ 2 * C.m by omega) with h | h
    · rw [Nat.mod_eq_of_lt h] at hne
      grind
    grind
  rw [Nat.mod_eq_of_lt key.1]
  constructor <;> grind <;> split_ifs <;> omega

theorem sideIdx_one (β : Bool) : C.sideIdx β 1 = sideE C.m (C.sideS β % (2 * C.m) + 1) := by
  grind [sideIdx_succ]

theorem sideIdx_last (β : Bool) :
    C.sideIdx β (2 * C.m - 1) = sideE C.m ((C.sideS β % (2 * C.m) + (2 * C.m - 1)) % (2 * C.m)) := by
  grind [sideIdx_eq]

/-- The neighbours of the top vertex along the walk: the first and the last chain vertex of the
tour are the chain neighbours of the top vertex (the same one if the top vertex is an endpoint of
the chain, different ones otherwise). -/
theorem sideTour_nbrs (β : Bool) :
    (1 ≤ C.topIdx → C.topIdx - 1 = C.sideIdx β 1 ∨ C.topIdx - 1 = C.sideIdx β (2 * C.m - 1)) ∧
    (C.topIdx < C.m → C.topIdx + 1 = C.sideIdx β 1 ∨ C.topIdx + 1 = C.sideIdx β (2 * C.m - 1)) ∧
    (C.sideIdx β 1 + 1 = C.topIdx ∨ C.sideIdx β 1 = C.topIdx + 1) ∧
    (C.sideIdx β (2 * C.m - 1) + 1 = C.topIdx ∨ C.sideIdx β (2 * C.m - 1) = C.topIdx + 1) ∧
    (0 < C.topIdx → C.topIdx < C.m → C.sideIdx β 1 ≠ C.sideIdx β (2 * C.m - 1)) := by
  have hm := C.one_le
  have hT := C.topIdx_le
  rw [C.sideIdx_one, C.sideIdx_last]
  rcases C.sideS_mod β with ⟨hs, -⟩ | ⟨hs, h0, -⟩ <;> rw [hs]
  · rcases_side_mod_cases_2
  · rcases_side_mod_cases

/-- An inner tour position visits the top vertex only if it is not an endpoint of the chain. -/
theorem sideTour_top_inner (β : Bool) (hi0 : 0 < i) (hi : i < 2 * C.m)
    (hiT : C.sideIdx β i = C.topIdx) : 0 < C.topIdx ∧ C.topIdx < C.m := by
  have hm2 := C.two_m_pos
  have hT := C.topIdx_le
  have hne : (C.sideS β + i) % (2 * C.m) ≠ C.sideS β % (2 * C.m) := by
    intro h
    exact_auto
  rw [sideIdx_eq] at hiT
  have hj := Nat.mod_lt (C.sideS β + i) hm2
  grind [sideS_mod]

/-- One step of the tour moves to an adjacent chain vertex. -/
theorem sideTour_step (β : Bool) (i : ℕ) :
    C.sideIdx β (i + 1) = C.sideIdx β i + 1 ∨ C.sideIdx β (i + 1) + 1 = C.sideIdx β i := by
  rw [C.sideIdx_succ, sideIdx_eq]
  have hj := Nat.mod_lt (C.sideS β + i) C.two_m_pos
  grind

/-! ### The order at the top vertex -/

section
variable (hP : C.P.Simple) (hk0 : 0 < k) (hkm : k < C.m)
include hP hk0 hkm

/-- The two chain edges at an inner chain vertex meet only at it. -/
theorem sideChain_meet :
    Chazelle.segment (C.vertex (k - 1)) (C.vertex k) ∩
      Chazelle.segment (C.vertex k) (C.vertex (k + 1)) ⊆ {C.vertex k} := by
  rintro x ⟨hx1⟩
  have e1 : C.chainEdge (k - 1) = Chazelle.segment (C.vertex (k - 1)) (C.vertex k) := by
    rw [C.chainEdge_eq, Nat.sub_add_cancel hk0]
  have hx2' : x ∈ C.P.edge (C.edgeIdx k) := by
    show x ∈ C.chainEdge k; rw [C.chainEdge_eq]; omega
  have hmem : x ∈ C.P.edge (C.edgeIdx (k - 1)) ∩ C.P.edge (C.edgeIdx k) := by grind [chainEdge]
  rw [simple_edge_inter hP (C.edgeIdx_lt _) (C.edgeIdx_lt _) fun h =>
      absurd (C.sideEdgeIdx_inj (by omega) (by omega) h) (by omega)] at hmem
  obtain ⟨h1, h2⟩ := hmem
  rw [C.edgeIdx_succ, Nat.sub_add_cancel hk0] at h1
  rw [C.edgeIdx_succ] at h2
  rcases h1 with h1 | h1
  · exfalso
    rcases h2 with h2 | h2
    · have := auto C.sideVertex_inj hP _ _ (h1.symm.trans h2)
      omega
    · have := auto C.sideVertex_inj hP _ _ (h1.symm.trans h2)
      omega
  · exact h1

/-- The two chain edges at an inner chain vertex do not leave it in the same direction. -/
theorem sideChain_nonSpike :
    sideNonSpike (C.vertex (k + 1) - C.vertex k) (C.vertex (k - 1) - C.vertex k) ∧
      sideNonSpike (C.vertex (k - 1) - C.vertex k) (C.vertex (k + 1) - C.vertex k) := by
  have key : sideCross (C.vertex (k + 1) - C.vertex k) (C.vertex (k - 1) - C.vertex k) = 0 →
      sideDot (C.vertex (k + 1) - C.vertex k) (C.vertex (k - 1) - C.vertex k) < 0 := by
    intro hc
    rw [sideCross_corner] at hc
    have := dir_pos_of_collinear (by grind [sideVertex_succ_ne]) (C.sideVertex_succ_ne hP k) (auto C.sideChain_meet) hc
    unfold sideDot; simp only [Prod.fst_sub, Prod.snd_sub]; linarith
  grind [sideNonSpike, sideCross, sideDot]

end

/-- **The walk turns correctly at the top vertex**: the top vertex is an endpoint of the chain,
or, going down the slit, the direction of the slit lies strictly inside the counterclockwise arc
from the first chain neighbour of the walk to the last one. -/
def SideGood (β : Bool) : Prop :=
  C.topIdx = 0 ∨ C.topIdx = C.m ∨
    sideCcw (C.sideTour β 1 - C.top) (C.slitTop - C.top) (C.sideTour β (2 * C.m - 1) - C.top)

theorem sideSlitTop_ne_top : C.slitTop ≠ C.top := by
  intro h
  have := congrArg Prod.snd h
  simp only [slitTop] at this
  linarith [C.top_snd_lt_radius]

section
variable (hP : C.P.Simple)
include hP

theorem sideTour_one_ne_top (β : Bool) : C.sideTour β 1 ≠ C.top := by
  grind [sideVertex_inj, top, sideIdx_le, sideTour_nbrs, topIdx, sideTour]

theorem sideTour_last_ne_top (β : Bool) :
    C.sideTour β (2 * C.m - 1) ≠ C.top := by
  intro h
  have := C.sideVertex_inj hP (C.sideIdx_le β _) C.topIdx_le h
  rcases (C.sideTour_nbrs β).2.2.2.1 with h' | h' <;> omega

theorem sideTop_nonSpike (β : Bool) (hT0 : 0 < C.topIdx)
    (hTm : C.topIdx < C.m) :
    sideNonSpike (C.sideTour β 1 - C.top) (C.sideTour β (2 * C.m - 1) - C.top) := by
  obtain ⟨-, -, h1⟩ := C.sideTour_nbrs β
  have hns := auto C.sideChain_nonSpike
  grind [top, sideTour]

/-- At the middle passage through the top vertex, the slit is not in the left sector. -/
theorem sideTop_mid_slit (hβ : C.SideGood β) (hT0 : 0 < C.topIdx)
    (hTm : C.topIdx < C.m) :
    ¬ sideLeftOf (C.sideTour β 1) C.top (C.sideTour β (2 * C.m - 1)) C.slitTop := by
  grind [sideLeftOf, SideGood, sideTop_nonSpike, sideTour_one_ne_top, sideCcw_asymm]

/-- At the first corner of the top vertex (down the slit, then to the first neighbour), the
last neighbour is not in the left sector. -/
theorem sideTop_first_other (hβ : C.SideGood β)
    (hT0 : 0 < C.topIdx) (hTm : C.topIdx < C.m) :
    ¬ sideLeftOf C.slitTop C.top (C.sideTour β 1) (C.sideTour β (2 * C.m - 1)) := by
  unfold sideLeftOf
  grind [sideCross_self, sideTour_one_ne_top, sideCcw, sideCcw_sub_left, SideGood]

/-- At the last corner of the top vertex (from the last neighbour, then up the slit), the first
neighbour is not in the left sector. -/
theorem sideTop_last_other (hβ : C.SideGood β)
    (hT0 : 0 < C.topIdx) (hTm : C.topIdx < C.m) :
    ¬ sideLeftOf (C.sideTour β (2 * C.m - 1)) C.top C.slitTop (C.sideTour β 1) := by
  unfold sideLeftOf
  grind [sideDot_self_pos, sideCcw_sub_right, sideCross_self, sideSlitTop_ne_top, sub_ne_zero_of_ne', sideTour_one_ne_top, sideCcw_not_ray_left, sideTour_last_ne_top, SideGood]

end

/-! ### Cleanness of the tour positions of the corrected walk -/

theorem sideWalk_prev_tour (β : Bool) (hi : 1 ≤ i) (hi2 : i ≤ 2 * C.m) :
    (i + 6 + (C.sideWalk β).n - 1) % (C.sideWalk β).n = (i - 1) + 6 := by
  rwd [sideWalk_n, show i + 6 + (2 * C.m + 7) - 1 = (i - 1 + 6) + (2 * C.m + 7) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt]

theorem sideWalk_next_tour (β : Bool) (hi : i < 2 * C.m) :
    (i + 6 + 1) % (C.sideWalk β).n = (i + 1) + 6 := by
  rwd [sideWalk_n, Nat.mod_eq_of_lt]

theorem sideWalk_prev_six (β : Bool) : (0 + 6 + (C.sideWalk β).n - 1) % (C.sideWalk β).n = 5 := by
  rwd [sideWalk_n, show 0 + 6 + (2 * C.m + 7) - 1 = 5 + (2 * C.m + 7) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt]

theorem sideWalk_next_last (β : Bool) : (2 * C.m + 6 + 1) % (C.sideWalk β).n = 0 := by
  rw [sideWalk_n, show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self]

section
variable (hP : C.P.Simple)
include hP

theorem sideVertex_pred_ne (hk : 1 ≤ k) :
    C.vertex (k - 1) ≠ C.vertex k := by
  grind [sideVertex_succ_ne]

/-- **Cleanness at an inner corner of the tour.** -/
theorem sideClean_tour_vertex (hβ : C.SideGood β)
    (hi0 : 0 < i) (hi : i < 2 * C.m) : SideClean (C.sideWalk β) C.dom (i + 6) 0 := by
  have hcur : (C.sideWalk β).vtx (i + 6) = C.vertex (C.sideIdx β i) :=
    C.sideWalk_vtx_tour β hi.le
  obtain ⟨r, hr, hloc⟩ := C.sideLocal_vertex hP (C.sideIdx_le β i)
  refine_r_4
  rw [sidePt_zero, hcur] at hx
  rw [sideLeft_zero, show (C.sideWalk β).vtx ((i + 6 + (C.sideWalk β).n - 1) % (C.sideWalk β).n) =
      C.vertex (C.sideIdx β (i - 1)) by
      grind [sideWalk_prev_tour, sideTour, sideWalk_vtx_tour], hcur, show (C.sideWalk β).vtx ((i + 6 + 1) % (C.sideWalk β).n) =
      C.vertex (C.sideIdx β (i + 1)) by
      grind [sideWalk_next_tour, sideTour, sideWalk_vtx_tour]] at hxl
  -- the middle passage through the top vertex
  have hmid : C.sideIdx β i = C.topIdx → x ∈ C.slit → False := by
    intro hkT hxs
    obtain ⟨hT0, hTm⟩ := auto C.sideTour_top_inner β
    obtain ⟨hp, hn⟩ := C.sideTour_top_mid β hi0 hi hT0 hTm hkT
    rw [hp, hn, hkT] at hxl
    exact sideLeftOf_not_seg (C.sideTop_mid_slit hP hβ hT0 hTm) hxs hxl
  rcases C.sideTour_corner β hi0 hi with ⟨h0, hm, hp, hn⟩ | ⟨h0, hm, hp, hn⟩ | ⟨h0, hp, hn⟩ |
      ⟨h0, hp, hn⟩
  · rcases hloc x hx hxd with ⟨-, hxs⟩ | ⟨-, hxs⟩ | ⟨hkT⟩
    · grind [sideVertex_pred_ne, sideLeftOf_not_seg_prev]
    all_goals grind [sideLeftOf_not_seg_next, sideVertex_succ_ne]
  · rcases hloc x hx hxd with ⟨-, hxs⟩ | ⟨-, hxs⟩ | ⟨hkT, hxs⟩
    · rw [show C.sideIdx β (i + 1) = C.sideIdx β i - 1 by omega] at hxl
      rw [segment_comm] at hxs
      grind [sideLeftOf_not_seg_next, sideVertex_pred_ne]
    · rw [hp] at hxl
      rw [segment_comm] at hxs
      grind [sideVertex_succ_ne, sideLeftOf_not_seg_prev]
    grind
  · rcases hloc x hx hxd with ⟨h1, -⟩ | ⟨-, hxs⟩ | ⟨hkT⟩
    · omega
    · grind [sideLeftOf_not_seg_next, sideVertex_succ_ne]
    grind
  grind [topIdx, sideVertex_pred_ne, sideLeftOf_not_seg_prev]

/-- **Cleanness at the first corner of the top vertex** (down the slit, then along the chain). -/
theorem sideClean_top_first (hβ : C.SideGood β) :
    SideClean (C.sideWalk β) C.dom (0 + 6) 0 := by
  have hm := C.one_le
  have hcur : (C.sideWalk β).vtx (0 + 6) = C.top := by
    grind [sideTour_zero, sideWalk_vtx_tour]
  obtain ⟨r, hr, hloc⟩ := C.sideLocal_vertex hP C.topIdx_le
  refine_r_4
  rw [sidePt_zero, hcur] at hx
  rw [sideLeft_zero, show (C.sideWalk β).vtx ((0 + 6 + (C.sideWalk β).n - 1) % (C.sideWalk β).n) =
      C.slitTop by rw [C.sideWalk_prev_six β]; rfl, hcur, show (C.sideWalk β).vtx ((0 + 6 + 1) % (C.sideWalk β).n) = C.sideTour β 1 by
      rwd [C.sideWalk_next_tour, C.sideWalk_vtx_tour]] at hxl
  obtain ⟨hn1, hn2, hn3, -⟩ := C.sideTour_nbrs β
  have hle1 := C.sideIdx_le β 1
  have hnb : ∀ w, w + 1 = C.topIdx ∨ w = C.topIdx + 1 → w ≤ C.m →
      w = C.sideIdx β 1 ∨ w = C.sideIdx β (2 * C.m - 1) →
      ∀ y ∈ Chazelle.segment C.top (C.vertex w), ¬ sideLeftOf C.slitTop C.top (C.sideTour β 1) y := by
    grind [sideTop_first_other, sideLeftOf_not_seg, sideLeftOf_not_seg_next, sideTour, sideTour_one_ne_top]
  rcases hloc x hx hxd with ⟨h1, hxs⟩ | ⟨h1, hxs⟩ | ⟨-, hxs⟩
  · rw [segment_comm] at hxs
    exact auto hnb _ _ _ (hn1 h1) x
  · exact auto hnb _ (Or.inr rfl) _ (hn2 h1) x
  · exact sideLeftOf_not_seg_prev C.sideSlitTop_ne_top (by rwa [segment_comm]) hxl

/-- **Cleanness at the last corner of the top vertex** (along the chain, then up the slit). -/
theorem sideClean_top_last (hβ : C.SideGood β) :
    SideClean (C.sideWalk β) C.dom (2 * C.m + 6) 0 := by
  have hm := C.one_le
  have hcur : (C.sideWalk β).vtx (2 * C.m + 6) = C.top := by
    rw [C.sideWalk_vtx_tour β le_rfl, sideTour_two_m]
  obtain ⟨r, hr, hloc⟩ := C.sideLocal_vertex hP C.topIdx_le
  refine_r_4
  rw [sidePt_zero, hcur] at hx
  rw [sideLeft_zero, show (C.sideWalk β).vtx ((2 * C.m + 6 + (C.sideWalk β).n - 1) % (C.sideWalk β).n) =
      C.sideTour β (2 * C.m - 1) by
      rwd [C.sideWalk_prev_tour, C.sideWalk_vtx_tour], hcur, show (C.sideWalk β).vtx ((2 * C.m + 6 + 1) % (C.sideWalk β).n) = C.slitTop by
      rw [C.sideWalk_next_last β]; rfl] at hxl
  obtain ⟨hn1, hn2, -, hn4, -⟩ := C.sideTour_nbrs β
  have hle2 := C.sideIdx_le β (2 * C.m - 1)
  have hnb : ∀ w, w + 1 = C.topIdx ∨ w = C.topIdx + 1 → w ≤ C.m →
      w = C.sideIdx β 1 ∨ w = C.sideIdx β (2 * C.m - 1) →
      ∀ y ∈ Chazelle.segment (C.vertex w) C.top,
        ¬ sideLeftOf (C.sideTour β (2 * C.m - 1)) C.top C.slitTop y := by
    intro w hw hwm hw' y hy
    by_cases h2 : w = C.sideIdx β (2 * C.m - 1)
    · subst h2
      exact sideLeftOf_not_seg_prev (C.sideTour_last_ne_top hP β) hy
    · have hT0 : 0 < C.topIdx := by
        omega
      have hTm : C.topIdx < C.m := by
        omega
      rw [hw'.resolve_right h2, segment_comm] at hy
      grind [sideLeftOf_not_seg, sideTop_last_other, sideTour]
  rcases hloc x hx hxd with ⟨h1, hxs⟩ | ⟨h1, hxs⟩ | ⟨-, hxs⟩
  · exact auto hnb _ _ _ (hn1 h1) x
  · rw [segment_comm] at hxs
    exact auto hnb _ (Or.inr rfl) _ (hn2 h1) x
  · exact sideLeftOf_not_seg_next C.sideSlitTop_ne_top hxs hxl

/-- **Cleanness inside an edge of the tour.** -/
theorem sideClean_tour_edge (β : Bool) (hi : i < 2 * C.m)
    (ht : t ∈ Ioo 0 1) : SideClean (C.sideWalk β) C.dom (i + 6) t := by
  have hcur : (C.sideWalk β).vtx (i + 6) = C.vertex (C.sideIdx β i) :=
    C.sideWalk_vtx_tour β hi.le
  have hnext : (C.sideWalk β).vtx ((i + 6 + 1) % (C.sideWalk β).n) =
      C.vertex (C.sideIdx β (i + 1)) := by
    grind [sideWalk_next_tour, sideTour, sideWalk_vtx_tour]
  have hle := C.sideIdx_le β (i + 1)
  have hle' := C.sideIdx_le β i
  rcases C.sideTour_step β i with h | h
  · obtain ⟨r, hr, hloc⟩ := auto C.sideLocal_open hP (k := C.sideIdx β i)
    refine_r_4
    rw [sideLeft_edge (by grind [sideVertex_succ_ne]) ht, hcur, hnext, h] at hxl
    unfold Polygon.sidePt at hx
    rw [hcur, hnext, h] at hx
    rw [Geometry.det_eq_zero_of_mem_segment (hloc x hx hxd)] at hxl
    grind
  · obtain ⟨r, hr, hloc⟩ := auto C.sideLocal_open hP (k := C.sideIdx β (i + 1)) _ (show 1 - t ∈ Ioo 0 1 by grind)
    refine_r_4
    rw [sideLeft_edge (by grind [sideVertex_succ_ne]) ht, hcur, hnext, ← h] at hxl
    unfold Polygon.sidePt at hx
    grind [segment]

end

/-! ### Cleanness of the box block of the corrected walk -/

theorem sideClean_box (hset : W.sidePt p t ∉ C.set)
    (hr : 0 < r)
    (h : ∀ x ∈ ball (W.sidePt p t) r, sideLeft W p t x → x ∈ box C.radius ∧ x ∉ C.slit) :
    SideClean W C.dom p t := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 C.isClosed_set.isOpen_compl _ hset
  refine ⟨min r r₁, lt_min hr hr₁, fun x hx hxd hxl => ?_⟩
  have hx2 : x ∉ C.set := hb₁ (ball_subset_ball (min_le_right _ _) hx)
  obtain ⟨hb⟩ := h x (ball_subset_ball (min_le_left _ _) hx) hxl
  exact hxd (auto C.mem_dom_iff.2)

theorem sideNot_mem_set_of_abs (h : C.radius ≤ |q.1| ∨ C.radius ≤ |q.2|) :
    q ∉ C.set := by
  intro hq
  have h1 := C.abs_le_coordBound_of_mem_set hq
  grind [radius]

theorem sideNot_mem_set_of_high (h : C.top.2 < q.2) : q ∉ C.set := fun hq =>
  absurd (C.snd_le_top_of_mem_set hq) (not_le.2 h)

theorem sideNot_mem_slit_of_fst (h : x.1 ≠ C.top.1) : x ∉ C.slit := fun hs =>
  h (C.mem_slit_iff.1 hs).1

theorem sideNot_mem_slit_of_low (h : x.2 < C.top.2) : x ∉ C.slit := fun hs =>
  absurd (C.mem_slit_iff.1 hs).2.1 (not_le.2 h)

theorem sideWalk_mod_small (β : Bool) (hp : p < 2 * C.m + 7) :
    p % (C.sideWalk β).n = p := by rw [sideWalk_n]; exact Nat.mod_eq_of_lt hp

theorem sideWalk_prev_zero (β : Bool) :
    (C.sideWalk β).vtx ((0 + (C.sideWalk β).n - 1) % (C.sideWalk β).n) = C.top := by
  rwd [sideWalk_n, show 0 + (2 * C.m + 7) - 1 = 2 * C.m + 6 by omega,
    Nat.mod_eq_of_lt, C.sideWalk_vtx_tour β le_rfl, sideTour_two_m]

theorem sideWalk_prev_small (β : Bool) (hp1 : 1 ≤ p) (hp : p ≤ 5) :
    (p + (C.sideWalk β).n - 1) % (C.sideWalk β).n = p - 1 := by
  rwd [sideWalk_n, show p + (2 * C.m + 7) - 1 = (p - 1) + (2 * C.m + 7) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt]

theorem sideWalk_vtx_six (β : Bool) : (C.sideWalk β).vtx 6 = C.top := by
  grind [sideTour_zero, sideWalk_vtx_tour]

/-- **Cleanness of the box block**: the corners of the box and the two corners at the top of the
slit. -/
theorem sideClean_box_vertex (β : Bool) (hp : p ≤ 5) :
    SideClean (C.sideWalk β) C.dom p 0 := by
  have hR := C.radius_pos
  have ht := abs_lt.1 C.abs_top_fst_lt_radius
  have htop := C.top_snd_lt_radius
  have hr : 0 < C.radius - |C.top.1| := by grind
  have hta := abs_le.1 (le_refl |C.top.1|)
  have hnext : ((p + 1) % (C.sideWalk β).n) = p + 1 := auto C.sideWalk_mod_small β
  interval_cases p
  · -- the top of the slit, from the slit to the top side
    refine C.sideClean_box (by
        grind [sideWalk_vtx_zero, slitTop, sidePt_zero, sideNot_mem_set_of_abs]) hr ?_
    intro x hx hxl
    rw [sidePt_zero, C.sideWalk_vtx_zero, mem_ball_iff_abs] at hx
    rw [sideLeft_zero, C.sideWalk_prev_zero, C.sideWalk_vtx_zero, hnext] at hxl
    change sideLeftOf C.top C.slitTop (-C.radius, C.radius) x at hxl
    rw_sideLeftOf_iff_pos
    obtain_hx1
    have e1 : x.1 < C.top.1 := by nlinarith
    have e2 : x.2 < C.radius := by nlinarith
    grind [sideNot_mem_slit_of_fst, box]
  · refine C.sideClean_box (by grind [sideWalk_vtx_one, sidePt_zero, sideNot_mem_set_of_abs]) hr ?_
    intro x hx hxl
    rw [sidePt_zero, C.sideWalk_vtx_one, mem_ball_iff_abs] at hx
    rwd [sideLeft_zero, C.sideWalk_prev_small, C.sideWalk_vtx_one,
      hnext] at hxl
    change sideLeftOf C.slitTop (-C.radius, C.radius) (-C.radius, -C.radius) x at hxl
    rw_sideLeftOf_iff_pos
    obtain_hx1
    have e1 : x.2 < C.radius := by nlinarith
    have e2 : -C.radius < x.1 := by nlinarith
    grind [sideNot_mem_slit_of_fst, box]
  · refine C.sideClean_box (by grind [sideWalk_vtx_two, sidePt_zero, sideNot_mem_set_of_abs]) hr ?_
    intro x hx hxl
    rw [sidePt_zero, C.sideWalk_vtx_two, mem_ball_iff_abs] at hx
    rwd [sideLeft_zero, C.sideWalk_prev_small, C.sideWalk_vtx_two,
      hnext] at hxl
    change sideLeftOf (-C.radius, C.radius) (-C.radius, -C.radius) (C.radius, -C.radius) x at hxl
    rw_sideLeftOf_iff_pos_2
    obtain_hx1
    have e1 : -C.radius < x.1 := by nlinarith
    have e2 : -C.radius < x.2 := by nlinarith
    grind [sideNot_mem_slit_of_fst, box]
  · refine C.sideClean_box (by grind [sidePt_zero, sideNot_mem_set_of_abs, sideWalk_vtx_three]) hr ?_
    intro x hx hxl
    rw [sidePt_zero, C.sideWalk_vtx_three, mem_ball_iff_abs] at hx
    rwd [sideLeft_zero, C.sideWalk_prev_small, C.sideWalk_vtx_three,
      hnext] at hxl
    change sideLeftOf (-C.radius, -C.radius) (C.radius, -C.radius) (C.radius, C.radius) x at hxl
    rw_sideLeftOf_iff_pos_2
    obtain_hx1
    have e1 : x.1 < C.radius := by nlinarith
    have e2 : -C.radius < x.2 := by nlinarith
    grind [sideNot_mem_slit_of_fst, box]
  · refine C.sideClean_box (by grind [sideWalk_vtx_four, sidePt_zero, sideNot_mem_set_of_abs]) hr ?_
    intro x hx hxl
    rw [sidePt_zero, C.sideWalk_vtx_four, mem_ball_iff_abs] at hx
    rwd [sideLeft_zero, C.sideWalk_prev_small, C.sideWalk_vtx_four,
      hnext] at hxl
    change sideLeftOf (C.radius, -C.radius) (C.radius, C.radius) C.slitTop x at hxl
    rw_sideLeftOf_iff_pos
    obtain_hx1
    have e1 : x.1 < C.radius := by nlinarith
    have e2 : x.2 < C.radius := by nlinarith
    grind [sideNot_mem_slit_of_fst, box]
  · refine C.sideClean_box (by
        grind [sideWalk_vtx_five, slitTop, sidePt_zero, sideNot_mem_set_of_abs]) hr ?_
    intro x hx hxl
    rw [sidePt_zero, C.sideWalk_vtx_five, mem_ball_iff_abs] at hx
    rwd [sideLeft_zero, C.sideWalk_prev_small, C.sideWalk_vtx_five,
      hnext, C.sideWalk_vtx_six] at hxl
    change sideLeftOf (C.radius, C.radius) C.slitTop C.top x at hxl
    rw_sideLeftOf_iff_pos
    have e1 : x.2 < C.radius := by nlinarith
    have e2 : C.top.1 < x.1 := by nlinarith
    grind [sideNot_mem_slit_of_fst, box]

theorem sideClean_box_edge_aux (ht : t ∈ Ioo 0 1)
    (hne : W.vtx p ≠ W.vtx ((p + 1) % W.n)) (hset : W.sidePt p t ∉ C.set) (hr : 0 < r)
    (h : ∀ x ∈ ball (W.sidePt p t) r, 0 < det (W.vtx p) (W.vtx ((p + 1) % W.n)) x →
      x ∈ box C.radius ∧ x ∉ C.slit) :
    SideClean W C.dom p t :=
  C.sideClean_box hset hr fun x hx hxl => h x hx ((sideLeft_edge hne ht x).1 hxl)

/-- Cleanness inside the closing edge (up the slit). -/
theorem sideClean_slit_up (β : Bool) (ht : t ∈ Ioo 0 1) :
    SideClean (C.sideWalk β) C.dom (2 * C.m + 6) t := by
  have_hta
  have hcur : (C.sideWalk β).vtx (2 * C.m + 6) = C.top := by
    rw [C.sideWalk_vtx_tour β le_rfl, sideTour_two_m]
  have hnext : (C.sideWalk β).vtx ((2 * C.m + 6 + 1) % (C.sideWalk β).n) = C.slitTop := by
    rw [C.sideWalk_next_last β]; rfl
  have hq : (C.sideWalk β).sidePt (2 * C.m + 6) t =
      (C.top.1, C.top.2 + t * (C.radius - C.top.2)) := by
    grind [Polygon.sidePt, slitTop]
  have hpos : 0 < t * (C.radius - C.top.2) := mul_pos ht0 (by linarith)
  have hpos' : 0 < (1 - t) * (C.radius - C.top.2) := mul_pos (by linarith) (by linarith)
  refine C.sideClean_box_edge_aux (by grind) (by grind [sideSlitTop_ne_top]) (by grind [sideNot_mem_set_of_high]) (show 0 < min (min (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2)))
      (C.top.1 + C.radius) by grind) fun x hx hxl => ?_
  rw_hq
  rw [hcur, hnext] at hxl
  simp only [det, slitTop] at hxl hx
  obtain_hx1
  have hm1 := min_le_left (min (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2)))
    (C.top.1 + C.radius)
  have hm2 := min_le_right (min (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2)))
    (C.top.1 + C.radius)
  have_hm3_2
  have e1 : x.1 < C.top.1 := by nlinarith
  exact ⟨⟨by grind, by grind⟩,
    C.sideNot_mem_slit_of_fst (ne_of_lt e1)⟩

/-- **Cleanness inside the edges of the box block** (the sides of the box and the slit). -/
theorem sideClean_box_edge (β : Bool) (hp : p ≤ 5 ∨ p = 2 * C.m + 6)
    (ht : t ∈ Ioo 0 1) : SideClean (C.sideWalk β) C.dom p t := by
  have hR := C.radius_pos
  have_hta
  rcases hp with hp | hp
  · have hnext : ((p + 1) % (C.sideWalk β).n) = p + 1 := auto C.sideWalk_mod_small β
    interval_cases p
    · -- the top side, west of the slit
      have hq : (C.sideWalk β).sidePt 0 t = (C.top.1 + t * (-C.radius - C.top.1), C.radius) := by
        grind [sideWalk_vtx_zero, Polygon.sidePt, sideWalk_vtx_one, slitTop]
      have hr : 0 < min (t * (C.radius + C.top.1)) ((1 - t) * (C.radius + C.top.1)) :=
        lt_min (by nlinarith) (by nlinarith)
      refine C.sideClean_box_edge_aux (by grind) (by
          rw [hnext, C.sideWalk_vtx_zero]
          intro h; have := congrArg Prod.fst h; change C.top.1 = -C.radius at this; linarith) (by grind [sideNot_mem_set_of_abs]) hr fun x hx hxl => ?_
      rw_hq
      change 0 < det C.slitTop (-C.radius, C.radius) x at hxl
      simp only [det, slitTop] at hxl hx
      obtain_hx1
      have e1 : x.2 < C.radius := by nlinarith
      grind [sideNot_mem_slit_of_fst, box]
    · -- the left side
      have hq : (C.sideWalk β).sidePt 1 t = (-C.radius, C.radius - 2 * t * C.radius) := by
        grind [sideWalk_vtx_two, Polygon.sidePt, sideWalk_vtx_one]
      have hr : 0 < min (min (2 * t * C.radius) (2 * (1 - t) * C.radius)) (C.top.1 + C.radius) :=
        lt_min (lt_min (by nlinarith) (by nlinarith)) (by linarith)
      refine C.sideClean_box_edge_aux (by grind) (by
          rw [hnext, C.sideWalk_vtx_one]
          intro h; have := congrArg Prod.snd h
          change C.radius = -C.radius at this; linarith) (by grind [sideNot_mem_set_of_abs]) hr fun x hx hxl => ?_
      rw_hq
      change 0 < det (-C.radius, C.radius) (C.sideWalk β |>.vtx 2) x at hxl
      rw [C.sideWalk_vtx_two] at hxl
      simp only [det] at hxl hx
      obtain_hx1
      have e1 : -C.radius < x.1 := by nlinarith
      grind [sideNot_mem_slit_of_fst, box]
    · -- the bottom side
      have hq : (C.sideWalk β).sidePt 2 t = (-C.radius + 2 * t * C.radius, -C.radius) := by
        grind [sideWalk_vtx_two, Polygon.sidePt, sideWalk_vtx_three]
      have hr : 0 < min (min (2 * t * C.radius) (2 * (1 - t) * C.radius)) (C.top.2 + C.radius) :=
        lt_min (lt_min (by nlinarith) (by nlinarith)) (by linarith)
      refine C.sideClean_box_edge_aux (by grind) (by grind [sideWalk_vtx_two, sideWalk_vtx_three]) (by grind [sideNot_mem_set_of_abs]) hr fun x hx hxl => ?_
      rw_hq
      rw [hnext, C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hxl
      simp only [det] at hxl hx
      obtain_hx1
      have e1 : -C.radius < x.2 := by nlinarith
      grind [box, sideNot_mem_slit_of_low]
    · -- the right side
      have hq : (C.sideWalk β).sidePt 3 t = (C.radius, -C.radius + 2 * t * C.radius) := by
        grind [Polygon.sidePt, sideWalk_vtx_four, sideWalk_vtx_three]
      have hr : 0 < min (min (2 * t * C.radius) (2 * (1 - t) * C.radius)) (C.radius - C.top.1) :=
        lt_min (lt_min (by nlinarith) (by nlinarith)) (by linarith)
      refine C.sideClean_box_edge_aux (by grind) (by grind [sideWalk_vtx_four, sideWalk_vtx_three]) (by grind [sideNot_mem_set_of_abs]) hr fun x hx hxl => ?_
      rw_hq
      rw [hnext, C.sideWalk_vtx_three, C.sideWalk_vtx_four] at hxl
      simp only [det] at hxl hx
      obtain_hx1
      have e1 : x.1 < C.radius := by nlinarith
      grind [sideNot_mem_slit_of_fst, box]
    · -- the top side, east of the slit
      have hq : (C.sideWalk β).sidePt 4 t = (C.radius + t * (C.top.1 - C.radius), C.radius) := by
        grind [Polygon.sidePt, sideWalk_vtx_five, sideWalk_vtx_four, slitTop]
      have hr : 0 < min (t * (C.radius - C.top.1)) ((1 - t) * (C.radius - C.top.1)) :=
        lt_min (by nlinarith) (by nlinarith)
      refine C.sideClean_box_edge_aux (by grind) (by grind [sideWalk_vtx_five, sideWalk_vtx_four, slitTop]) (by grind [sideNot_mem_set_of_abs]) hr fun x hx hxl => ?_
      rw_hq
      rw [hnext, C.sideWalk_vtx_four, C.sideWalk_vtx_five] at hxl
      simp only [det, slitTop] at hxl hx
      obtain_hx1
      have e1 : x.2 < C.radius := by nlinarith
      grind [sideNot_mem_slit_of_fst, box]
    · -- down the slit
      have hq : (C.sideWalk β).sidePt 5 t = (C.top.1, C.radius + t * (C.top.2 - C.radius)) := by
        grind [Polygon.sidePt, sideWalk_vtx_five, slitTop, sideWalk_vtx_six]
      have hr : 0 < min (min (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2)))
          (C.radius - C.top.1) :=
        lt_min (lt_min (by nlinarith) (by nlinarith)) (by linarith)
      refine C.sideClean_box_edge_aux (by grind) (by
          rw [hnext, C.sideWalk_vtx_five, C.sideWalk_vtx_six]; exact C.sideSlitTop_ne_top) (by rw [hq]; apply C.sideNot_mem_set_of_high; nlinarith) hr fun x hx hxl => ?_
      rw_hq
      rw [hnext, C.sideWalk_vtx_five, C.sideWalk_vtx_six] at hxl
      simp only [det, slitTop] at hxl hx
      obtain_hx1
      have hm1 := min_le_left (min (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2)))
        (C.radius - C.top.1)
      have hm2 := min_le_right (min (t * (C.radius - C.top.2)) ((1 - t) * (C.radius - C.top.2)))
        (C.radius - C.top.1)
      have_hm3_2
      have e1 : C.top.1 < x.1 := by nlinarith
      exact ⟨⟨by grind, by grind⟩,
        C.sideNot_mem_slit_of_fst (ne_of_gt e1)⟩
  grind [sideClean_slit_up]

/-! ### The corrected walk: nondegeneracy, trace and cleanness of every position -/

theorem sideWalk_lt_cases (β : Bool) (hp : p < (C.sideWalk β).n) :
    p ≤ 5 ∨ (∃ i, i < 2 * C.m ∧ p = i + 6) ∨ p = 2 * C.m + 6 := by
  rw [sideWalk_n] at hp
  by_cases h5 : p ≤ 5
  · omega
  · by_cases hl : p = 2 * C.m + 6
    · omega
    · exact Or.inr (Or.inl ⟨p - 6, by grind⟩)

/-- The corrected walk has nondegenerate edges. -/
theorem sideWalk_nd (hP : C.P.Simple) (β : Bool) :
    ∀ p < (C.sideWalk β).n, (C.sideWalk β).vtx p ≠ (C.sideWalk β).vtx ((p + 1) % (C.sideWalk β).n) := by
  intro p hp
  have hta := abs_lt.1 C.abs_top_fst_lt_radius
  rcases_sideWalk_lt_cases
  · rwd [C.sideWalk_mod_small]
    interval_cases p
    · grind [sideWalk_vtx_zero, sideWalk_vtx_one, slitTop]
    all_goals grind [sideWalk_vtx_two, sideWalk_vtx_five, sideWalk_vtx_four, sideSlitTop_ne_top, sideWalk_vtx_one, slitTop, sideWalk_vtx_six, sideWalk_vtx_three]
  · grind [sideWalk_next_tour, sideTour_step, sideTour, sideVertex_succ_ne, sideWalk_vtx_tour]
  · rw [C.sideWalk_next_last β, C.sideWalk_vtx_tour β le_rfl, sideTour_two_m, C.sideWalk_vtx_zero]
    exact C.sideSlitTop_ne_top.symm

theorem sideLerp_mem_set {a b : ℕ} (hab : b = a + 1 ∨ b + 1 = a) (hle : a ≤ C.m) (hle' : b ≤ C.m)
 (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : lerp (C.vertex a) (C.vertex b) t ∈ C.set := by
  rcases hab with rfl | rfl
  · exact ⟨a, by omega, by rw [C.chainEdge_eq]; exact auto lerp_mem_segment⟩
  · refine ⟨b, by omega, ?_⟩
    rw [C.chainEdge_eq, segment_comm]
    exact auto lerp_mem_segment

theorem sideNot_mem_dom_of_abs (h : |x.1| = C.radius ∨ |x.2| = C.radius) :
    x ∉ C.dom := by grind [dom, box]

/-- **The corrected walk avoids the domain.** -/
theorem sideWalk_trace (β : Bool) :
    ∀ p < (C.sideWalk β).n, ∀ t, 0 ≤ t → t ≤ 1 → (C.sideWalk β).sidePt p t ∉ C.dom := by
  intro p hp t ht0 ht1
  have hR := C.radius_pos
  rcases_sideWalk_lt_cases
  · unfold Polygon.sidePt
    rwd [C.sideWalk_mod_small]
    interval_cases p
    · grind [sideWalk_vtx_zero, sideWalk_vtx_one, slitTop, sideNot_mem_dom_of_abs]
    · grind [sideWalk_vtx_two, sideWalk_vtx_one, sideNot_mem_dom_of_abs]
    · grind [sideWalk_vtx_two, sideNot_mem_dom_of_abs, sideWalk_vtx_three]
    · grind [sideWalk_vtx_four, sideNot_mem_dom_of_abs, sideWalk_vtx_three]
    · grind [sideWalk_vtx_five, sideWalk_vtx_four, slitTop, sideNot_mem_dom_of_abs]
    · rw [C.sideWalk_vtx_five, show (5 + 1) = 6 from rfl, C.sideWalk_vtx_six]
      intro hd
      apply C.not_mem_slit_of_mem_dom hd
      rw [slit, segment_comm]; exact auto lerp_mem_segment
  · unfold Polygon.sidePt
    rwd [C.sideWalk_next_tour β hi, C.sideWalk_vtx_tour β hi.le, C.sideWalk_vtx_tour]
    intro hd
    apply C.not_mem_set_of_mem_dom hd
    grind [sideIdx, sideTour_step, sideLerp_mem_set, sideTour]
  · unfold Polygon.sidePt
    rw [C.sideWalk_next_last β, C.sideWalk_vtx_tour β le_rfl, sideTour_two_m, C.sideWalk_vtx_zero]
    intro hd
    apply C.not_mem_slit_of_mem_dom hd
    exact auto lerp_mem_segment

/-- **Every position of the corrected walk is clean for the domain**: near every point of the
walk, no point outside `dom C` lies in the open left sector of the walk there. -/
theorem sideWalk_clean (hP : C.P.Simple) (hβ : C.SideGood β) :
    ∀ p < (C.sideWalk β).n, ∀ t, 0 ≤ t → t < 1 → SideClean (C.sideWalk β) C.dom p t := by
  grind [sideClean_box_vertex, sideClean_tour_edge, sideWalk_lt_cases, sideClean_top_last, sideClean_top_first, sideClean_box_edge, sideClean_tour_vertex]

/-! ### Disjointness of the left sectors of distinct positions at a common point -/

/-- Two distinct inner visits of the same chain vertex leave it in opposite directions. -/
theorem sideTour_two_visits (β : Bool) (hi : i < 2 * C.m) (hi' : i' < 2 * C.m)
    (hne : i ≠ i') (heq : C.sideIdx β i = C.sideIdx β i') :
    (C.sideIdx β (i + 1) = C.sideIdx β i + 1 ∧ C.sideIdx β (i' + 1) + 1 = C.sideIdx β i) ∨
      (C.sideIdx β (i + 1) + 1 = C.sideIdx β i ∧ C.sideIdx β (i' + 1) = C.sideIdx β i + 1) := by
  have hm2 := C.two_m_pos
  have hj : (C.sideS β + i) % (2 * C.m) ≠ (C.sideS β + i') % (2 * C.m) := by
    intro h
    exact hne (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' (C.sideS β) h) hi hi')
  rw [C.sideIdx_succ, C.sideIdx_succ]
  rw [sideIdx_eq, sideIdx_eq] at heq
  rw [sideIdx_eq]
  have h1 := Nat.mod_lt (C.sideS β + i) hm2
  have h2 := Nat.mod_lt (C.sideS β + i') hm2
  grind

theorem sideTop_nonSpike_up (k : ℕ) (hk : k ≤ C.m) :
    sideNonSpike (C.vertex k - C.top) (C.slitTop - C.top) := by
  rintro ⟨hc, hd⟩
  unfold sideCross sideDot at *
  simp only [Prod.fst_sub, Prod.snd_sub, slitTop, sub_self, mul_zero, sub_zero] at hc hd
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (C.vertex_snd_le_top hk)) (sub_pos.2 C.top_snd_lt_radius).le]

theorem sideTour_one_eq_last (β : Bool) (hT : C.topIdx = 0 ∨ C.topIdx = C.m) :
    C.sideTour β 1 = C.sideTour β (2 * C.m - 1) := by
  grind [sideIdx, sideTour_nbrs, sideTour]

/-- The three corners at the top vertex have pairwise disjoint left sectors. -/
theorem sideTop_disj (hP : C.P.Simple) (hβ : C.SideGood β) (x : Point) :
    ¬ (sideLeftOf C.slitTop C.top (C.sideTour β 1) x ∧
        sideLeftOf (C.sideTour β (2 * C.m - 1)) C.top C.slitTop x) ∧
      ((0 < C.topIdx ∧ C.topIdx < C.m) →
        ¬ (sideLeftOf C.slitTop C.top (C.sideTour β 1) x ∧
          sideLeftOf (C.sideTour β 1) C.top (C.sideTour β (2 * C.m - 1)) x)) ∧
      ((0 < C.topIdx ∧ C.topIdx < C.m) →
        ¬ (sideLeftOf (C.sideTour β (2 * C.m - 1)) C.top C.slitTop x ∧
          sideLeftOf (C.sideTour β 1) C.top (C.sideTour β (2 * C.m - 1)) x)) := by
  have hn0 := sub_ne_zero_of_ne' (C.sideTour_one_ne_top hP β)
  have hp0 :=
    sub_ne_zero_of_ne' (C.sideTour_last_ne_top hP β)
  have hU0 := sub_ne_zero_of_ne' C.sideSlitTop_ne_top
  have hnU := C.sideTop_nonSpike_up _ (C.sideIdx_le β 1)
  unfold sideLeftOf
  refine_script
  · rintro ⟨h1⟩
    by_cases hT : C.topIdx = 0 ∨ C.topIdx = C.m
    · grind [sideTour_one_eq_last, sideTour, sideCcw_asymm]
    · grind [sideCcw_rotate, sideTour, sideTop_nonSpike, sideCcw_asymm, sideCcw_sub_left, topIdx, SideGood]
  all_goals grind [sideCcw_sub_right, SideGood, sideTop_nonSpike, sideCcw_asymm, sideCcw_sub_left]

/-- The points of the box block of the walk. -/
theorem sidePt_box (β : Bool) (t : ℝ) :
    (C.sideWalk β).sidePt 0 t = (C.top.1 + t * (-C.radius - C.top.1), C.radius) ∧
    (C.sideWalk β).sidePt 1 t = (-C.radius, C.radius - 2 * t * C.radius) ∧
    (C.sideWalk β).sidePt 2 t = (-C.radius + 2 * t * C.radius, -C.radius) ∧
    (C.sideWalk β).sidePt 3 t = (C.radius, -C.radius + 2 * t * C.radius) ∧
    (C.sideWalk β).sidePt 4 t = (C.radius + t * (C.top.1 - C.radius), C.radius) ∧
    (C.sideWalk β).sidePt 5 t = (C.top.1, C.radius + t * (C.top.2 - C.radius)) ∧
    (C.sideWalk β).sidePt (2 * C.m + 6) t = (C.top.1, C.top.2 + t * (C.radius - C.top.2)) := by
  have hm := C.one_le
  have h1 : ∀ p, p ≤ 5 → (p + 1) % (C.sideWalk β).n = p + 1 := fun p hp =>
    auto C.sideWalk_mod_small β
  unfold Polygon.sidePt
  refine_script_4
  · rwd [h1, C.sideWalk_vtx_zero, show (0 + 1) = 1 from rfl, C.sideWalk_vtx_one]
    grind [slitTop]
  · rwd [h1, C.sideWalk_vtx_one, show (1 + 1) = 2 from rfl, C.sideWalk_vtx_two]
    grind [radius]
  · rwd [h1, C.sideWalk_vtx_two, show (2 + 1) = 3 from rfl,
      C.sideWalk_vtx_three]
    grind [radius]
  · rwd [h1, C.sideWalk_vtx_three, show (3 + 1) = 4 from rfl,
      C.sideWalk_vtx_four]
    grind
  · rwd [h1, C.sideWalk_vtx_four, show (4 + 1) = 5 from rfl,
      C.sideWalk_vtx_five]
    grind [slitTop]
  · rwd [h1, C.sideWalk_vtx_five, show (5 + 1) = 6 from rfl,
      C.sideWalk_vtx_six]
    grind [slitTop]
  grind [sideWalk_vtx_zero, sideTour_two_m, sideWalk_vtx_tour, slitTop, sideWalk_next_last]

/-- The points of the box block are off the chain, and those on the open vertical sides of the
box are on the edges `1` or `3`. -/
theorem sideWalk_box_pt (β : Bool) (hp : p ≤ 5 ∨ (p = 2 * C.m + 6 ∧ 0 < t))
    (ht : 0 ≤ t) (ht1 : t < 1) :
    (C.sideWalk β).sidePt p t ∉ C.set ∧
      (|((C.sideWalk β).sidePt p t).1| = C.radius → |((C.sideWalk β).sidePt p t).2| < C.radius →
        ((p = 1 ∧ ((C.sideWalk β).sidePt p t).1 = -C.radius) ∨
          (p = 3 ∧ ((C.sideWalk β).sidePt p t).1 = C.radius)) ∧ 0 < t) := by
  have hR := C.radius_pos
  have hta := abs_lt.1 C.abs_top_fst_lt_radius
  have htop := C.top_snd_lt_radius
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := C.sidePt_box β t
  rcases hp with hp | ⟨rfl, htp⟩
  · interval_cases p
    · grind [sideNot_mem_set_of_abs]
    · rw [e1]
      refine ⟨C.sideNot_mem_set_of_abs (by grind), ?_⟩
      intro _ h
      refine ⟨by grind, ?_⟩
      rcases ht.lt_or_eq with h' | h'
      all_goals grind
    · grind [sideNot_mem_set_of_abs]
    · rw [e3]
      refine ⟨C.sideNot_mem_set_of_abs (by grind), ?_⟩
      intro _ h
      refine ⟨by grind, ?_⟩
      rcases ht.lt_or_eq with h' | h'
      all_goals grind
    · grind [sideNot_mem_set_of_abs]
    · rw [e5]
      refine ⟨C.sideNot_mem_set_of_high (by nlinarith), ?_⟩
      grind
  · rw [e6]
    refine ⟨C.sideNot_mem_set_of_high (by nlinarith), ?_⟩
    grind

theorem sidePt_tour (β : Bool) (hi : i < 2 * C.m) (t : ℝ) :
    (C.sideWalk β).sidePt (i + 6) t = lerp (C.sideTour β i) (C.sideTour β (i + 1)) t := by
  grind [sideWalk_next_tour, Polygon.sidePt, sideWalk_vtx_tour]

theorem sideLeft_tour_first (β : Bool) (x : Point) :
    sideLeft (C.sideWalk β) (0 + 6) 0 x ↔ sideLeftOf C.slitTop C.top (C.sideTour β 1) x := by
  have hm := C.one_le
  rwd [sideLeft_zero, C.sideWalk_prev_six β, C.sideWalk_next_tour,
    C.sideWalk_vtx_tour, C.sideWalk_vtx_tour, sideTour_zero]
  rfl

theorem sideLeft_tour_inner (β : Bool) (hi0 : 0 < i) (hi : i < 2 * C.m) (x : Point) :
    sideLeft (C.sideWalk β) (i + 6) 0 x ↔
      sideLeftOf (C.sideTour β (i - 1)) (C.sideTour β i) (C.sideTour β (i + 1)) x := by
  grind [sideWalk_prev_tour, sideWalk_next_tour, sideWalk_vtx_tour, sideLeft_zero]

theorem sideLeft_tour_last (β : Bool) (x : Point) :
    sideLeft (C.sideWalk β) (2 * C.m + 6) 0 x ↔
      sideLeftOf (C.sideTour β (2 * C.m - 1)) C.top C.slitTop x := by
  have hm := C.one_le
  rwd [sideLeft_zero, C.sideWalk_prev_tour, C.sideWalk_next_last β,
    C.sideWalk_vtx_tour, C.sideWalk_vtx_tour β le_rfl, sideTour_two_m]
  rfl

/-- A point inside a tour edge is a point of an open chain edge. -/
theorem sideTour_open (β : Bool) (hi : i < 2 * C.m) (ht : t ∈ Ioo 0 1) :
    ∃ k, k < C.m ∧ ∃ s ∈ Ioo 0 1,
      (C.sideWalk β).sidePt (i + 6) t = lerp (C.vertex k) (C.vertex (k + 1)) s ∧
      ((C.sideIdx β i = k ∧ C.sideIdx β (i + 1) = k + 1) ∨
        (C.sideIdx β i = k + 1 ∧ C.sideIdx β (i + 1) = k)) := by
  rw [C.sidePt_tour β hi]
  have hle := C.sideIdx_le β (i + 1)
  have hle' := C.sideIdx_le β i
  unfold sideTour
  rcases C.sideTour_step β i with h | h
  · exact ⟨C.sideIdx β i, by omega, t, ht, by grind⟩
  · refine ⟨C.sideIdx β (i + 1), by omega, 1 - t, by grind, ?_,
      by omega⟩
    grind

/-- **Disjointness at the chain**: two distinct positions of the corrected walk at the same point
of the chain have disjoint open left sectors. -/
theorem sideDisj_tour (hP : C.P.Simple) (hβ : C.SideGood β)
    (hi : i ≤ 2 * C.m) (hi' : i' ≤ 2 * C.m) (ht : 0 ≤ t) (ht1 : t < 1) (ht' : 0 ≤ t') (ht1' : t' < 1)
    (hit : i = 2 * C.m → t = 0) (hit' : i' = 2 * C.m → t' = 0) (hne : i = i' → t ≠ t')
    (heq : (C.sideWalk β).sidePt (i + 6) t = (C.sideWalk β).sidePt (i' + 6) t') (x : Point) :
    ¬ (sideLeft (C.sideWalk β) (i + 6) t x ∧ sideLeft (C.sideWalk β) (i' + 6) t' x) := by
  have hvv : ∀ j j' : ℕ, j < j' → j' ≤ 2 * C.m → C.sideIdx β j = C.sideIdx β j' →
      ¬ (sideLeft (C.sideWalk β) (j + 6) 0 x ∧ sideLeft (C.sideWalk β) (j' + 6) 0 x) := by
    intro j j' hjj hj' hidx
    by_cases hT : C.sideIdx β j = C.topIdx
    · obtain ⟨d1⟩ := C.sideTop_disj hP hβ x
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        rw [C.sideLeft_tour_first]
        rcases lt_or_eq_of_le hj' with h2 | h2
        all_goals grind [sideLeft_tour_inner, top, sideTour, sideLeft_tour_last, sideTour_top_mid, sideTour_top_inner]
      · rcases lt_or_eq_of_le hj' with h2 | h2
        · -- two inner visits of the top vertex: impossible
          exfalso
          obtain ⟨hT0, hTm⟩ := C.sideTour_top_inner β h0 (by omega) hT
          have e1 := (C.sideTour_top_mid β h0 (by omega) hT0 hTm hT).2
          have e2 := (C.sideTour_top_mid β (by omega) h2 hT0 hTm (hidx ▸ hT)).2
          grind [sideTour_two_visits]
        grind [sideLeft_tour_inner, top, sideTour, sideLeft_tour_last, sideTour_top_mid, sideTour_top_inner]
    · -- a chain vertex other than the top vertex: two inner visits, forwards and backwards
      have hj0 : 0 < j := by
        grind [sideIdx_zero]
      have hj2 : j' < 2 * C.m := by
        rcases lt_or_eq_of_le hj' with h | h
        all_goals grind [sideIdx_two_m]
      rwd [C.sideLeft_tour_inner, C.sideLeft_tour_inner]
      have hv := C.sideTour_two_visits β (by omega) hj2 (by omega) hidx
      rcases C.sideTour_corner β hj0 (by omega) with ⟨a0, am, ap, an⟩ | ⟨a0, am, ap, an⟩ |
          ⟨a0, ap, an⟩ | ⟨a0, ap, an⟩ <;>
        rcases C.sideTour_corner β (by omega) hj2 with ⟨b0⟩ |
          ⟨b0⟩ | ⟨b0⟩ | ⟨b0⟩
      all_goals first
        | (exfalso; rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        | skip
      all_goals unfold sideTour sideLeftOf
      · -- forward then backward
        have e1 : C.sideIdx β (j - 1) = C.sideIdx β j - 1 := by omega
        grind [sideChain_nonSpike, sideVertex_succ_ne, sideCcw_asymm]
      · -- backward then forward
        have e1 : C.sideIdx β (j + 1) = C.sideIdx β j - 1 := by omega
        grind [sideChain_nonSpike, sideCcw_asymm, sideVertex_pred_ne]
  -- the edge case
  have hee : ∀ j j' : ℕ, j < 2 * C.m → j' < 2 * C.m → ∀ s s' : ℝ, s ∈ Ioo 0 1 →
      s' ∈ Ioo 0 1 → (j = j' → s ≠ s') →
      (C.sideWalk β).sidePt (j + 6) s = (C.sideWalk β).sidePt (j' + 6) s' →
      ¬ (sideLeft (C.sideWalk β) (j + 6) s x ∧ sideLeft (C.sideWalk β) (j' + 6) s' x) := by
    intro j j' hj hj' s s' hs hs' hne' heq'
    obtain ⟨k, hk, r, hr, hpk, hk1⟩ := C.sideTour_open β hj hs
    obtain ⟨k', hk', r', hr', hpk', hk1'⟩ := C.sideTour_open β hj' hs'
    have hkk : k = k' := by
      by_contra hkk
      have hmem : lerp (C.vertex k) (C.vertex (k + 1)) r ∈ C.chainEdge k' := by
        rw [← hpk, heq', hpk', C.chainEdge_eq]; exact lerp_mem_segment _ _ hr'.1.le hr'.2.le
      grind [sideOpen_not_mem_chainEdge]
    subst hkk
    have hnd := C.sideWalk_nd hP β
    rwd [sideLeft_edge (hnd _ (by grind [sideWalk_n])) hs,
      sideLeft_edge (hnd _ (by grind [sideWalk_n])) hs',
      C.sideWalk_next_tour β hj, C.sideWalk_next_tour β hj', C.sideWalk_vtx_tour β hj.le,
      C.sideWalk_vtx_tour, C.sideWalk_vtx_tour β hj'.le,
      C.sideWalk_vtx_tour]
    unfold sideTour
    have hsame : ¬ (C.sideIdx β j = C.sideIdx β j') := by
      intro hidx
      by_cases hjj : j = j'
      · grind [Polygon.sidePt, sideWalk_n]
      grind [sideTour_two_visits]
    rcases hk1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases hk1' with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · omega
    · rw [c1, c2, d1, d2]
      grind
    · rw [c1, c2, d1, d2]
      grind
    omega
  -- assembling the cases
  rcases ht.lt_or_eq with htp | htz <;> rcases ht'.lt_or_eq with htp' | htz'
  · grind
  · -- a vertex and an open edge point cannot coincide
    exfalso
    subst htz'
    obtain ⟨k, hk, r, hr, hpk, -⟩ := C.sideTour_open β (show i < 2 * C.m by grind) ⟨htp, ht1⟩
    rw [hpk, sidePt_zero, C.sideWalk_vtx_tour β hi'] at heq
    exact auto C.sideOpen_ne_vertex
  · exfalso
    subst htz
    obtain ⟨k, hk, r, hr, hpk, -⟩ := C.sideTour_open β (show i' < 2 * C.m by grind) ⟨htp', ht1'⟩
    rw [hpk, sidePt_zero, C.sideWalk_vtx_tour β hi] at heq
    exact C.sideOpen_ne_vertex hP hr heq.symm
  grind [sideVertex_inj, sideIdx_le, sideTour, sideWalk_vtx_tour, sidePt_zero]

theorem sideWalk_pos_cases (β : Bool) (hp : p < (C.sideWalk β).n) (ht : 0 ≤ t) :
    (p ≤ 5 ∨ (p = 2 * C.m + 6 ∧ 0 < t)) ∨ (∃ i, i ≤ 2 * C.m ∧ p = i + 6 ∧ (i = 2 * C.m → t = 0)) := by
  rcases_sideWalk_lt_cases
  · omega
  · exact Or.inr ⟨i, hi.le, rfl, by omega⟩
  · rcases ht.lt_or_eq with h | h
    · grind
    · exact Or.inr ⟨2 * C.m, le_rfl, rfl, fun _ => h.symm⟩

theorem sideWalk_tour_pt_mem (β : Bool) (hi : i ≤ 2 * C.m) (hit : i = 2 * C.m → t = 0)
    (ht : 0 ≤ t) (ht1 : t < 1) : (C.sideWalk β).sidePt (i + 6) t ∈ C.set := by
  rcases lt_or_eq_of_le hi with hi | hi
  · grind [sidePt_tour, sideIdx, sideTour_step, sideLerp_mem_set, sideTour]
  · subst hi
    rw [hit rfl, sidePt_zero, C.sideWalk_vtx_tour β le_rfl, sideTour_two_m]
    exact C.top_mem_set

/-- **Disjointness of the left sectors at a chord endpoint.**  Two distinct positions of the
corrected walk at a common point of the chain, or of an open vertical side of the box, have
disjoint open left sectors. -/
theorem sideWalk_disj (hP : C.P.Simple) (hβ : C.SideGood β)
    (hpa : pa < (C.sideWalk β).n) (hta : 0 ≤ ta) (hta1 : ta < 1)
    (hp : p < (C.sideWalk β).n) (ht : 0 ≤ t) (ht1 : t < 1) (hne : p = pa → t ≠ ta)
    (heq : (C.sideWalk β).sidePt p t = (C.sideWalk β).sidePt pa ta)
    (hq : (C.sideWalk β).sidePt pa ta ∈ C.set ∨
      (|((C.sideWalk β).sidePt pa ta).1| = C.radius ∧ |((C.sideWalk β).sidePt pa ta).2| < C.radius))
    (x : Point) : ¬ (sideLeft (C.sideWalk β) pa ta x ∧ sideLeft (C.sideWalk β) p t x) := by
  rcases C.sideWalk_pos_cases β hpa hta with hA | ⟨ia, hia, rfl, hiat⟩ <;>
    rcases C.sideWalk_pos_cases β hp ht with hX | ⟨i, hi, rfl, hit⟩
  · -- two positions of the box block
    obtain ⟨hA1, hA2⟩ := C.sideWalk_box_pt β hA hta hta1
    obtain ⟨hX1⟩ := auto C.sideWalk_box_pt β
    rcases hq with hq | ⟨hq1, hq2⟩
    · grind
    · obtain ⟨hA3⟩ := hA2 hq1 hq2
      rw [← heq] at hq1 hq2
      have hpp : p = pa := by
        grind
      subst hpp
      exfalso
      apply hne rfl
      exact Geometry.lerp_injective (C.sideWalk_nd hP β p hp) heq
  all_goals grind [sideWalk_tour_pt_mem, sideWalk_box_pt, sideDisj_tour]

/-! ### Chords as segments of the walk's complement -/

omit C in
theorem sideKey_inj (ht : 0 ≤ t) (ht1 : t < 1) (ht' : 0 ≤ t') (ht1' : t' < 1)
    (h : p + t = p' + t') : p = p' ∧ t = t' := by
  have hpp : p = p' := by
    rcases lt_trichotomy p p' with hlt | heq | hgt
    · exfalso
      have : (p : ℝ) + 1 ≤ p' := by exact_mod_cast hlt
      linarith
    · omega
    · exfalso
      have : (p' : ℝ) + 1 ≤ p := by exact_mod_cast hgt
      linarith
  grind

omit C in
/-- The two arcs cut by two distinct keys partition the other keys. -/
theorem sideInArc_swap {a b x : ℝ} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    sideInArc a b x ↔ ¬ sideInArc b a x := by
  grind [sideInArc]

/-! ### A correct turn at the top vertex always exists -/

omit C in
/-- **Coverage**: a direction `X` that lies on neither closed ray of the (non-spike) directions
`A`, `B` is strictly inside one of the two complementary counterclockwise arcs between them. -/
theorem sideCcw_or (hA : A ≠ 0) (hB : B ≠ 0) (hns : sideNonSpike A B)
    (hXA : ¬ (sideCross A X = 0 ∧ 0 ≤ sideDot A X))
    (hXB : ¬ (sideCross B X = 0 ∧ 0 ≤ sideDot B X)) : sideCcw A X B ∨ sideCcw B X A := by
  have hAA := sideDot_self_pos hA
  have hBB := sideDot_self_pos hB
  have eAB : sideCross B A = -sideCross A B := sideCross_swap _ _
  have eXA : sideCross X A = -sideCross A X := sideCross_swap _ _
  have eXB : sideCross X B = -sideCross B X := sideCross_swap _ _
  have D1 := side_dotCross A X B
  have D2 := side_dotCross B X A
  rw [eXB] at D1
  rw [eAB, eXA] at D2
  unfold sideCcw
  rw [eAB, eXA, eXB]
  push Not at hXA hXB
  rcases lt_trichotomy (sideCross A B) 0 with hab | hab | hab
  · -- `B` is clockwise from `A`: the arc from `B` to `A` is convex
    by_cases h1 : 0 < sideCross B X ∧ 0 < -sideCross A X
    · grind
    · left; right; left
      refine ⟨hab, ?_⟩
      by_contra hc
      push Not at hc h1
      obtain ⟨hc1, hc2⟩ := hc
      rcases lt_or_eq_of_le (show 0 ≤ sideCross B X by linarith) with hy | hy
      · have hx : sideCross A X = 0 := by grind
        rw [hx, zero_mul, add_zero] at D1
        nlinarith [mul_pos_of_neg_of_neg (hXA hx) hab, mul_pos hAA hy]
      · rw [← hy, zero_mul, add_zero] at D2
        nlinarith [mul_neg_of_neg_of_pos (hXB hy.symm) (neg_pos.2 hab),
          mul_nonneg hBB.le (neg_nonneg.2 hc1)]
  · -- straight
    have hL := side_lagrange A B
    have hd : sideDot A B < 0 := by
      rcases lt_trichotomy (sideDot A B) 0 with h | h | h
      · omega
      · nlinarith [mul_pos hAA hBB]
      · exact auto absurd _ hns
    rw [hab, mul_zero] at D1
    rcases lt_trichotomy (sideCross A X) 0 with hx | hx | hx
    · right; right; right; left
      refine ⟨by linarith, by grind [sideDot], ?_⟩
      nlinarith [mul_pos_of_neg_of_neg hx hd]
    · exfalso
      rw [hx, zero_mul, add_zero] at D1
      have DD := side_dotDot A X B
      rw [hx, zero_mul, add_zero] at DD
      have h5 := auto hXB
      rw [sideDot_comm] at h5
      nlinarith [mul_pos_of_neg_of_neg (hXA hx) hd, mul_neg_of_pos_of_neg hAA h5]
    grind
  · -- `B` is counterclockwise from `A`: the arc from `A` to `B` is convex
    by_cases h1 : 0 < sideCross A X ∧ 0 < -sideCross B X
    · grind
    · right; right; left
      refine ⟨by linarith, ?_⟩
      by_contra hc
      push Not at hc h1
      obtain ⟨hc1, hc2⟩ := hc
      rcases lt_or_eq_of_le (show 0 ≤ sideCross A X by linarith) with hx | hx
      · have hy : sideCross B X = 0 := by grind
        rw [hy, zero_mul, add_zero] at D2
        nlinarith [mul_pos_of_neg_of_neg (hXB hy) (neg_neg_of_pos hab), mul_pos hBB hx]
      · rw [← hx, zero_mul, add_zero] at D1
        nlinarith [mul_neg_of_neg_of_pos (hXA hx.symm) hab,
          mul_nonneg hAA.le (neg_nonneg.2 hc1)]

section
variable (hT0 : 0 < C.topIdx) (hTm : C.topIdx < C.m)
include hT0 hTm

theorem sideIdx_nbrs_true :
    C.sideIdx true 1 = C.topIdx + 1 ∧ C.sideIdx true (2 * C.m - 1) = C.topIdx - 1 := by
  rw [C.sideIdx_one, C.sideIdx_last, show C.sideS true % (2 * C.m) = C.topIdx by
      unfold sideS; simp only [↓reduceIte]; exact auto Nat.mod_eq_of_lt]
  rcases_side_mod_cases_2

theorem sideIdx_nbrs_false :
    C.sideIdx false 1 = C.topIdx - 1 ∧ C.sideIdx false (2 * C.m - 1) = C.topIdx + 1 := by
  rw [C.sideIdx_one, C.sideIdx_last, show C.sideS false % (2 * C.m) = 2 * C.m - C.topIdx by
      unfold sideS; simp only [Bool.false_eq_true, ↓reduceIte]; exact auto Nat.mod_eq_of_lt]
  rcases_side_mod_cases

end

open Classical in
/-- **The correct choice of the turn at the top vertex**: `true` (leave the top vertex towards
`v_{T+1}`, as `boundaryWalk` does) iff the slit direction lies strictly inside the
counterclockwise arc from `v_{T+1}` to `v_{T-1}` around the top vertex. -/
noncomputable def sideBeta : Bool :=
  decide (sideCcw (C.vertex (C.topIdx + 1) - C.top) (C.slitTop - C.top)
    (C.vertex (C.topIdx - 1) - C.top))

attribute [grind =] sideBeta

open Classical in
/-- Characterization of `sideBeta`. -/
theorem sideBeta_eq_true_iff : C.sideBeta = true ↔ sideCcw (C.vertex (C.topIdx + 1) - C.top)
    (C.slitTop - C.top) (C.vertex (C.topIdx - 1) - C.top) := by
  grind

theorem sideVertex_sub_top_ne (hP : C.P.Simple) (hk : k ≤ C.m) (hkT : k ≠ C.topIdx) :
    C.vertex k - C.top ≠ 0 :=
  sub_ne_zero_of_ne' fun h => hkT (C.sideVertex_inj hP hk C.topIdx_le h)

theorem sideUp_not_ray (k : ℕ) (hk : k ≤ C.m) (hne : C.vertex k - C.top ≠ 0) :
    ¬ (sideCross (C.vertex k - C.top) (C.slitTop - C.top) = 0 ∧
      0 ≤ sideDot (C.vertex k - C.top) (C.slitTop - C.top)) := by
  rintro ⟨hc, hd⟩
  have hy := C.vertex_snd_le_top hk
  have htop := C.top_snd_lt_radius
  apply hne
  unfold sideCross at hc
  unfold sideDot at hd
  simp only [Prod.fst_sub, Prod.snd_sub, slitTop, sub_self, mul_zero, sub_zero,
    zero_add] at hc hd
  have h1 : (C.vertex k).1 - C.top.1 = 0 := by
    grind
  have h2 : (C.vertex k).2 - C.top.2 = 0 := by nlinarith
  grind

/-- **The corrected walk turns correctly at the top vertex**: `C.sideBeta` satisfies the order
condition `SideGood` needed by `side_lemma21`. -/
theorem sideGood_sideBeta (hP : C.P.Simple) : C.SideGood C.sideBeta := by
  unfold SideGood
  by_cases hT0 : C.topIdx = 0
  · omega
  by_cases hTm : C.topIdx = C.m
  · omega
  have hm : C.topIdx < C.m := lt_of_le_of_ne C.topIdx_le hTm
  right; right
  have hA := C.sideVertex_sub_top_ne hP (k := C.topIdx + 1) (by omega) (by omega)
  have hB := C.sideVertex_sub_top_ne hP (k := C.topIdx - 1) (by omega) (by omega)
  have hns : sideNonSpike (C.vertex (C.topIdx + 1) - C.top) (C.vertex (C.topIdx - 1) - C.top) :=
    (C.sideChain_nonSpike hP (Nat.pos_of_ne_zero hT0) hm).1
  grind [sideCcw_or, sideUp_not_ray, sideIdx_nbrs_false, sideTour, sideIdx_nbrs_true]

/-! ### Every chord endpoint is attached to the corrected walk -/

omit C in
/-- A segment leaving a point of a segment `[v, w]` along the line of `[v, w]` (forwards when
the point is `v`) starts inside `[v, w]`. -/
theorem side_overlap (hvw : v ≠ w) (hs0 : 0 ≤ s₀) (hs1 : s₀ < 1)
    (he : e = lerp v w s₀) (hee : e' ≠ e) (hc : sideCross (w - v) (e' - e) = 0)
    (hd : s₀ = 0 → 0 ≤ sideDot (w - v) (e' - e)) :
    ∃ s ∈ Ioo 0 1, lerp e e' s ∈ Chazelle.segment v w := by
  have hAA := sideDot_self_pos (sub_ne_zero_of_ne' hvw.symm)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = sideDot (w - v) (e' - e) / sideDot (w - v) (w - v) := by grind
  have hX1 : e'.1 - e.1 = μ * (w.1 - v.1) := by
    have key : sideDot (w - v) (w - v) * (e'.1 - e.1) =
        sideDot (w - v) (e' - e) * (w.1 - v.1) - sideCross (w - v) (e' - e) * (w.2 - v.2) := by
      unfold sideDot sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    grind
  have hX2 : e'.2 - e.2 = μ * (w.2 - v.2) := by
    have key : sideDot (w - v) (w - v) * (e'.2 - e.2) =
        sideDot (w - v) (e' - e) * (w.2 - v.2) + sideCross (w - v) (e' - e) * (w.1 - v.1) := by
      unfold sideDot sideCross; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    grind
  obtain ⟨s⟩ : ∃ s ∈ Ioo 0 1, 0 ≤ s₀ + s * μ ∧ s₀ + s * μ ≤ 1 := by
    rcases lt_or_gt_of_ne (show μ ≠ 0 by
        grind) with hneg | hpos
    · have hpos' : 0 < min (1 / 2) (s₀ / -μ) := auto lt_min _ (div_pos (by
          rcases hs0.lt_or_eq with h | h
          · omega
          · exfalso
            have : 0 ≤ μ := by rw [hμ]; exact div_nonneg (hd h.symm) hAA.le
            linarith) (by linarith))
      refine ⟨min (1 / 2) (s₀ / -μ), ⟨hpos', auto lt_of_le_of_lt (min_le_left _ _)⟩,
        ?_, ?_⟩
      · have h2 : min (1 / 2) (s₀ / -μ) * -μ ≤ s₀ :=
          calc _ ≤ s₀ / -μ * -μ := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
            _ = s₀ := by grind
        linarith
      · nlinarith
    · have hpos' : 0 < min (1 / 2) ((1 - s₀) / μ) := auto lt_min _ (div_pos (by linarith) hpos)
      refine ⟨min (1 / 2) ((1 - s₀) / μ), ⟨hpos', auto lt_of_le_of_lt (min_le_left _ _)⟩,
        ?_, ?_⟩
      · nlinarith
      · have h2 : min (1 / 2) ((1 - s₀) / μ) * μ ≤ 1 - s₀ :=
          calc _ ≤ (1 - s₀) / μ * μ := mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
            _ = 1 - s₀ := div_mul_cancel₀ _ hpos.ne'
        linarith
  grind [segment]

/-- **A chord leaves a chain vertex off the closed rays of its chain edges.** -/
theorem sideRay_free (hP : C.P.Simple) (hjj : j' = j + 1 ∨ j' + 1 = j) (hj : j ≤ C.m)
    (hj' : j' ≤ C.m) (hee : e' ≠ C.vertex j)
    (hopen : ∀ s ∈ Ioo 0 1, lerp (C.vertex j) e' s ∈ C.dom) :
    ¬ (sideCross (C.vertex j' - C.vertex j) (e' - C.vertex j) = 0 ∧
      0 ≤ sideDot (C.vertex j' - C.vertex j) (e' - C.vertex j)) := by
  rintro ⟨hc, hd⟩
  obtain ⟨s, hs, hmem⟩ := auto side_overlap (by grind [sideVertex_succ_ne]) le_rfl zero_lt_one _ hee hc
    fun _ => hd
  obtain ⟨t, ht0, ht1, ht⟩ := hmem
  exact C.not_mem_set_of_mem_dom (hopen s hs) (by rw [ht]; exact auto C.sideLerp_mem_set)

section
variable (hU1 : U.1 = 0) (hU2 : 0 < U.2) (hX2 : X.2 = 0)
include hU1 hU2 hX2

omit C in
/-- The left sector of the walk at the top vertex coming down the slit and leaving along a chain
edge going down contains the direction east. -/
theorem sideCcw_east
    (hX1 : 0 < X.1) (hA2 : A.2 ≤ 0) (hA : A ≠ 0)
    (hray : ¬ (sideCross A X = 0 ∧ 0 ≤ sideDot A X)) : sideCcw A X U := by
  have hc1 : sideCross A U = A.1 * U.2 := by grind [sideCross]
  have hc2 : sideCross A X = -(A.2 * X.1) := by grind [sideCross]
  have hc3 : sideCross X U = X.1 * U.2 := by grind [sideCross]
  have hd1 : sideDot A U = A.2 * U.2 := by grind [sideDot]
  have hd2 : sideDot A X = A.1 * X.1 := by grind [sideDot]
  rw [hc2, hd2] at hray
  unfold sideCcw
  rw [hc1, hc2, hc3, hd1]
  rcases lt_trichotomy A.1 0 with h | h | h
  · right; left; exact ⟨by nlinarith, Or.inr (by positivity)⟩
  · have hA2' : A.2 < 0 := by
      grind
    right; right; left
    exact ⟨by grind, by nlinarith, by nlinarith⟩
  · have hA2' : A.2 < 0 := by
      rcases hA2.lt_or_eq with h' | h'
      · omega
      · exfalso; apply hray; rw [h']; exact ⟨by ring, by positivity⟩
    left; exact ⟨by positivity, by nlinarith, by positivity⟩

omit C in
/-- The left sector of the walk at the top vertex arriving along a chain edge from below and
going up the slit contains the direction west. -/
theorem sideCcw_west
    (hX1 : X.1 < 0) (hB2 : B.2 ≤ 0) (hB : B ≠ 0)
    (hray : ¬ (sideCross B X = 0 ∧ 0 ≤ sideDot B X)) : sideCcw U X B := by
  have hc1 : sideCross U B = -(U.2 * B.1) := by grind [sideCross]
  have hc2 : sideCross U X = -(U.2 * X.1) := by grind [sideCross]
  have hc3 : sideCross X B = X.1 * B.2 := by grind [sideCross]
  have hd1 : sideDot U B = U.2 * B.2 := by grind [sideDot]
  have hd2 : sideDot B X = B.1 * X.1 := by grind [sideDot]
  rw [show sideCross B X = -(B.2 * X.1) by grind [sideCross], hd2] at hray
  unfold sideCcw
  rw [hc1, hc2, hc3, hd1]
  rcases lt_trichotomy B.1 0 with h | h | h
  · have hB2' : B.2 < 0 := by
      rcases hB2.lt_or_eq with h' | h'
      · omega
      · exfalso; apply hray; rw [h']; exact ⟨by ring, by nlinarith⟩
    left; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hB2' : B.2 < 0 := by
      grind
    right; right; left
    exact ⟨by grind, by nlinarith, by nlinarith⟩
  · right_inl

end

omit C in
/-- A position whose open left sector contains `e'`, at the point `e`, attaches the segment
`[e, e']`. -/
theorem sideAttach_of_left (hp : p < W.n)
    (ht : 0 ≤ t) (ht1 : t < 1) (hpt : W.sidePt p t = e) (hl : sideLeft W p t e') :
    W.SideAttach (Chazelle.segment e e') p t := by
  refine ⟨hp, ht, ht1, hpt ▸ Geometry.left_mem_segment _ _, 1, one_pos, ?_⟩
  intro x hx hxe _
  obtain_s_3
  unfold sideLeft sideLeftOf at hl ⊢
  rw [hpt] at hl hxe ⊢
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    all_goals grind [segment]
  have e1 : lerp e e' s - e = s • (e' - e) := by
    apply point_ext <;> simp [lerp]
  grind [sideCcw_smul]

/-- Some position of the walk `W` at the point `e` has `e'` in its open left sector. -/
def SideSees (W : Polygon) (e e' : Point) : Prop :=
  ∃ p t, p < W.n ∧ 0 ≤ t ∧ t < 1 ∧ W.sidePt p t = e ∧ sideLeft W p t e'

/-- Every value of the double-tour index is visited by the tour. -/
theorem sideIdx_visit (β : Bool) (hj : j < 2 * C.m) :
    ∃ i, i < 2 * C.m ∧ C.sideIdx β i = sideE C.m j ∧ C.sideIdx β (i + 1) = sideE C.m (j + 1) ∧
      (i = 0 → sideE C.m j = C.topIdx) ∧
      (0 < i → C.sideIdx β (i - 1) = sideE C.m (if j = 0 then 2 * C.m - 1 else j - 1)) := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = C.sideS β % (2 * C.m) := by grind
  have hS := Nat.mod_lt (C.sideS β) C.two_m_pos
  rw [← hS'] at hS
  have hmod : ∀ i, i < 2 * C.m → (C.sideS β + i) % (2 * C.m) = (S' + i) % (2 * C.m) := by
    intro i hi
    rw [Nat.add_mod, ← hS', Nat.mod_eq_of_lt hi]
  obtain ⟨i, hi, hij⟩ : ∃ i, i < 2 * C.m ∧ (C.sideS β + i) % (2 * C.m) = j := by
    by_cases h : S' ≤ j
    · refine ⟨j - S', by omega, ?_⟩
      rwd [hmod, show S' + (j - S') = j by omega, Nat.mod_eq_of_lt hj]
    · refine ⟨j + 2 * C.m - S', by omega, ?_⟩
      rwd [hmod, show S' + (j + 2 * C.m - S') = j + 2 * C.m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  refine ⟨i, hi, by grind [sideIdx], by grind [sideIdx_succ], ?_, ?_⟩
  · grind [sideE_sideS]
  · intro hi0
    rw [sideIdx_eq]; congr 1
    have e := side_idx_succ C.two_m_pos (C.sideS β) (i - 1)
    rw [Nat.sub_add_cancel hi0, hij] at e
    have hr := Nat.mod_lt (C.sideS β + (i - 1)) C.two_m_pos
    generalize (C.sideS β + (i - 1)) % (2 * C.m) = r at e hr ⊢
    rcases lt_or_eq_of_le (show r + 1 ≤ 2 * C.m by omega) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at e; grind
    · rw [h1, Nat.mod_self] at e; grind

/-- At the top vertex: east is seen by the first position of the tour, west by the last. -/
theorem sideSees_top (hP : C.P.Simple) (β : Bool) (hee : C.top ≠ e')
    (hy : C.top.2 = e'.2) (hopen : ∀ s ∈ Ioo 0 1, lerp C.top e' s ∈ C.dom) :
    SideSees (C.sideWalk β) C.top e' := by
  have hm := C.one_le
  have hT := C.topIdx_le
  have hU1 : (C.slitTop - C.top).1 = 0 := by simp [slitTop]
  have hU2 : 0 < (C.slitTop - C.top).2 := by simp [slitTop]; linarith [C.top_snd_lt_radius]
  have hX2 : (e' - C.top).2 = 0 := by simp [hy]
  obtain ⟨-, -, hn1, hn2, -⟩ := C.sideTour_nbrs β
  rcases lt_or_gt_of_ne (show (e' - C.top).1 ≠ 0 by
      intro h; apply hee; exact point_ext (by simp at h; linarith) hy) with hlt | hgt
  · -- west: the last position of the tour
    refine ⟨2 * C.m + 6, 0, by grind [sideWalk_n], le_rfl, one_pos, ?_, ?_⟩
    · rw [sidePt_zero, C.sideWalk_vtx_tour β le_rfl, sideTour_two_m]
    · rw [C.sideLeft_tour_last β]
      unfold sideLeftOf
      have hB2 : (C.sideTour β (2 * C.m - 1) - C.top).2 ≤ 0 := by
        simp only [Prod.snd_sub, sideTour]
        linarith [C.vertex_snd_le_top (C.sideIdx_le β (2 * C.m - 1))]
      grind [top, sideIdx, sideTour, sideRay_free, sideTour_last_ne_top, sideCcw_west]
  · -- east: the first position of the tour
    refine ⟨0 + 6, 0, by grind [sideWalk_n], le_rfl, one_pos, ?_, ?_⟩
    · grind [Polygon.sidePt, sideTour_zero, sideWalk_vtx_tour]
    · rw [C.sideLeft_tour_first β]
      unfold sideLeftOf
      have hA2 : (C.sideTour β 1 - C.top).2 ≤ 0 := by
        simp only [Prod.snd_sub, sideTour]; linarith [C.vertex_snd_le_top (C.sideIdx_le β 1)]
      grind [top, sideIdx, sideCcw_east, sideTour, sideRay_free, sideTour_one_ne_top]

omit C in
/-- The full-turn sector at a spike contains every direction off the ray of the spike. -/
theorem sideCcw_spike (hA : A ≠ 0)
    (hray : ¬ (sideCross A X = 0 ∧ 0 ≤ sideDot A X)) : sideCcw A X A := by
  grind [sideDot_self_pos, sideCcw, sideCross]

section
variable (hP : C.P.Simple)
include hP

/-- At an inner chain vertex other than the top vertex: one of its two passages sees the
direction. -/
theorem sideSees_inner (β : Bool) (hj0 : 0 < j) (hjm : j < C.m)
    (hjT : j ≠ C.topIdx) (hee : C.vertex j ≠ e')
    (hopen : ∀ s ∈ Ioo 0 1, lerp (C.vertex j) e' s ∈ C.dom) :
    SideSees (C.sideWalk β) (C.vertex j) e' := by
  rcases sideCcw_or (sub_ne_zero_of_ne' (C.sideVertex_succ_ne hP j).symm) (sub_ne_zero_of_ne' (C.sideVertex_pred_ne hP hj0)) ((auto C.sideChain_nonSpike).1) (C.sideRay_free hP (Or.inl rfl) hjm.le hjm (Ne.symm hee) hopen) (C.sideRay_free hP (auto Or.inr) hjm.le (by omega)
      (Ne.symm hee) hopen) with h | h
  · -- the forwards passage
    obtain ⟨i, hi, h1⟩ := auto C.sideIdx_visit β (j := j)
    have k1 : C.sideIdx β i = j := by grind
    refine_i_3
    · rw [sidePt_zero, C.sideWalk_vtx_tour β hi.le]; unfold sideTour; rw [k1]
    · rw [C.sideLeft_tour_inner β (by grind) hi]
      unfold sideTour; rwa [k1, show C.sideIdx β (i + 1) = j + 1 by grind, show C.sideIdx β (i - 1) = j - 1 by grind]
  · -- the backwards passage
    obtain ⟨i, hi, h1⟩ := auto C.sideIdx_visit β (j := 2 * C.m - j)
    have k1 : C.sideIdx β i = j := by grind
    refine_i_3
    · rw [sidePt_zero, C.sideWalk_vtx_tour β hi.le]; unfold sideTour; rw [k1]
    · rw [C.sideLeft_tour_inner β (by grind) hi]
      unfold sideTour; rwa [k1, show C.sideIdx β (i + 1) = j - 1 by grind, show C.sideIdx β (i - 1) = j + 1 by grind]

/-- At an endpoint of the chain other than the top vertex: the turnaround sees every direction
off the chain edge. -/
theorem sideSees_end (β : Bool) (hj : j = 0 ∨ j = C.m)
    (hjT : j ≠ C.topIdx) (hee : C.vertex j ≠ e')
    (hopen : ∀ s ∈ Ioo 0 1, lerp (C.vertex j) e' s ∈ C.dom) :
    SideSees (C.sideWalk β) (C.vertex j) e' := by
  have hm := C.one_le
  obtain ⟨j', hj', hjj, hk2, hk3⟩ : ∃ j', j' ≤ C.m ∧ (j' = j + 1 ∨ j' + 1 = j) ∧
      (∀ i, sideE C.m (j + 1) = C.sideIdx β (i + 1) → C.sideIdx β (i + 1) = j') ∧
      (∀ i, sideE C.m (if j = 0 then 2 * C.m - 1 else j - 1) = C.sideIdx β (i - 1) →
        C.sideIdx β (i - 1) = j') := by
    rcases hj with rfl | rfl
    · refine ⟨1, hm, Or.inl rfl, by grind⟩ <;> grind <;> grind <;>
        split_ifs <;> omega
    · refine ⟨C.m - 1, by grind⟩ <;> grind <;>
        grind <;> split_ifs <;> omega
  obtain ⟨i, hi, h1, h2, h3, h4⟩ := auto C.sideIdx_visit β (j := j)
  have k1 : C.sideIdx β i = j := by grind
  have k2 := hk2 i h2.symm
  have k3 := hk3 i (auto h4).symm
  have hA := sub_ne_zero_of_ne' (show C.vertex j' ≠ C.vertex j by
    rcases hjj with rfl | rfl
    all_goals grind [sideVertex_succ_ne])
  have hX := C.sideRay_free hP hjj (by omega) hj' (Ne.symm hee) hopen
  refine_i_3
  all_goals grind [sideLeft_tour_inner, sideLeftOf, sideCcw_spike, sideTour, sideWalk_vtx_tour, sidePt_zero]

/-- A chain vertex sees every horizontal direction into the domain. -/
theorem sideSees_vertex (β : Bool) (hj : j ≤ C.m)
    (hee : C.vertex j ≠ e') (hy : (C.vertex j).2 = e'.2)
    (hopen : ∀ s ∈ Ioo 0 1, lerp (C.vertex j) e' s ∈ C.dom) :
    SideSees (C.sideWalk β) (C.vertex j) e' := by
  by_cases hjT : j = C.topIdx
  · subst hjT
    exact auto C.sideSees_top hP β
  grind [sideSees_inner, sideSees_end]

/-- A point inside a chain edge: one of the two passages along the edge sees the direction. -/
theorem sideSees_open (β : Bool) (hk : k < C.m)
    (hs : s₀ ∈ Ioo 0 1) (hee : lerp (C.vertex k) (C.vertex (k + 1)) s₀ ≠ e')
    (hopen : ∀ s ∈ Ioo 0 1, lerp (lerp (C.vertex k) (C.vertex (k + 1)) s₀) e' s ∈ C.dom) :
    SideSees (C.sideWalk β) (lerp (C.vertex k) (C.vertex (k + 1)) s₀) e' := by
  rcases lt_or_gt_of_ne (show det (C.vertex k) (C.vertex (k + 1)) e' ≠ 0 by
      intro h0
      obtain ⟨s, hs', t, ht0, ht1, ht⟩ := auto side_overlap (C.sideVertex_succ_ne hP k) hs.1.le hs.2 rfl (Ne.symm hee) (by
          have e : sideCross (C.vertex (k + 1) - C.vertex k)
              (e' - lerp (C.vertex k) (C.vertex (k + 1)) s₀) = det (C.vertex k) (C.vertex (k + 1)) e' := by
            unfold sideCross det; simp only [Prod.fst_sub, Prod.snd_sub, lerp_fst, lerp_snd]; ring
          grind)
      exact C.not_mem_set_of_mem_dom (hopen s hs') (by
          rw [ht]; exact auto C.sideLerp_mem_set (Or.inl rfl) hk.le)) with hneg | hpos
  · -- the backwards passage
    obtain ⟨i, hi, h1, h2, -⟩ := auto C.sideIdx_visit β (j := 2 * C.m - 1 - k)
    have hv : (C.sideWalk β).vtx (i + 6) = C.vertex (k + 1) := by
      grind [sideTour, sideWalk_vtx_tour]
    have hv' : (C.sideWalk β).vtx ((i + 6 + 1) % (C.sideWalk β).n) = C.vertex k := by
      grind [sideWalk_next_tour, sideTour, sideWalk_vtx_tour]
    have ht : 1 - s₀ ∈ Ioo 0 1 := by grind
    refine ⟨i + 6, 1 - s₀, by rw [sideWalk_n]; omega, ht.1.le, ht.2, ?_, ?_⟩
    · grind [Polygon.sidePt]
    · rw [sideLeft_edge (by grind) ht, hv, hv', Geometry.det_swap12]
      linarith
  · -- the forwards passage
    obtain ⟨i, hi, h1, h2, -⟩ := auto C.sideIdx_visit β (j := k)
    have hv : (C.sideWalk β).vtx (i + 6) = C.vertex k := by
      grind [sideTour, sideWalk_vtx_tour]
    have hv' : (C.sideWalk β).vtx ((i + 6 + 1) % (C.sideWalk β).n) = C.vertex (k + 1) := by
      grind [sideWalk_next_tour, sideTour, sideWalk_vtx_tour]
    refine ⟨i + 6, s₀, by rw [sideWalk_n]; omega, hs.1.le, hs.2, ?_, ?_⟩
    all_goals grind [sideLeft_edge, Polygon.sidePt]

end

/-- A point of an open vertical side of the box sees the horizontal direction into the box. -/
theorem sideSees_box (β : Bool)
    (hopen : ∀ s ∈ Ioo 0 1, lerp e e' s ∈ C.dom) (he1 : |e.1| = C.radius)
    (he2 : |e.2| < C.radius) : SideSees (C.sideWalk β) e e' := by
  have hR := C.radius_pos
  have hmid := (auto hopen (1 / 2)).1
  have hmid1 := abs_lt.1 hmid.1
  simp only [lerp_fst] at hmid1
  have he2' := abs_lt.1 he2
  have hn := C.sideWalk_n β
  rcases (abs_eq hR.le).1 he1 with h | h
  · -- the right side, going up
    have hp : (3 + 1) % (C.sideWalk β).n = 4 := by exact auto Nat.mod_eq_of_lt
    have ht : (e.2 + C.radius) / (2 * C.radius) ∈ Ioo 0 1 := by
      constructor
      · apply div_pos <;> linarith
      · rw_div_lt_one
    refine ⟨3, (e.2 + C.radius) / (2 * C.radius), by omega, ht.1.le, ht.2, ?_, ?_⟩
    · unfold Polygon.sidePt; rw [hp, sideWalk_vtx_three, sideWalk_vtx_four]
      grind
    · rw [sideLeft_edge (by grind [sideWalk_vtx_four, sideWalk_vtx_three]) ht, hp, sideWalk_vtx_three, sideWalk_vtx_four]
      unfold det; simp only
      nlinarith
  · -- the left side, going down
    have hp : (1 + 1) % (C.sideWalk β).n = 2 := by exact auto Nat.mod_eq_of_lt
    have ht : (C.radius - e.2) / (2 * C.radius) ∈ Ioo 0 1 := by
      constructor
      · apply div_pos <;> linarith
      · rw_div_lt_one
    refine ⟨1, (C.radius - e.2) / (2 * C.radius), by omega, ht.1.le, ht.2, ?_, ?_⟩
    · unfold Polygon.sidePt; grind [sideWalk_vtx_two, sideWalk_vtx_one, radius]
    · rw [sideLeft_edge (by grind [sideWalk_vtx_two, sideWalk_vtx_one]) ht, hp, sideWalk_vtx_one, sideWalk_vtx_two]
      unfold det; simp only
      nlinarith

/-- **Every endpoint of a chord is seen by some position of the corrected walk**: for a
horizontal segment `[e, e']` whose open part lies in the domain and whose endpoint `e` lies on
the chain or on an open vertical side of the box, some position of `C.sideWalk β` at `e` has `e'`
in its open left sector. -/
theorem sideSees_chordEnd (hP : C.P.Simple) (β : Bool) (hee : e ≠ e')
    (hy : e.2 = e'.2) (hopen : ∀ s ∈ Ioo 0 1, lerp e e' s ∈ C.dom)
    (he : e ∈ C.set ∨ (|e.1| = C.radius ∧ |e.2| < C.radius)) : SideSees (C.sideWalk β) e e' := by
  rcases he with he | ⟨he1⟩
  · obtain ⟨k, hk, hmem⟩ := he
    rw [C.chainEdge_eq] at hmem
    obtain ⟨s₀, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hmem
    grind [sideSees_vertex, sideSees_open]
  grind [sideSees_box]

/-! ### The winding number of the corrected walk -/

/-! ### The split walks of the corrected walk at a chord -/
