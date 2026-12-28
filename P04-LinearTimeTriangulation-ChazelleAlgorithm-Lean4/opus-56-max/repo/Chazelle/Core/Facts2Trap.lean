module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsChain

/-!
# WP-B, part 2: trapezoids of a box with segment obstacles (towards `FullDegSpec`, chain half)

A generic setting that covers the chain model of `Chazelle.Chain` (box, chain edges, slit) and
depends on nothing else about it:

* an open box `box R` and a finite set `S` of closed **non-horizontal segments** `s = (u, v)`
  (`u.2 < v.2`) in the closed box, including the two vertical sides of the box;
* the domain `dom R S = box R \ ⋃ S`;
* hypotheses (`Good`): two distinct segments meet only at **vertices** (endpoints of segments),
  and two vertices strictly inside the box's height range have distinct heights;
* a finite family `G` of horizontal chords of the domain containing every **vertex chord**
  (`FullAt`: every domain point seen horizontally from a vertex lies on a chord of `G`).

For a point `q` of the domain off the chords, the horizontal segment of `q` ends on two walls
`sL`, `sR` (segments of `S`, hit in their open parts), and the corridor between the lines of the
walls is obstructed above `q` at the first height `y₂` where a wall ends or a vertex lies in the
closed corridor (`y₁` below).  `Trap` records this data (`exists_trap`), and:

* `Trap.walls_lt`: the walls do not cross strictly between the heights;
* `Trap.no_obs`: no obstacle point lies strictly inside the corridor (so the open trapezoid
  `tr` is in the domain, `Trap.tr_subset_dom`);
* `Trap.top_side_vert`, `Trap.top_side_full`: an obstacle point on the open top side is a vertex,
  and every domain point of the open top side lies on a chord of `G` (seen from the top vertex);
  the same at the bottom;
* `Trap.region_subset`: the region of `q` in the map `G` lies in the trapezoid.

The degree bound (`deg_le_four`) is in `Chazelle.Core.Facts2TrapDeg`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace SegObs

/-! ## The setting -/

variable {s : Point × Point} {p v w : Point} {y a b : ℝ} {G : Set (Set Point)}

/-- The abscissa at height `y` of the line of the segment `s` (lower end `s.1`, upper end
`s.2`). -/
noncomputable def xAt (s : Point × Point) (y : ℝ) : ℝ :=
  s.1.1 + (y - s.1.2) / (s.2.2 - s.1.2) * (s.2.1 - s.1.1)

/-- The closed segment of `s`. -/
def seg (s : Point × Point) : Set Point := Chazelle.segment s.1 s.2

/-- The obstacle: the union of the segments. -/
def obs (S : Set (Point × Point)) : Set Point := ⋃ s ∈ S, seg s

/-- The domain: the open box minus the obstacle. -/
def dom (R : ℝ) (S : Set (Point × Point)) : Set Point := box R \ obs S

/-- A vertex: an endpoint of a segment. -/
def IsVert (S : Set (Point × Point)) (v : Point) : Prop := ∃ s ∈ S, v = s.1 ∨ v = s.2

/-- **The hypotheses on the obstacle segments.** -/
structure Good (R : ℝ) (S : Set (Point × Point)) : Prop where
  fin : S.Finite
  up : ∀ s ∈ S, s.1.2 < s.2.2
  inbox : ∀ s ∈ S, ∀ p ∈ seg s, |p.1| ≤ R ∧ |p.2| ≤ R
  sideL : ((-R, -R), (-R, R)) ∈ S
  sideR : ((R, -R), (R, R)) ∈ S
  cross : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ p ∈ seg s, p ∈ seg s' → IsVert S p
  distinct : ∀ v w, IsVert S v → IsVert S w → |v.2| < R → v.2 = w.2 → v = w

/-- **The chord family contains the vertex chords**: a domain point seen horizontally from a
vertex (through the domain) lies on a chord of `G`. -/
def FullAt (R : ℝ) (S : Set (Point × Point)) (G : Set (Set Point)) : Prop :=
  ∀ v, IsVert S v → |v.2| < R → ∀ z ∈ dom R S, z.2 = v.2 →
    (∀ x, min v.1 z.1 < x → x < max v.1 z.1 → ((x, v.2)) ∈ dom R S) → z ∈ ⋃₀ G

variable {R : ℝ} {S : Set (Point × Point)}

/-! ## Segments -/

theorem mem_seg_iff (hs : s.1.2 < s.2.2) :
    p ∈ seg s ↔ s.1.2 ≤ p.2 ∧ p.2 ≤ s.2.2 ∧ p.1 = xAt s p.2 := by
  constructor
  · rintro_t
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    grind [xAt]
  · rintro_h1
    refine ⟨(p.2 - s.1.2) / (s.2.2 - s.1.2), div_nonneg (by linarith) (sub_pos.2 hs).le,
      (div_le_one (sub_pos.2 hs)).2 (by linarith), ?_⟩
    grind [xAt]

theorem xAt_lo (s : Point × Point) : xAt s s.1.2 = s.1.1 := by simp [xAt]

theorem xAt_hi (hs : s.1.2 < s.2.2) : xAt s s.2.2 = s.2.1 := by
  grind [xAt]

theorem continuous_xAt (s : Point × Point) : Continuous (xAt s) := by
  unfold xAt
  fun_prop

theorem lo_mem_seg (s : Point × Point) : s.1 ∈ seg s := Geometry.left_mem_segment _ _

theorem hi_mem_seg (s : Point × Point) : s.2 ∈ seg s := Geometry.right_mem_segment _ _

section
variable (hs : s.1.2 < s.2.2)
include hs

/-- The point of the line of `s` at a height of its range lies on `s`. -/
theorem pt_mem_seg (h1 : s.1.2 ≤ y)
    (h2 : y ≤ s.2.2) : ((xAt s y, y)) ∈ seg s :=
  auto (mem_seg_iff hs).2

/-- A point of `s` at its lowest height is its lower end. -/
theorem eq_lo (hp : p ∈ seg s)
    (h : p.2 = s.1.2) : p = s.1 := by
  grind [xAt, mem_seg_iff]

/-- A point of `s` at its highest height is its upper end. -/
theorem eq_hi (hp : p ∈ seg s)
    (h : p.2 = s.2.2) : p = s.2 := by
  grind [xAt, mem_seg_iff]

end

theorem seg_subset_obs (hs : s ∈ S) : seg s ⊆ obs S :=
  fun _ hp => mem_biUnion hs hp

theorem vert_mem_obs (hv : IsVert S v) : v ∈ obs S := by
  obtain ⟨s, hs, rfl | rfl⟩ := hv
  · exact seg_subset_obs hs (lo_mem_seg s)
  · exact seg_subset_obs hs (hi_mem_seg s)

theorem box_of_dom (hp : p ∈ dom R S) : |p.1| < R ∧ |p.2| < R := hp.1

section
variable (hS : Good R S)
include hS

theorem isOpen_dom : IsOpen (dom R S) := by
  refine (Chain.isOpen_box R).sdiff ?_
  refine hS.fin.isClosed_biUnion fun s _ => Geometry.isClosed_segment _ _

theorem finite_verts : {v | IsVert S v}.Finite := by
  refine ((hS.fin.image Prod.fst).union (hS.fin.image Prod.snd)).subset ?_
  grind [IsVert]

/-- A point of the line of a segment of `S` in its height range is within the closed box. -/
theorem abs_xAt_le (hs : s ∈ S) (h1 : s.1.2 ≤ y)
    (h2 : y ≤ s.2.2) : |xAt s y| ≤ R :=
  (hS.inbox s hs _ (pt_mem_seg (hS.up s hs) h1 h2)).1

/-- An obstacle point that is not a vertex lies in the open part of a segment. -/
theorem wall_of_obs (hp : p ∈ obs S) (hv : ¬ IsVert S p) :
    ∃ s ∈ S, s.1.2 < p.2 ∧ p.2 < s.2.2 ∧ p.1 = xAt s p.2 := by
  obtain_s_7
  have hsu := hS.up s hs
  obtain ⟨h1, h2, h3⟩ := (mem_seg_iff hsu).1 hps
  refine ⟨s, hs, lt_of_le_of_ne h1 fun e => hv ⟨s, hs, Or.inl (eq_lo hsu hps e.symm)⟩,
    lt_of_le_of_ne h2 fun e => hv ⟨s, hs, Or.inr (auto eq_hi)⟩, h3⟩

/-! ## Horizontal hits -/

/-- The first obstacle to the east of a domain point. -/
theorem exists_hit_east {q : Point} (hq : q ∈ dom R S) :
    ∃ b, q.1 < b ∧ ((b, q.2)) ∉ dom R S ∧
      ∀ x, q.1 ≤ x → x < b → ((x, q.2)) ∈ dom R S := by
  obtain ⟨s, hs, hin, hout⟩ := exists_first_exit (isOpen_dom hS) hq
    fun x hx => (abs_lt.1 (box_of_dom hx).1).2
  refine ⟨q.1 + s, by linarith, hout, fun x h1 h2 => ?_⟩
  simpa using (hin (x - q.1) ⟨by linarith, by linarith⟩)

/-- The first obstacle to the west of a domain point. -/
theorem exists_hit_west {q : Point} (hq : q ∈ dom R S) :
    ∃ a, a < q.1 ∧ ((a, q.2)) ∉ dom R S ∧
      ∀ x, a < x → x ≤ q.1 → ((x, q.2)) ∈ dom R S := by
  set D' := {p : Point | ((-p.1, p.2) : Point) ∈ dom R S} with hD'
  have hD'o : IsOpen D' := (isOpen_dom hS).preimage (by fun_prop)
  obtain_s_2
  simpa using this

/-- A hit point is on the obstacle. -/
theorem hit_mem_obs {q : Point} (hq : q ∈ dom R S)
    (hnot : ((a, q.2)) ∉ dom R S)
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2)) ∈ dom R S) :
    ((a, q.2)) ∈ obs S := by
  obtain ⟨hq1, hq2⟩ := box_of_dom hq
  by_cases hab : |a| < R
  · by_contra hobs
    exact hnot ⟨⟨hab, hq2⟩, hobs⟩
  · push Not at hab
    have hq1' := abs_lt.1 hq1
    have hq2' := abs_lt.1 hq2
    rcases le_abs'.1 hab with ha | ha
    · -- `a ≤ -R`: the hit is on the left side
      refine seg_subset_obs hS.sideL ((mem_seg_iff (by linarith)).2
        ⟨by linarith, by linarith, ?_⟩)
      simp [xAt, show a = -R by
          by_contra hne
          have hlt : a < -R := lt_of_le_of_ne ha hne
          have := box_of_dom (hin (-R) (by rwa [min_eq_left (by linarith)]) (by
            rw [max_eq_right (by linarith)]; linarith))
          grind]
    · refine seg_subset_obs hS.sideR ((mem_seg_iff (by linarith)).2
        ⟨by linarith, by linarith, ?_⟩)
      simp [xAt, show a = R by
          by_contra hne
          have hlt : R < a := by grind
          have := box_of_dom (hin R (by rw [min_eq_right (by linarith)]; linarith) (by
            rwa [max_eq_left (by linarith)]))
          grind]

end

/-- A hit point seen from a point off the chords is not a vertex. -/
theorem hit_not_vert (hfull : FullAt R S G) {q : Point}
    (hq : q ∈ dom R S) (hqG : q ∉ ⋃₀ G)
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2)) ∈ dom R S) :
    ¬ IsVert S ((a, q.2)) :=
  fun hv => hqG (hfull _ hv (box_of_dom hq).2 q hq rfl hin)

/-! ## The trapezoid data -/

/-- The trapezoid data of a point `q`: its walls `sL`, `sR` and the heights of the bottom and top
sides. -/
structure Trap (R : ℝ) (S : Set (Point × Point)) (q : Point) (sL sR : Point × Point)
    (y₁ y₂ : ℝ) : Prop where
  hL : sL ∈ S
  hR : sR ∈ S
  lt_q : xAt sL q.2 < q.1
  q_lt : q.1 < xAt sR q.2
  hseg : ∀ x, xAt sL q.2 < x → x < xAt sR q.2 → ((x, q.2) : Point) ∈ dom R S
  bot_lt : y₁ < q.2
  lt_top : q.2 < y₂
  botL : sL.1.2 ≤ y₁
  botR : sR.1.2 ≤ y₁
  topL : y₂ ≤ sL.2.2
  topR : y₂ ≤ sR.2.2
  no_vertex : ∀ v, IsVert S v → y₁ < v.2 → v.2 < y₂ → xAt sL v.2 ≤ v.1 → v.1 ≤ xAt sR v.2 →
    False
  top_vertex : ∃ v, IsVert S v ∧ v.2 = y₂ ∧
    (xAt sL y₂ ≤ xAt sR y₂ → xAt sL y₂ ≤ v.1 ∧ v.1 ≤ xAt sR y₂)
  bot_vertex : ∃ v, IsVert S v ∧ v.2 = y₁ ∧
    (xAt sL y₁ ≤ xAt sR y₁ → xAt sL y₁ ≤ v.1 ∧ v.1 ≤ xAt sR y₁)

/-- **Every domain point off the chords has trapezoid data.** -/
theorem exists_trap (hS : Good R S) (hfull : FullAt R S G) {q : Point}
    (hq : q ∈ dom R S) (hqG : q ∉ ⋃₀ G) : ∃ sL sR y₁ y₂, Trap R S q sL sR y₁ y₂ := by
  obtain ⟨a, ha, hanot, hain⟩ := exists_hit_west hS hq
  obtain ⟨b, hb, hbnot, hbin⟩ := exists_hit_east hS hq
  have_hina
  obtain ⟨sL, hsL, hL1⟩ := wall_of_obs hS (auto hit_mem_obs)
    (hit_not_vert hfull hq hqG hina)
  obtain ⟨sR, hsR, hR1⟩ := wall_of_obs hS (auto hit_mem_obs)
    (hit_not_vert hfull hq hqG hinb)
  have hnoq : ∀ v, IsVert S v → v.2 = q.2 → a ≤ v.1 → v.1 ≤ b → False := by
    grind [hit_not_vert]
  have hV := finite_verts hS
  have hup := hS.up sL hsL
  have hupR := hS.up sR hsR
  -- the top height
  set_C₂
  have_hC₂f
  have_hC₁f
  · intro v hv h1 h2 h3 h4
    rcases lt_trichotomy v.2 q.2 with hlt | heq | hgt
    all_goals grind
  · rcases hy₂C with ⟨v, hv, hvy, -, h3⟩ | h
    · grind
    · rcases h with rfl | rfl
      · exact_2
      · exact_2_2
  · rcases hy₁C with ⟨v, hv, hvy, -, h3⟩ | h
    · grind
    · rcases h with rfl | rfl
      · exact_1
      · exact_1_2

/-! ## The trapezoid -/

/-- The open trapezoid between the lines of `sL` and `sR` and the heights `y₁ < y₂`. -/
def tr (sL sR : Point × Point) (y₁ y₂ : ℝ) : Set Point :=
  {p | y₁ < p.2 ∧ p.2 < y₂ ∧ xAt sL p.2 < p.1 ∧ p.1 < xAt sR p.2}

/-- The closed trapezoid. -/
def ctr (sL sR : Point × Point) (y₁ y₂ : ℝ) : Set Point :=
  {p | y₁ ≤ p.2 ∧ p.2 ≤ y₂ ∧ xAt sL p.2 ≤ p.1 ∧ p.1 ≤ xAt sR p.2}

theorem isOpen_tr (sL sR : Point × Point) (y₁ y₂ : ℝ) : IsOpen (tr sL sR y₁ y₂) := by
  have : tr sL sR y₁ y₂ = {p : Point | y₁ < p.2} ∩ ({p : Point | p.2 < y₂} ∩
      ({p : Point | xAt sL p.2 < p.1} ∩ {p : Point | p.1 < xAt sR p.2})) := by
    ext p; simp [tr]
  exact (isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt continuous_snd continuous_const).inter ((isOpen_lt ((continuous_xAt sL).comp continuous_snd) continuous_fst).inter (isOpen_lt continuous_fst ((continuous_xAt sR).comp continuous_snd))))

theorem isClosed_ctr (sL sR : Point × Point) (y₁ y₂ : ℝ) : IsClosed (ctr sL sR y₁ y₂) := by
  have : ctr sL sR y₁ y₂ = {p : Point | y₁ ≤ p.2} ∩ ({p : Point | p.2 ≤ y₂} ∩
      ({p : Point | xAt sL p.2 ≤ p.1} ∩ {p : Point | p.1 ≤ xAt sR p.2})) := by
    ext p; simp [ctr]
  exact (isClosed_le continuous_const continuous_snd).inter ((isClosed_le continuous_snd continuous_const).inter ((isClosed_le ((continuous_xAt sL).comp continuous_snd) continuous_fst).inter (isClosed_le continuous_fst ((continuous_xAt sR).comp continuous_snd))))

theorem closure_tr_subset (sL sR : Point × Point) (y₁ y₂ : ℝ) :
    closure (tr sL sR y₁ y₂) ⊆ ctr sL sR y₁ y₂ :=
  closure_minimal (fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩)
    (isClosed_ctr sL sR y₁ y₂)

/-- The abscissa of the line of a segment is affine in the height. -/
theorem xAt_combo (s : Point × Point) (hab : a + b = 1) (y y' : ℝ) :
    xAt s (a * y + b * y') = a * xAt s y + b * xAt s y' := by
  grind [xAt]

/-- Strict inequalities are preserved by convex combinations. -/
theorem combo_lt_combo {a' b' s s' : ℝ} (h1 : a < a') (h2 : b < b') (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (h : s + s' = 1) : s * a + s' * b < s * a' + s' * b' := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · have : s' = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_le_mul_of_nonneg_left h2.le hs']

/-- The open trapezoid is convex. -/
theorem convex_tr (sL sR : Point × Point) (y₁ y₂ : ℝ) : Convex ℝ (tr sL sR y₁ y₂) := by
  intro_x_5
  refine_script_2
  · exact auto Jordan.combo_lt
  · exact auto Jordan.combo_gt
  · simp_add_snd
    grind [combo_lt_combo, xAt_combo]
  · simp_add_snd
    grind [combo_lt_combo, xAt_combo]

/-- A zero of a continuous function between a point where it is positive and one where it is
not. -/
theorem exists_zero_between {f : ℝ → ℝ} (hf : Continuous f) (ha : 0 < f a)
    (hb : f b ≤ 0) : ∃ c, f c = 0 ∧ min a b ≤ c ∧ c ≤ max a b ∧ c ≠ a := by
  rcases le_total a b with hab | hab
  · obtain ⟨c⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb, ha.le⟩
    grind
  · obtain ⟨c⟩ := intermediate_value_Icc hab hf.continuousOn ⟨hb, ha.le⟩
    grind

/-- Clamping a height into the range of a segment containing another height. -/
theorem exists_clamp {lo hi p q : ℝ} (hp1 : lo ≤ p) (hp2 : p ≤ hi) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧ min p q ≤ y ∧ y ≤ max p q ∧ (y = q ∨ y = lo ∨ y = hi) := by
  grind

namespace Trap

variable {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

section
variable (h : Trap R S q sL sR y₁ y₂)
include h

theorem q_mem : q ∈ tr sL sR y₁ y₂ :=
  ⟨h.bot_lt, h.lt_top, h.lt_q, h.q_lt⟩

theorem y₁_lt_y₂ : y₁ < y₂ := h.bot_lt.trans h.lt_top

end

section
variable (hS : Good R S) (h : Trap R S q sL sR y₁ y₂)
include hS h

/-- A point on the left wall line at a height of the trapezoid is an obstacle point. -/
theorem memL (h1 : y₁ ≤ p.2)
    (h2 : p.2 ≤ y₂) (hx : p.1 = xAt sL p.2) : p ∈ obs S :=
  seg_subset_obs h.hL ((mem_seg_iff (hS.up sL h.hL)).2 ⟨h.botL.trans h1, h2.trans h.topL, hx⟩)

/-- A point on the right wall line at a height of the trapezoid is an obstacle point. -/
theorem memR (h1 : y₁ ≤ p.2)
    (h2 : p.2 ≤ y₂) (hx : p.1 = xAt sR p.2) : p ∈ obs S :=
  seg_subset_obs h.hR ((mem_seg_iff (hS.up sR h.hR)).2 ⟨h.botR.trans h1, h2.trans h.topR, hx⟩)

/-- **The walls do not cross** strictly between the heights. -/
theorem walls_lt (h1 : y₁ < y)
    (h2 : y < y₂) : xAt sL y < xAt sR y := by
  by_contra hle
  push Not at hle
  obtain ⟨c, hc, hc1, hc2, -⟩ := auto exists_zero_between (f := fun y => xAt sR y - xAt sL y)
    ((continuous_xAt sR).sub (continuous_xAt sL)) (a := q.2) (b := y)
    (by grind [lt_q, q_lt])
  have hc1' : y₁ < c := lt_of_lt_of_le (lt_min h.bot_lt h1) hc1
  have hc2' : c < y₂ := lt_of_le_of_lt hc2 (max_lt h.lt_top h2)
  exact auto h.no_vertex _ (hS.cross sL h.hL sR h.hR (by
      intro e; rw [e] at h; exact lt_irrefl _ (h.lt_q.trans h.q_lt)) _ (pt_mem_seg (hS.up sL h.hL) (h.botL.trans hc1'.le) (hc2'.le.trans h.topL)) (by
      rw [show xAt sL c = xAt sR c by linarith]
      exact pt_mem_seg (hS.up sR h.hR) (h.botR.trans hc1'.le) (hc2'.le.trans h.topR)))

/-- **No obstacle point strictly inside the corridor.** -/
theorem no_obs (hp : p ∈ obs S)
    (h1 : y₁ < p.2) (h2 : p.2 < y₂) (h3 : xAt sL p.2 < p.1) (h4 : p.1 < xAt sR p.2) : False := by
  obtain_s_7
  have hsu := hS.up s hs
  obtain_hp1
  have hp' := auto pt_mem_seg
  by_cases hin : xAt sL y' < xAt s y' ∧ xAt s y' < xAt sR y'
  · rcases hcases with he | he | he
    · have := h.hseg (xAt s y') (he ▸ hin.1) (he ▸ hin.2)
      rw [← he] at this
      exact this.2 (seg_subset_obs hs hp')
    · exact h.no_vertex _ ⟨s, hs, Or.inl (auto eq_lo)⟩ hy'in1 hy'in2 hin.1.le hin.2.le
    · exact h.no_vertex _ ⟨s, hs, Or.inr (auto eq_hi)⟩ hy'in1 hy'in2 hin.1.le hin.2.le
  · rw [not_and_or, not_lt, not_lt] at hin
    rcases hin with hle | hge
    · obtain ⟨c, hc, hc1, hc2, -⟩ := auto exists_zero_between (f := fun y => xAt s y - xAt sL y)
        ((continuous_xAt s).sub (continuous_xAt sL)) (a := p.2) (b := y')
      have_hc1
      exact h.no_vertex _ (auto hS.cross s hs sL h.hL _ _ (by
          grind [pt_mem_seg]) (pt_mem_seg (hS.up sL h.hL) (h.botL.trans hc1'.le) (hc2'.le.trans h.topL))) hc1' hc2' le_rfl
        (auto h.walls_lt).le
    · obtain ⟨c, hc, hc1, hc2, -⟩ := auto exists_zero_between (f := fun y => xAt sR y - xAt s y)
        ((continuous_xAt sR).sub (continuous_xAt s)) (a := p.2) (b := y')
      have_hc1
      exact h.no_vertex _ (auto hS.cross s hs sR h.hR _ _ (by
          grind [pt_mem_seg]) (pt_mem_seg (hS.up sR h.hR) (h.botR.trans hc1'.le) (hc2'.le.trans h.topR))) hc1' hc2'
        (auto h.walls_lt).le le_rfl

/-- The trapezoid lies in the domain. -/
theorem tr_subset_dom :
    tr sL sR y₁ y₂ ⊆ dom R S := by
  rintro_p_2
  have hL := (abs_le.1 (abs_xAt_le hS h.hL (h.botL.trans h1.le) (h2.le.trans h.topL))).1
  have hR := (abs_le.1 (abs_xAt_le hS h.hR (h.botR.trans h1.le) (h2.le.trans h.topR))).2
  have hbL := h.botL
  have htL := h.topL
  refine ⟨⟨by grind, by grind⟩,
    fun hp => auto h.no_obs⟩

/-- **An obstacle point on the open top side is a vertex.** -/
theorem top_side_vert
    (hw : w ∈ obs S) (hwy : w.2 = y₂) (h3 : xAt sL y₂ < w.1) (h4 : w.1 < xAt sR y₂) :
    IsVert S w := by
  by_contra hv
  obtain ⟨s, hs, hs1, hs2, hsx⟩ := auto wall_of_obs
  rw [hwy] at hs1 hs2 hsx
  have hev : ∀ᶠ y in 𝓝 y₂, xAt sL y < xAt s y ∧ xAt s y < xAt sR y :=
    ((continuous_xAt sL).continuousAt.eventually_lt (continuous_xAt s).continuousAt
      (by grind)).and
    (auto (continuous_xAt s).continuousAt.eventually_lt (continuous_xAt sR).continuousAt)
  have e1 : ∀ᶠ y in 𝓝[<] y₂, y ∈ Ioo (max y₁ s.1.2) y₂ := Ioo_mem_nhdsLT (max_lt h.y₁_lt_y₂ hs1)
  obtain_y
  exact auto h.no_obs hS (seg_subset_obs hs (pt_mem_seg (hS.up s hs) (le_of_max_le_right hy1.le)
    (hy2.le.trans hs2.le)))

/-- **An obstacle point on the open bottom side is a vertex.** -/
theorem bot_side_vert
    (hw : w ∈ obs S) (hwy : w.2 = y₁) (h3 : xAt sL y₁ < w.1) (h4 : w.1 < xAt sR y₁) :
    IsVert S w := by
  by_contra hv
  obtain ⟨s, hs, hs1, hs2, hsx⟩ := auto wall_of_obs
  rw [hwy] at hs1 hs2 hsx
  have hev : ∀ᶠ y in 𝓝 y₁, xAt sL y < xAt s y ∧ xAt s y < xAt sR y :=
    ((continuous_xAt sL).continuousAt.eventually_lt (continuous_xAt s).continuousAt
      (by grind)).and
    (auto (continuous_xAt s).continuousAt.eventually_lt (continuous_xAt sR).continuousAt)
  have e1 : ∀ᶠ y in 𝓝[>] y₁, y ∈ Ioo y₁ (min y₂ s.2.2) := Ioo_mem_nhdsGT (lt_min h.y₁_lt_y₂ hs2)
  obtain_y
  exact auto h.no_obs hS (seg_subset_obs hs (auto pt_mem_seg (hS.up s hs) (hs1.le.trans hy1.le)))

/-- **A domain point of the open top side lies on a chord of `G`**: it is seen horizontally from
the top vertex. -/
theorem top_side_full
    (hfull : FullAt R S G) (hp : p ∈ dom R S) (hpy : p.2 = y₂)
    (h3 : xAt sL y₂ < p.1) (h4 : p.1 < xAt sR y₂) : p ∈ ⋃₀ G := by
  obtain ⟨v, hv, hvy, hvx⟩ := h.top_vertex
  have hy2R := hpy ▸ (box_of_dom hp).2
  have hLb := (abs_le.1 (abs_xAt_le hS h.hL (h.botL.trans h.y₁_lt_y₂.le) h.topL)).1
  have hRb := (abs_le.1 (abs_xAt_le hS h.hR (h.botR.trans h.y₁_lt_y₂.le) h.topR)).2
  refine hfull v hv (hvy ▸ hy2R) p hp (hpy.trans hvy.symm) fun x hx1 hx2 => ?_
  rw [hvy]
  refine ⟨⟨by grind, hy2R⟩, fun hobs => ?_⟩
  have hw := auto h.top_side_vert hS hobs rfl
  grind [Good.distinct]

/-- **A domain point of the open bottom side lies on a chord of `G`.** -/
theorem bot_side_full
    (hfull : FullAt R S G) (hp : p ∈ dom R S) (hpy : p.2 = y₁)
    (h3 : xAt sL y₁ < p.1) (h4 : p.1 < xAt sR y₁) : p ∈ ⋃₀ G := by
  obtain ⟨v, hv, hvy, hvx⟩ := h.bot_vertex
  have hy1R := hpy ▸ (box_of_dom hp).2
  have hLb := (abs_le.1 (abs_xAt_le hS h.hL h.botL (h.y₁_lt_y₂.le.trans h.topL))).1
  have hRb := (abs_le.1 (abs_xAt_le hS h.hR h.botR (h.y₁_lt_y₂.le.trans h.topR))).2
  refine hfull v hv (hvy ▸ hy1R) p hp (hpy.trans hvy.symm) fun x hx1 hx2 => ?_
  rw [hvy]
  refine ⟨⟨by grind, hy1R⟩, fun hobs => ?_⟩
  have hw := auto h.bot_side_vert hS hobs rfl
  grind [Good.distinct]

/-- **The region of `q` lies in its trapezoid.** -/
theorem region_subset
    (hfull : FullAt R S G) (hq : q ∈ freeIn (dom R S) G) :
    connectedComponentIn (freeIn (dom R S) G) q ⊆ tr sL sR y₁ y₂ := by
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_tr _ _ _ _)
    ⟨q, mem_connectedComponentIn hq, h.q_mem⟩ ?_
  rintro p ⟨hpc, hpU⟩
  have hpf := connectedComponentIn_subset _ _ hpU
  obtain ⟨hp1, hp2, hp3, hp4⟩ := closure_tr_subset _ _ _ _ hpc
  have hpD := hpf.1
  have hpG := hpf.2
  have hx3 : xAt sL p.2 < p.1 := lt_of_le_of_ne hp3 fun e => hpD.2 (h.memL hS hp1 hp2 e.symm)
  have hx4 : p.1 < xAt sR p.2 := lt_of_le_of_ne hp4 fun e => hpD.2 (auto h.memR)
  refine ⟨lt_of_le_of_ne hp1 fun e => ?_, lt_of_le_of_ne hp2 fun e => ?_, hx3, hx4⟩
  all_goals grind [bot_side_full, top_side_full]
