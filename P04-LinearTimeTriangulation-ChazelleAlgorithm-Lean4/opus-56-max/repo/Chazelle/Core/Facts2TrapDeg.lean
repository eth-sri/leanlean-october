module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Facts2Trap

/-!
# WP-B, part 2: degree `≤ 4` for a box with segment obstacles

`SegObs.deg_le_four`: in the setting of `Chazelle.Core.Facts2Trap` (open box minus finitely many
non-horizontal segments meeting only at vertices, vertices of distinct heights), every region of a
finite family `G` of horizontal chords of the domain that contains the vertex chords (`FullAt`)
has at most four chords of `G` touching it.

The proof follows `FullDegInt.deg_le_four` (the interior of a polygon), with the trapezoid of
`Facts2Trap` in place of the polygon's: a chord touching the region `U ⊆ T` lies at the top height
of `T`, at the bottom height, or crosses `T` (then it contains the whole slice of `T`); at most
one crossing chord lies above `U`, and if there is one no chord at the top height touches `U`; at
the top height at most two chords touch `U`, one on each side of the top vertex (two on the same
side are joined through the open top side, whose obstacle points are vertices, hence the top
vertex, by distinct heights).  Symmetrically below.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace SegObs

/-! ## Horizontal chords of an arbitrary domain -/

section Chords

variable {y a b s y₀ : ℝ} {z w z' w₀ : Point} {c c' : Set Point}

variable {D : Set Point}

/-- A horizontal chord of the domain `D`. -/
def HCD (D : Set Point) (c : Set Point) : Prop :=
  ∃ y a b, IsHChordIn D y a b ∧ c = hseg y a b

/-- A point of a chord in the domain is strictly inside it. -/
theorem open_of_mem (h : IsHChordIn D y a b) (hz : z ∈ hseg y a b)
    (hzD : z ∈ D) : a < z.1 ∧ z.1 < b := by
  obtain_hzy

/-- Two chords sharing a point of the domain are equal. -/
theorem eq_of_common (hc : HCD D c) (hc' : HCD D c') (hz : z ∈ c)
    (hz' : z ∈ c') (hzD : z ∈ D) : c = c' := by
  obtain_y_2
  · rfl
  · exact absurd (h1 ▸ hzD) h.left_not
  · exact absurd (h1 ▸ hzD) h.right_not

section
variable (h : IsHChordIn D y a b) (hz : z ∈ hseg y a b) (hzD : z ∈ D)
include h hz hzD

/-- A chord contains every point of its line joined to it inside the domain. -/
theorem mem_of_joined
    (hw : w.2 = y)
    (hj : ∀ s, min z.1 w.1 ≤ s → s ≤ max z.1 w.1 → ((s, y)) ∈ D) :
    w ∈ hseg y a b := by
  obtain ⟨hza⟩ := auto open_of_mem
  refine ⟨hw, ?_, ?_⟩
  · by_contra hwa
    push Not at hwa
    exact auto h.left_not
  · by_contra hwb
    push Not at hwb
    exact auto h.right_not

/-- The points of a chord between two of its domain points are in the domain. -/
theorem between_mem
    (hz' : z' ∈ hseg y a b) (hz'D : z' ∈ D)
    (h1 : z.1 ≤ s) (h2 : s ≤ z'.1) : ((s, y)) ∈ D :=
  h.open_mem s (by linarith [(open_of_mem h hz hzD).1]) (by linarith [(auto open_of_mem).2])

end

/-- The side of a chord point relative to a point off the domain, read off from the chord. -/
theorem side_iff (hc : HCD D c) (hw₀ : w₀ ∉ D)
    (hw₀y : w₀.2 = y₀) (hz : z ∈ c) (hzD : z ∈ D) (hzy : z.2 = y₀) :
    (∃ z' ∈ c, z' ∈ D ∧ z'.2 = y₀ ∧ z'.1 < w₀.1) ↔ z.1 < w₀.1 := by
  grind [hseg, HCD, between_mem]

end Chords

/-! ## Chords on a horizontal side of the trapezoid -/

variable {R : ℝ} {S : Set (Point × Point)}

namespace Trap

variable {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

/-- **Two chords touching the closed trapezoid at a side height `Y`** (whose obstacle points on
the open side are vertices), on the same side of the vertex `v` at that height, are equal. -/
theorem side_chords_eq (hS : Good R S) (h : Trap R S q sL sR y₁ y₂) {Y : ℝ} (hY1 : y₁ ≤ Y)
    (hY2 : Y ≤ y₂)
    (hvert : ∀ w ∈ obs S, w.2 = Y → xAt sL Y < w.1 → w.1 < xAt sR Y → IsVert S w)
    {v : Point} (hv : IsVert S v) (hvY : v.2 = Y)
    {c c' : Set Point} (hc : HCD (dom R S) c) (hc' : HCD (dom R S) c') {z z' : Point}
    (hz : z ∈ c) (hz' : z' ∈ c') (hzD : z ∈ dom R S) (hz'D : z' ∈ dom R S)
    (hzy : z.2 = Y) (hz'y : z'.2 = Y) (hzx : xAt sL Y ≤ z.1 ∧ z.1 ≤ xAt sR Y)
    (hz'x : xAt sL Y ≤ z'.1 ∧ z'.1 ≤ xAt sR Y) (hside : z.1 < v.1 ↔ z'.1 < v.1) : c = c' := by
  have_hvD
  have hYR := hzy ▸ (box_of_dom hzD).2
  have hLb := (abs_le.1 (abs_xAt_le hS h.hL (h.botL.trans hY1) (hY2.trans h.topL))).1
  have hRb := (abs_le.1 (abs_xAt_le hS h.hR (h.botR.trans hY1) (hY2.trans h.topR))).2
  -- strictness at a domain point
  have hstrict : ∀ w : Point, w ∈ dom R S → w.2 = Y → xAt sL Y ≤ w.1 → w.1 ≤ xAt sR Y →
      xAt sL Y < w.1 ∧ w.1 < xAt sR Y := by
    intro w hw hwy h1 h2
    refine ⟨lt_of_le_of_ne h1 fun e => hw.2 (h.memL hS (hwy ▸ hY1) (hwy ▸ hY2) ?_),
      lt_of_le_of_ne h2 fun e => hw.2 (h.memR hS (hwy ▸ hY1) (hwy ▸ hY2) ?_)⟩
    all_goals grind
  have key : ∀ {c c' : Set Point} {z z' : Point}, HCD (dom R S) c → HCD (dom R S) c' → z ∈ c →
      z' ∈ c' → z ∈ dom R S → z' ∈ dom R S → z.2 = Y → z'.2 = Y →
      xAt sL Y ≤ z.1 ∧ z.1 ≤ xAt sR Y → xAt sL Y ≤ z'.1 ∧ z'.1 ≤ xAt sR Y → z.1 ≤ z'.1 →
      (z.1 < v.1 ↔ z'.1 < v.1) → c = c' := by
    intro c c' z z' hc hc' hz hz' hzD hz'D hzy hz'y hzx hz'x hle hside
    obtain ⟨y, a, b, hh, rfl⟩ := hc
    have hy : y = Y := by rw [← hzy, hz.1]
    have hs1 := hstrict z hzD hzy hzx.1 hzx.2
    have hs2 := hstrict z' hz'D hz'y hz'x.1 hz'x.2
    have hall : ∀ s : ℝ, z.1 ≤ s → s ≤ z'.1 → ((s, Y) : Point) ∈ dom R S := by
      intro s h1 h2
      refine ⟨⟨by grind, hYR⟩, fun hobs => ?_⟩
      have he := hS.distinct v _ hv (hvert _ hobs rfl (by linarith) (by linarith)) (hvY ▸ hYR) hvY
      grind
    exact eq_of_common ⟨y, a, b, hh, rfl⟩ hc' (auto mem_of_joined) hz' hz'D
  grind

/-- **At most two chords touch the closure of a set inside the closed trapezoid at a side
height `Y`** that carries a vertex `v` in the closed corridor. -/
theorem ncard_side_le_two (hS : Good R S) (h : Trap R S q sL sR y₁ y₂) {Y : ℝ} (hY1 : y₁ ≤ Y)
    (hY2 : Y ≤ y₂)
    (hvert : ∀ w ∈ obs S, w.2 = Y → xAt sL Y < w.1 → w.1 < xAt sR Y → IsVert S w)
    {v : Point} (hv : IsVert S v) (hvY : v.2 = Y) {E : Set (Set Point)}
    (hE : ∀ c ∈ E, HCD (dom R S) c ∧ ∃ z ∈ c, z ∈ dom R S ∧ z.2 = Y ∧
      xAt sL Y ≤ z.1 ∧ z.1 ≤ xAt sR Y) : E.ncard ≤ 2 := by
  classical
  have_hvD
  let f : Set Point → Bool := fun c => decide (∃ z ∈ c, z ∈ dom R S ∧ z.2 = Y ∧ z.1 < v.1)
  calc E.ncard ≤ Set.univ.ncard :=
        ncard_le_ncard_of_injOn f (by grind) (by
      intro c hc c' hc' hff
      obtain ⟨hcH, z, hz, hzD, hzy, hzx⟩ := hE c hc
      obtain ⟨hc'H, z', hz', hz'D, hz'y, hz'x⟩ := hE c' hc'
      have h1 := side_iff hcH hvD hvY hz hzD hzy
      have h2 := side_iff hc'H hvD hvY hz' hz'D hz'y
      exact h.side_chords_eq hS hY1 hY2 hvert hv hvY hcH hc'H hz hz' hzD hz'D hzy hz'y hzx hz'x (by
          grind))
    _ = 2 := by
      rw [ncard_univ, Nat.card_eq_fintype_card]; rfl

end Trap

/-! ## The degree bound -/

/-- **Degree `≤ 4`**: every region of a finite family of horizontal chords of the domain that
contains the vertex chords is touched by at most four of them. -/
theorem deg_le_four (hS : Good R S) {G : Set (Set Point)} (hG : ∀ c ∈ G, HCD (dom R S) c)
    (hGfin : G.Finite) (hfull : FullAt R S G) {U : Set Point}
    (hU : U ∈ regionsIn (dom R S) G) :
    {c | c ∈ G ∧ TouchesIn (dom R S) c U}.ncard ≤ 4 := by
  classical
  set D := dom R S with hD
  obtain ⟨q, hqf, rfl⟩ := hU
  obtain ⟨sL, sR, y₁, y₂, h⟩ := exists_trap hS hfull hqf.1 hqf.2
  set T := tr sL sR y₁ y₂ with hTdef
  set U := connectedComponentIn (freeIn D G) q with hUdef
  have hUT : U ⊆ T := auto h.region_subset
  have hTD : T ⊆ D := h.tr_subset_dom hS
  have_hqT
  have hmid : ∀ z ∈ D, z ∈ ctr sL sR y₁ y₂ → y₁ < z.2 → z.2 < y₂ → z ∈ T := by
    intro_z
    exact ⟨hz1, hz2, lt_of_le_of_ne h3 fun e => hzD.2 (h.memL hS h1 h2 e.symm),
      lt_of_le_of_ne h4 fun e => hzD.2 (auto h.memR)⟩
  -- a chord meeting `T` contains its whole slice
  have_hslice
  have_habove
  have_hclle
  have hE₁ : E₁.ncard ≤ 2 := by
    by_cases_hA
    · obtain_c₀_2
      calc E₁.ncard ≤ ({c₀} : Set (Set Point)).ncard := ncard_le_ncard hsub1 (finite_singleton _)
        _ ≤ 2 := by norm_num
    · push Not at hA
      obtain ⟨v, hv, hvy, -⟩ := h.top_vertex
      refine h.ncard_side_le_two hS h.y₁_lt_y₂.le le_rfl
        (fun w hw hwy h3 h4 => auto h.top_side_vert) hv hvy fun c hc => ?_
      obtain_z
  -- at most two chords below
  have hE₂ : E₂.ncard ≤ 2 := by
    by_cases_hA_2
    · obtain_c₀
      calc E₂.ncard ≤ ({c₀} : Set (Set Point)).ncard := ncard_le_ncard hsub1 (finite_singleton _)
        _ ≤ 2 := by norm_num
    · push Not at hA
      obtain ⟨v, hv, hvy, -⟩ := h.bot_vertex
      refine h.ncard_side_le_two hS le_rfl h.y₁_lt_y₂.le
        (fun w hw hwy h3 h4 => auto h.bot_side_vert) hv hvy fun c hc => ?_
      obtain_z_2
  calc {c | c ∈ G ∧ TouchesIn D c U}.ncard ≤ (E₁ ∪ E₂).ncard := ncard_le_ncard (by
      rintro_c_4
      · rcases h1.lt_or_eq with h1 | h1
        · rcases_lt_or_gt_of_ne
          · exact Or.inl ⟨hc, z, hz, hzD, hzU, by grind⟩
          · exact Or.inr ⟨hc, z, hz, hzD, hzU, by grind⟩
        · exact_inr
      · exact Or.inl ⟨hc, z, hz, hzD, hzU, Or.inl h2⟩) ((hGfin.subset fun c hc => hc.1).union (hGfin.subset fun c hc => hc.1))
    _ ≤ E₁.ncard + E₂.ncard := ncard_union_le _ _
    _ ≤ 4 := by omega
