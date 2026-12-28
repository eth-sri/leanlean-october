module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDegTrap

/-!
# Degree bound on host curves, part 3: the horizontal sides of the trapezoid

At a side height `Y` of the trapezoid whose open side carries only vertices and points of
horizontal segments as obstacle points (`SideOK`):

* `Trap.vert_between`: between two domain points of the open side that are not joined through
  the domain lies a vertex;
* `Trap.side_full`: a domain point of the open side lies on a chord of `G` (seen from the first
  vertex towards a vertex of the closed side);
* `Trap.ncard_sideH`: at most `t + 1` chords of the domain touch the closed side (distinct chords
  are separated by vertices, at most `t` at that height);
* `Trap.region_subsetH`: the region of `q` lies in its trapezoid.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace SegObs.Trap

open HSegObs

variable {s : Point × Point} {w z z' v p : Point} {Y s₀ : ℝ} {G E : Set (Set Point)}

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}
variable {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

/-- The obstacle points of the open side at height `Y` are vertices or points of horizontal
segments. -/
def SideOK (S : Set (Point × Point)) (sL sR : Point × Point) (Y : ℝ) : Prop :=
  ∀ w ∈ obs S, w.2 = Y → xAt sL Y < w.1 → w.1 < xAt sR Y →
    IsVert S w ∨ ∃ s ∈ S, s.1.2 = s.2.2 ∧ w ∈ seg s

section
variable (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂)
include hS h

theorem sideOK_top : SideOK S sL sR y₂ :=
  fun _ hw hwy h3 h4 => h.top_sideH hS hw hwy h3 h4

theorem sideOK_bot : SideOK S sL sR y₁ :=
  fun _ hw hwy h3 h4 => h.bot_sideH hS hw hwy h3 h4

end

section
variable (hs : s ∈ S) (hf : s.1.2 = s.2.2) (hws : w ∈ seg s) (hz : z ∉ obs S) (hzy : z.2 = w.2)
include hs hf hws hz hzy

/-- The lower end of a horizontal segment containing a point of the line of a domain point, on
the side away from it, is a vertex between them. -/
theorem flat_vertex
    (hzw : z.1 < w.1) :
    ∃ v, IsVert S v ∧ v.2 = w.2 ∧ z.1 < v.1 ∧ v.1 ≤ w.1 := by
  obtain ⟨hy⟩ := (mem_seg_flat hf).1 hws
  have hzmin : z.1 < min s.1.1 s.2.1 := by
    by_contra hc
    push Not at hc
    exact hz (seg_subset_obs hs (auto (mem_seg_flat hf).2))
  grind [IsVert]

/-- The mirror image of `flat_vertex`. -/
theorem flat_vertex'
    (hzw : w.1 < z.1) :
    ∃ v, IsVert S v ∧ v.2 = w.2 ∧ w.1 ≤ v.1 ∧ v.1 < z.1 := by
  obtain ⟨hy⟩ := (mem_seg_flat hf).1 hws
  have hzmax : max s.1.1 s.2.1 < z.1 := by
    by_contra hc
    push Not at hc
    exact hz (seg_subset_obs hs (auto (mem_seg_flat hf).2))
  grind [IsVert]

end

/-- **A vertex between two domain points of the open side** separated by an obstacle point. -/
theorem vert_between (_hS : GoodH R S t) (hside : SideOK S sL sR Y)
    (hz : z ∈ dom R S) (hz' : z' ∈ dom R S) (hzy : z.2 = Y)
    (hzL : xAt sL Y < z.1) (hz'R : z'.1 < xAt sR Y) (hs : z.1 < s₀) (hs' : s₀ < z'.1)
    (hnot : ((s₀, Y)) ∉ dom R S) :
    ∃ v, IsVert S v ∧ v.2 = Y ∧ z.1 < v.1 ∧ v.1 < z'.1 := by
  have hb1 := abs_lt.1 (box_of_dom hz).1
  have hb2 := abs_lt.1 (box_of_dom hz').1
  rcases auto hside _ (by
      by_contra hc
      exact hnot ⟨⟨by grind, hzy ▸ (box_of_dom hz).2⟩, hc⟩) rfl with hv | ⟨s, hs1, hf, hws⟩
  · grind
  · obtain ⟨v⟩ := flat_vertex hs1 hf hws hz.2 hzy hs
    grind

section
variable (hS : GoodH R S t)
include hS

/-- **A domain point of the open side lies on a chord**, given a vertex of the closed side. -/
theorem side_full (_h : Trap R S q sL sR y₁ y₂)
    (hfull : FullAt R S G) (_hY1 : y₁ ≤ Y) (_hY2 : Y ≤ y₂) (hside : SideOK S sL sR Y)
 (hv : IsVert S v) (hvY : v.2 = Y) (hvL : xAt sL Y ≤ v.1) (hvR : v.1 ≤ xAt sR Y)
 (hp : p ∈ dom R S) (hpy : p.2 = Y) (h3 : xAt sL Y < p.1)
    (h4 : p.1 < xAt sR Y) : p ∈ ⋃₀ G := by
  have_hvD
  have hYR := hpy ▸ (box_of_dom hp).2
  rcases lt_or_gt_of_ne (show p.1 ≠ v.1 by grind) with hlt | hgt
  · obtain ⟨b, hb, hbnot, hbin⟩ := exists_hit_eastH hS hp
    have hinb : ∀ x, min b p.1 < x → x < max b p.1 → ((x, p.2) : Point) ∈ dom R S := by
      grind
    exact auto hfull _ (show IsVert S ((b, p.2) : Point) by
        rcases lt_or_eq_of_le (show b ≤ xAt sR Y from (show b ≤ v.1 by
            grind).trans hvR) with hbR | hbR
        · rcases auto hside _ (auto hit_mem_obsH) with hv' | ⟨s, hs1, hf, hws⟩
          · omega
          · obtain ⟨u, hu, huy, hu1, hu2⟩ := flat_vertex hs1 hf hws hp.2 rfl hb
            rcases hu2.lt_or_eq with hu2 | hu2
            · exfalso
              have := hbin u.1 hu1.le hu2
              rw [show ((u.1, p.2) : Point) = u from point_ext rfl huy.symm] at this
              exact this.2 (vert_mem_obs hu)
            grind
        grind) _ p hp rfl
  · obtain ⟨a, ha, hanot, hain⟩ := exists_hit_westH hS hp
    have hina : ∀ x, min a p.1 < x → x < max a p.1 → ((x, p.2) : Point) ∈ dom R S := by
      grind
    exact auto hfull _ (show IsVert S ((a, p.2) : Point) by
        rcases lt_or_eq_of_le (show xAt sL Y ≤ a from auto hvL.trans) with haL | haL
        · rcases auto hside _ (auto hit_mem_obsH) with hv' | ⟨s, hs1, hf, hws⟩
          · omega
          · obtain ⟨u, hu, huy, hu1, hu2⟩ := flat_vertex' hs1 hf hws hp.2 rfl ha
            rcases hu1.lt_or_eq with hu1 | hu1
            · exfalso
              have := hain u.1 hu1 hu2.le
              rw [show ((u.1, p.2) : Point) = u from point_ext rfl huy.symm] at this
              exact this.2 (vert_mem_obs hu)
            grind
        grind) _ p hp rfl

/-- **The region of `q` lies in its trapezoid.** -/
theorem region_subsetH (h : Trap R S q sL sR y₁ y₂)
    (hfull : FullAt R S G) (hq : q ∈ freeIn (dom R S) G) :
    connectedComponentIn (freeIn (dom R S) G) q ⊆ tr sL sR y₁ y₂ := by
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_tr _ _ _ _)
    ⟨q, mem_connectedComponentIn hq, h.q_mem⟩ ?_
  rintro p ⟨hpc, hpU⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := closure_tr_subset _ _ _ _ hpc
  have hpD := (connectedComponentIn_subset _ _ hpU).1
  have hpG := (connectedComponentIn_subset _ _ hpU).2
  have hx3 : xAt sL p.2 < p.1 := lt_of_le_of_ne hp3 fun e => hpD.2 (h.memLH hp1 hp2 e.symm)
  have hx4 : p.1 < xAt sR p.2 := lt_of_le_of_ne hp4 fun e => hpD.2 (auto h.memRH)
  refine ⟨lt_of_le_of_ne hp1 fun e => ?_, lt_of_le_of_ne hp2 fun e => ?_, hx3, hx4⟩
  · obtain ⟨v⟩ := h.bot_vertex
    grind [side_full, sideOK_bot]
  · obtain ⟨v⟩ := h.top_vertex
    grind [side_full, sideOK_top]

/-- **At most `t + 1` chords touch the closed side at height `Y`.** -/
theorem ncard_sideH (h : Trap R S q sL sR y₁ y₂) (hY1 : y₁ ≤ Y)
    (hY2 : Y ≤ y₂) (hside : SideOK S sL sR Y)
    (hE : ∀ c ∈ E, HCD (dom R S) c ∧ ∃ z ∈ c, z ∈ dom R S ∧ z.2 = Y ∧
      xAt sL Y ≤ z.1 ∧ z.1 ≤ xAt sR Y) : E.ncard ≤ t + 1 := by
  classical
  by_cases hne : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, ncard_empty]; omega
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨-, z₀, -, hz₀D, hz₀y, -⟩ := hE c₀ hc₀
  have hstrict : ∀ w : Point, w ∈ dom R S → w.2 = Y → xAt sL Y ≤ w.1 → w.1 ≤ xAt sR Y →
      xAt sL Y < w.1 ∧ w.1 < xAt sR Y := by
    intro w hw hwy h1 h2
    refine ⟨lt_of_le_of_ne h1 fun e => hw.2 (h.memLH (hwy ▸ hY1) (hwy ▸ hY2) ?_),
      lt_of_le_of_ne h2 fun e => hw.2 (h.memRH (hwy ▸ hY1) (hwy ▸ hY2) ?_)⟩
    all_goals grind
  -- the chosen point of each chord
  let zc : Set Point → Point := fun c =>
    if hc : c ∈ E then Classical.choose (hE c hc).2 else (0, 0)
  have hzc : ∀ c ∈ E, zc c ∈ c ∧ zc c ∈ dom R S ∧ (zc c).2 = Y ∧
      xAt sL Y ≤ (zc c).1 ∧ (zc c).1 ≤ xAt sR Y := by grind
  set V := {v | IsVert S v ∧ v.2 = Y} with hV
  have hVf : V.Finite := auto (finite_vertsH hS).subset
  let g : Set Point → ℕ := fun c => {v | v ∈ V ∧ v.1 < (zc c).1}.ncard
  have hlt : ∀ c ∈ E, ∀ c' ∈ E, c ≠ c' → (zc c).1 < (zc c').1 → g c < g c' := by
    intro c hc c' hc' hcc' hlt
    obtain ⟨hz, hzD, hzy, hzx⟩ := hzc c hc
    obtain ⟨hz', hz'D, hz'y, hz'x⟩ := hzc c' hc'
    obtain ⟨y, a, b, hh, hceq⟩ := (hE c hc).1
    have hzc1 : zc c ∈ Visibility.hseg y a b := hceq ▸ hz
    have hy : y = Y := by rw [← hzy, hzc1.1]
    by_cases hall : ∀ s : ℝ, (zc c).1 ≤ s → s ≤ (zc c').1 → ((s, Y) : Point) ∈ dom R S
    · exfalso
      exact hcc' (auto eq_of_common _ _ (hceq ▸ (auto mem_of_joined)) hz' hz'D)
    · push Not at hall
      obtain ⟨s₀, h1, h2, hnot⟩ := hall
      obtain ⟨v, hv, hvy, hv1, hv2⟩ := auto vert_between hS hside hzD hz'D hzy (hstrict _ hzD hzy hzx.1 hzx.2).1 (hstrict _ hz'D hz'y hz'x.1 hz'x.2).2 _ _
        hnot
      have hsub : {v | v ∈ V ∧ v.1 < (zc c).1} ⊆ {v | v ∈ V ∧ v.1 < (zc c').1} :=
        fun w hw => by grind
      have hvin : v ∈ {v | v ∈ V ∧ v.1 < (zc c').1} := ⟨by grind, hv2⟩
      exact auto ncard_lt_ncard _
        (hVf.subset fun w hw => hw.1)
  calc E.ncard ≤ (Set.Iic t).ncard :=
        ncard_le_ncard_of_injOn g (fun c _ => (fun c =>
      (ncard_le_ncard (by grind) hVf).trans (hS.tmany Y (hz₀y ▸ (box_of_dom hz₀D).2))) c) (by
      intro c hc c' hc' hgg
      by_contra hcc'
      obtain ⟨hz, hzD, -⟩ := hzc c hc
      obtain ⟨hz', -⟩ := hzc c' hc'
      rcases lt_or_gt_of_ne (show (zc c).1 ≠ (zc c').1 by
          intro e
          exact hcc' (auto eq_of_common _ _ hz ((show zc c = zc c' by grind) ▸ hz') hzD)) with h1 | h1
      · have := auto hlt c hc c'; omega
      · have := hlt c' hc' c hc (Ne.symm hcc') h1; omega) (Set.finite_Iic t)
    _ = t + 1 := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iic]; simp
