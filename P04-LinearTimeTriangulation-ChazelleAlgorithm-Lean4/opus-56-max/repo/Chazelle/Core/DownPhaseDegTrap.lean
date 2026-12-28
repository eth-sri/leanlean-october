module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDegSeg

/-!
# Degree bound on host curves, part 2: the trapezoid with horizontal obstacles

For `GoodH` obstacles (horizontal segments and ties allowed) and a chord family containing the
vertex chords (`SegObs.FullAt`):

* `exists_trapH`: a domain point off the chords has trapezoid data (`SegObs.Trap`);
* `Trap.no_obsH`: no obstacle point lies strictly inside the corridor (a horizontal segment
  reaching into it would cross a wall inside the corridor, at a vertex);
* `Trap.top_sideH`: an obstacle point of the open top side is a vertex or lies on a horizontal
  segment (same at the bottom);
* `Trap.top_side_fullH`: a domain point of the open top side lies on a chord (it is seen from the
  first vertex towards the top vertex);
* `Trap.region_subsetH`: the region of the point lies in the open trapezoid.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace HSegObs

open SegObs

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}

/-- **Every domain point off the chords has trapezoid data.** -/
theorem exists_trapH (hS : GoodH R S t) {G : Set (Set Point)} (hfull : FullAt R S G) {q : Point}
    (hq : q ∈ dom R S) (hqG : q ∉ ⋃₀ G) : ∃ sL sR y₁ y₂, Trap R S q sL sR y₁ y₂ := by
  obtain ⟨a, ha, hanot, hain⟩ := exists_hit_westH hS hq
  obtain ⟨b, hb, hbnot, hbin⟩ := exists_hit_eastH hS hq
  have_hina
  obtain ⟨sL, hsL, hL1, hL2, hLx⟩ := hit_wall hS (auto hit_mem_obsH)
    (hit_not_vert hfull hq hqG hina) ha.ne hina
  obtain ⟨sR, hsR, hR1, hR2, hRx⟩ := hit_wall hS (auto hit_mem_obsH)
    (hit_not_vert hfull hq hqG hinb) hb.ne' hinb
  have hseg : ∀ x, a < x → x < b → ((x, q.2) : Point) ∈ dom R S := by
    grind
  have hnoq : ∀ v, IsVert S v → v.2 = q.2 → a ≤ v.1 → v.1 ≤ b → False := by
    intro v hv hvq h1 h2
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · have := hseg v.1 h1 h2
        rw [show ((v.1, q.2) : Point) = v from point_ext rfl hvq.symm] at this
        exact this.2 (vert_mem_obs hv)
      · exact auto hit_not_vert
    · exact auto hit_not_vert hfull hq hqG hina
  have hV := finite_vertsH hS
  have hup : sL.1.2 < sL.2.2 := hL1.trans hL2
  have hupR : sR.1.2 < sR.2.2 := hR1.trans hR2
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

end HSegObs

namespace SegObs.Trap

open HSegObs

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}
variable {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

theorem upL (h : Trap R S q sL sR y₁ y₂) : sL.1.2 < sL.2.2 :=
  lt_of_le_of_lt h.botL (h.y₁_lt_y₂.trans_le h.topL)

theorem upR (h : Trap R S q sL sR y₁ y₂) : sR.1.2 < sR.2.2 :=
  lt_of_le_of_lt h.botR (h.y₁_lt_y₂.trans_le h.topR)

theorem memLH (h : Trap R S q sL sR y₁ y₂) {p : Point} (h1 : y₁ ≤ p.2)
    (h2 : p.2 ≤ y₂) (hx : p.1 = xAt sL p.2) : p ∈ obs S :=
  seg_subset_obs h.hL ((mem_seg_iff h.upL).2 ⟨h.botL.trans h1, h2.trans h.topL, hx⟩)

theorem memRH (h : Trap R S q sL sR y₁ y₂) {p : Point} (h1 : y₁ ≤ p.2)
    (h2 : p.2 ≤ y₂) (hx : p.1 = xAt sR p.2) : p ∈ obs S :=
  seg_subset_obs h.hR ((mem_seg_iff h.upR).2 ⟨h.botR.trans h1, h2.trans h.topR, hx⟩)

/-- **The walls do not cross** strictly between the heights. -/
theorem walls_ltH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {y : ℝ} (h1 : y₁ < y)
    (h2 : y < y₂) : xAt sL y < xAt sR y := by
  by_contra hle
  push Not at hle
  obtain ⟨c, hc, hc1, hc2, -⟩ := auto exists_zero_between (f := fun y => xAt sR y - xAt sL y)
    ((continuous_xAt sR).sub (continuous_xAt sL)) (b := y)
    (show 0 < xAt sR q.2 - xAt sL q.2 by have := h.lt_q; have := h.q_lt; linarith)
  have hc1' : y₁ < c := lt_of_lt_of_le (lt_min h.bot_lt h1) hc1
  have hc2' : c < y₂ := lt_of_le_of_lt hc2 (max_lt h.lt_top h2)
  exact auto h.no_vertex _ (hS.cross sL h.hL sR h.hR (by
      intro e; rw [e] at h; exact lt_irrefl _ (h.lt_q.trans h.q_lt)) _ (pt_mem_seg h.upL (h.botL.trans hc1'.le) (hc2'.le.trans h.topL)) (by
      rw [show xAt sL c = xAt sR c by linarith]
      exact pt_mem_seg h.upR (h.botR.trans hc1'.le) (hc2'.le.trans h.topR)))

/-- **No obstacle point strictly inside the corridor.** -/
theorem no_obsH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {p : Point} (hp : p ∈ obs S)
    (h1 : y₁ < p.2) (h2 : p.2 < y₂) (h3 : xAt sL p.2 < p.1) (h4 : p.1 < xAt sR p.2) : False := by
  obtain_s_7
  rcases (hS.le s hs).lt_or_eq with hsu | hf
  · obtain_hp1
    by_cases hin : xAt sL y' < xAt s y' ∧ xAt s y' < xAt sR y'
    · rcases hcases with he | he | he
      · have := h.hseg (xAt s y') (he ▸ hin.1) (he ▸ hin.2)
        rw [← he] at this
        exact this.2 (seg_subset_obs hs (auto pt_mem_seg))
      · exact h.no_vertex _ ⟨s, hs, Or.inl (eq_lo hsu (auto pt_mem_seg) he)⟩ hy'in1 hy'in2 hin.1.le hin.2.le
      · exact h.no_vertex _ ⟨s, hs, Or.inr (eq_hi hsu (auto pt_mem_seg) he)⟩ hy'in1 hy'in2 hin.1.le hin.2.le
    · rw [not_and_or, not_lt, not_lt] at hin
      rcases hin with hle | hge
      · obtain ⟨c, hc, hc1, hc2, -⟩ := auto exists_zero_between (f := fun y => xAt s y - xAt sL y)
          ((continuous_xAt s).sub (continuous_xAt sL)) (a := p.2) (b := y')
        have_hc1
        exact h.no_vertex _ (auto hS.cross s hs sL h.hL _ _ (by
            rw [show xAt sL c = xAt s c by linarith]
            exact auto pt_mem_seg) (pt_mem_seg h.upL (h.botL.trans hc1'.le) (hc2'.le.trans h.topL))) hc1' hc2' le_rfl
          (auto h.walls_ltH).le
      · obtain ⟨c, hc, hc1, hc2, -⟩ := auto exists_zero_between (f := fun y => xAt sR y - xAt s y)
          ((continuous_xAt sR).sub (continuous_xAt s)) (a := p.2) (b := y')
        have_hc1
        exact h.no_vertex _ (auto hS.cross s hs sR h.hR _ _ (by
            rw [show xAt sR c = xAt s c by linarith]
            exact auto pt_mem_seg) (pt_mem_seg h.upR (h.botR.trans hc1'.le) (hc2'.le.trans h.topR))) hc1' hc2'
          (auto h.walls_ltH).le le_rfl
  · -- a horizontal segment at the height of `p`
    obtain ⟨hy⟩ := (mem_seg_flat hf).1 hps
    have e1 : IsVert S ((s.1.1, p.2) : Point) := ⟨s, hs, by grind⟩
    have e2 : IsVert S ((s.2.1, p.2) : Point) :=
      ⟨s, hs, by grind⟩
    have out : ∀ x, x = s.1.1 ∨ x = s.2.1 → x < xAt sL p.2 ∨ xAt sR p.2 < x := by
      rintro x hx
      by_contra hc
      push Not at hc
      rcases hx with rfl | rfl
      · exact h.no_vertex _ e1 h1 h2 hc.1 hc.2
      · exact h.no_vertex _ e2 h1 h2 hc.1 hc.2
    have hlo : min s.1.1 s.2.1 < xAt sL p.2 := by
      grind
    exact h.no_vertex _ (hS.cross s hs sL h.hL (by grind [xAt]) _ (auto (mem_seg_flat hf).2) (pt_mem_seg h.upL (h.botL.trans h1.le) (h2.le.trans h.topL))) h1 h2 le_rfl (auto h.walls_ltH).le

/-- The trapezoid lies in the domain. -/
theorem tr_subset_domH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) :
    tr sL sR y₁ y₂ ⊆ dom R S := by
  rintro_p_2
  have hL := (abs_le.1 (abs_xAt_leH hS h.hL h.upL (h.botL.trans h1.le) (h2.le.trans h.topL))).1
  have hR := (abs_le.1 (abs_xAt_leH hS h.hR h.upR (h.botR.trans h1.le) (h2.le.trans h.topR))).2
  have hbL := h.botL
  have htL := h.topL
  refine ⟨⟨by grind, by grind⟩,
    fun hp => auto h.no_obsH⟩

set_option hygiene false

local macro "by_cases_hv" : tactic => `(tactic| (
    by_cases hv : IsVert S w
    · grind
    obtain ⟨hs1, hs2, hsx⟩ := (mem_seg_iff hsu).1 hws
    have hs1' : s.1.2 < w.2 := lt_of_le_of_ne hs1 fun e => hv ⟨s, hs, Or.inl (eq_lo hsu hws e.symm)⟩
    have hs2' : w.2 < s.2.2 := lt_of_le_of_ne hs2 fun e => hv ⟨s, hs, Or.inr (auto eq_hi)⟩
    rw [hwy] at hs1' hs2' hsx
    exfalso))

/-- **An obstacle point of the open top side is a vertex or lies on a horizontal segment.** -/
theorem top_sideH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {w : Point}
    (hw : w ∈ obs S) (hwy : w.2 = y₂) (h3 : xAt sL y₂ < w.1) (h4 : w.1 < xAt sR y₂) :
    IsVert S w ∨ ∃ s ∈ S, s.1.2 = s.2.2 ∧ w ∈ seg s := by
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
  rcases (hS.le s hs).lt_or_eq with hsu | hf
  · by_cases_hv
    have hev : ∀ᶠ y in 𝓝 y₂, xAt sL y < xAt s y ∧ xAt s y < xAt sR y :=
      ((continuous_xAt sL).continuousAt.eventually_lt (continuous_xAt s).continuousAt
        (by grind)).and
      (auto (continuous_xAt s).continuousAt.eventually_lt (continuous_xAt sR).continuousAt)
    have e1 : ∀ᶠ y in 𝓝[<] y₂, y ∈ Ioo (max y₁ s.1.2) y₂ := Ioo_mem_nhdsLT (max_lt h.y₁_lt_y₂ hs1')
    obtain_y
    exact auto h.no_obsH hS (seg_subset_obs hs (pt_mem_seg hsu (le_of_max_le_right hy1.le)
      (hy2.le.trans hs2'.le)))
  grind

/-- **An obstacle point of the open bottom side is a vertex or lies on a horizontal segment.** -/
theorem bot_sideH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {w : Point}
    (hw : w ∈ obs S) (hwy : w.2 = y₁) (h3 : xAt sL y₁ < w.1) (h4 : w.1 < xAt sR y₁) :
    IsVert S w ∨ ∃ s ∈ S, s.1.2 = s.2.2 ∧ w ∈ seg s := by
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
  rcases (hS.le s hs).lt_or_eq with hsu | hf
  · by_cases_hv
    have hev : ∀ᶠ y in 𝓝 y₁, xAt sL y < xAt s y ∧ xAt s y < xAt sR y :=
      ((continuous_xAt sL).continuousAt.eventually_lt (continuous_xAt s).continuousAt
        (by grind)).and
      (auto (continuous_xAt s).continuousAt.eventually_lt (continuous_xAt sR).continuousAt)
    have e1 : ∀ᶠ y in 𝓝[>] y₁, y ∈ Ioo y₁ (min y₂ s.2.2) := Ioo_mem_nhdsGT (lt_min h.y₁_lt_y₂ hs2')
    obtain_y
    exact auto h.no_obsH hS (seg_subset_obs hs (auto pt_mem_seg hsu (hs1'.le.trans hy1.le)))
  grind
