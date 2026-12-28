module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine21L

/-!
# The sweep RAM (WP-D), part 1: the chords at an event key

At an event key `K` of the `C₁` part the RAM must know **all** chords of `F₂⁺` attached there (at a
walk vertex there may be two, a tie).  The detection finds one of them; this file shows how the RAM
completes the set:

* `sub_of_mem_dom`: an admissible chord of `C` through a point of a chord `c ∈ S₂` lying in the
  domain of `C₂` is contained in `c`;
* `tie_parent`: the two chords of a tie at a point of the domain of `C₂` lie in one chord of `S₂`;
* `piece_of_parent`: a chord of `F₂⁺` inside `c ∈ S₂` and attached at a point of the domain of `C₂`
  is the chord seen from one endpoint of `c` (towards the key), so the RAM finds the partner of a
  chord `e ⊆ c` of a tie by one shot from the other endpoint of `c`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
namespace Sweep

section Machine

variable {S₂ : Set (Set Point)} {e c e' : Set Point} {p : ℕ} {t : ℝ}

variable (J : Merge.Junction)

/-- **An admissible chord of `C` through a point of a chord `c ∈ S₂` in the domain of `C₂` lies in
`c`**: its points beyond an end of `c` would put that end (not in the domain of `C₂`) strictly
inside the chord, in the domain of `C`. -/
theorem sub_of_mem_dom (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords)
    (he : e ∈ J.whole.model.Adm) (hc : c ∈ S₂) {K : Point} (hKe : K ∈ e) (hKc : K ∈ c)
    (hKD : K ∈ J.right.dom) : e ⊆ c := by
  obtain ⟨y, l, r, hH, hy, hceq, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨a, b, -, heab, hab2, hopen, -⟩ := (FactsChain.walkAx J.whole hP).ends e he
  subst hceq
  obtain ⟨hKy, hKl, hKr⟩ := hKc
  have inner : ∀ u₁ u₂ : ℝ, u₁ ∈ Icc 0 1 → u₂ ∈ Icc 0 1 → ∀ x : ℝ,
      (lerp a b u₁).1 < x → x < (lerp a b u₂).1 → ((x, y) : Point) ∈ J.whole.dom := by
    intro u₁ u₂ hu₁ hu₂ x hx1 hx2
    set s := u₁ + (u₂ - u₁) * ((x - (lerp a b u₁).1) / ((lerp a b u₂).1 - (lerp a b u₁).1))
      with hs
    have hq : 0 < (x - (lerp a b u₁).1) / ((lerp a b u₂).1 - (lerp a b u₁).1) :=
      div_pos (by linarith) (by linarith)
    have hq1 : (x - (lerp a b u₁).1) / ((lerp a b u₂).1 - (lerp a b u₁).1) < 1 := by
      rw_div_lt_one
    rw [← show lerp a b s = ((x, y) : Point) by
        grind [segment]]; exact hopen s (by
                    rcases lt_or_gt_of_ne (show u₁ ≠ u₂ by grind) with h | h
                    · constructor <;> nlinarith [hu₁.1, hu₂.2]
                    · constructor <;> nlinarith [hu₁.2, hu₂.1])
  intro z hz
  have hz' := hz
  rw [heab] at hz'
  obtain ⟨u₂, hu₂0, hu₂1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz'
  have hK' := hKe
  rw [heab] at hK'
  obtain ⟨u₁, hu₁0, hu₁1, hKu⟩ := Geometry.mem_segment_iff_lerp.1 hK'
  refine ⟨by
      grind, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have := inner u₂ u₁ ⟨hu₂0, hu₂1⟩ ⟨hu₁0, hu₁1⟩ l hc (by rw [← hKu]; exact (by
                                                                           rcases hKl.lt_or_eq with h | h
                                                                           · omega
                                                                           · exfalso; apply hH.left_not; grind))
    exact hH.left_not (auto dom_right J)
  · by_contra hc
    push Not at hc
    have := inner u₁ u₂ ⟨hu₁0, hu₁1⟩ ⟨hu₂0, hu₂1⟩ r (by rw [← hKu]; exact (by
                                                                        rcases hKr.lt_or_eq with h | h
                                                                        · omega
                                                                        · exfalso; apply hH.right_not; grind)) hc
    exact hH.right_not (auto dom_right J)

set_option hygiene false

local macro "have_hvc" : tactic => `(tactic| (
    have hvc := hec hv
    rw [hceq] at hvc
    obtain ⟨hvy, hvl, hvr⟩ := hvc
    rcases hvl.lt_or_eq with h1 | h1
    · rcases hvr.lt_or_eq with h2 | h2
      · exact absurd (by rw [show J.shared = ((J.shared.1, y) : Point) from Prod.ext rfl hvy]; exact auto hH.open_mem) fun h =>
            J.right.not_mem_set_of_mem_dom h J.shared_mem_right
      grind
    grind))

local macro "rw_hceq" : tactic => `(tactic| (
    rw [hceq] at hvc
    obtain ⟨hvy, hvl, hvr⟩ := hvc
    rcases hvl.lt_or_eq with h1 | h1
    · rcases hvr.lt_or_eq with h2 | h2
      · exact absurd (by rw [show J.right.top = ((J.right.top.1, y) : Point) from Prod.ext rfl hvy]; exact auto hH.open_mem) fun h =>
            J.right.not_mem_set_of_mem_dom h J.right.top_mem_set
      grind
    grind))

local macro "have_hKc" : tactic => `(tactic| (
    have hKc := hec hK
    rw [hc₁eq] at hKc₁; rw [hceq] at hKc
    rcases Chazelle.Chain.hchordIn_inter hH₁ hH hKc₁ hKc with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩))

local macro "have_hvD_3" : tactic => `(tactic| (
    have hvD : J.shared ≠ K := fun h => J.right.not_mem_set_of_mem_dom (h ▸ hKD) J.shared_mem_right
    grind))

local macro "obtain_y₁" : tactic => `(tactic| (
    obtain ⟨y₁, l₁, r₁, hH₁, -, hc₁eq, -⟩ := Merge.augChords_spec (hS₂ (show c₁ ∈ S₂ by grind))))

section
variable (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords) (he : e ∈ J.F₂plus S₂)
include hP hS₂ he

/-- **The two chords of a tie lie in one chord of `S₂`**: two chords of `F₂⁺` attached at one
position whose point is in the domain of `C₂`. -/
theorem tie_parent
    (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e)
    (hA : J.whole.model.W.SideAttach e p t) (hA' : J.whole.model.W.SideAttach e' p t)
    (hKD : J.whole.model.W.sidePt p t ∈ J.right.dom) :
    ∃ c ∈ S₂, e ⊆ c ∧ e' ⊆ c := by
  have hFs : J.F₂plus S₂ ⊆ J.whole.model.Adm := F₂plus_subset J hS₂
  set K := J.whole.model.W.sidePt p t with hK
  have hKe : K ∈ e := hA.2.2.2.1
  have hKe' : K ∈ e' := hA'.2.2.2.1
  rcases F₂plus_cases J hS₂ he with ⟨c, hc, hec⟩ | ⟨hv⟩ | ⟨ht⟩
  · grind [sub_of_mem_dom]
  all_goals
    rcases F₂plus_cases J hS₂ he' with ⟨c, hc, hec⟩ | ⟨hv', hvy'⟩ | ⟨ht', hty'⟩
    · grind [sub_of_mem_dom]
    all_goals exfalso
  -- two chords through points of `C₂` (the shared vertex or the top of `C₂`) on both sides of `K`
  all_goals
    have hdir := (FactsChain.walkAx J.whole hP).tie_pair hFs he he' (Ne.symm hne) hA hA'
  · -- both through the shared vertex
    have_hvD_3
  · -- the shared vertex and the top of `C₂` at one height: they coincide
    have hvt := auto shared_eq_top_of_snd J
    have_hvD_3
  · have hvt := auto shared_eq_top_of_snd J
    have_hvD_3
  · -- both through the top of `C₂`
    have htD : J.right.top ≠ K := fun h =>
      J.right.not_mem_set_of_mem_dom (h ▸ hKD) J.right.top_mem_set
    grind

/-- **A chord of `F₂⁺` inside a chord `c ∈ S₂`, attached at a point of the domain of `C₂`, is the
chord seen from an endpoint of `c`**: from the left end in the direction `1` or from the right end
in the direction `-1`. -/
theorem piece_of_parent
    (hc : c ∈ S₂)
    (hec : e ⊆ c) (hA : J.whole.model.W.SideAttach e p t)
    (hKD : J.whole.model.W.sidePt p t ∈ J.right.dom) :
    (J.whole.FreeAt (Merge.lend c) 1 ∧ e = J.whole.shoot (Merge.lend c) 1) ∨
      (J.whole.FreeAt (Merge.rend c) (-1) ∧ e = J.whole.shoot (Merge.rend c) (-1)) := by
  obtain ⟨y, l, r, hH, hy, hceq, hl⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨a, b, -, heab, -⟩ := (FactsChain.walkAx J.whole hP).ends e ((F₂plus_subset J hS₂) he)
  have hK := hA.2.2.2.1
  set K := J.whole.model.W.sidePt p t
  -- an end of `c` lies in `e`
  have hend : ((l, y) : Point) ∈ e ∨ ((r, y) : Point) ∈ e := by
    rcases F₂plus_cases J hS₂ he with ⟨c'⟩ | ⟨hv, -⟩ | ⟨ht, -⟩
    · -- a fused piece: its origin is an end of its chord, which is `c`
      rcases he with ((⟨c₁, hc₁, hfree, rfl⟩ | ⟨c₁, hc₁, hfree, rfl⟩) | hsh) | htop
      · have ho : Merge.lend c₁ ∈ J.whole.shoot (Merge.lend c₁) 1 := origin_mem J
        obtain_y₁
        have hsame : c₁ = c := by
          have hKc₁ := (Merge.Junction.shoot_lend_subset J (by grind)) hK
          have_hKc
          · grind
          · exfalso
            rcases h with h | h
            · exact hH.left_not (h ▸ hKD)
            · exact hH.right_not (h ▸ hKD)
        grind
      · have ho : Merge.rend c₁ ∈ J.whole.shoot (Merge.rend c₁) (-1) := origin_mem J
        obtain_y₁
        have hsame : c₁ = c := by
          have hKc₁ := (Merge.Junction.shoot_rend_subset J (by grind)) hK
          have_hKc
          · grind
          · exfalso
            rcases h with h | h
            · exact hH.left_not (h ▸ hKD)
            · exact hH.right_not (h ▸ hKD)
        grind
      · obtain ⟨σ, -, -, rfl⟩ := hsh
        have hv : J.shared ∈ J.whole.chordSet J.m₁ σ := by
          exact Geometry.left_mem_segment _ _
        have_hvc
      · obtain ⟨σ, -, -, rfl⟩ := htop
        have hv : J.right.top ∈ J.whole.chordSet (J.m₁ + J.right.topIdx) σ := by
          rw [← show J.whole.vertex (J.m₁ + J.right.topIdx) = J.right.top by
              rw [Merge.Junction.whole_vertex_add]; rfl]; exact Geometry.left_mem_segment _ _
        have hvc := hec hv
        rw_hceq
    · have_hvc
    · have hvc := hec ht
      rw_hceq
  -- the chord seen from that end
  rcases hend with hle | hre
  · obtain ⟨σ, hσ, hfree, heq⟩ := chord_eq_shoot_of_end J.whole ((F₂plus_subset J hS₂) he) hle fun h => hH.left_not (dom_right J h hy)
    rcases hσ with rfl | rfl
    · grind
    · exfalso
      -- the chord seen to the west from the left end leaves `c`
      obtain ⟨hT0, -⟩ := Merge.hit_of_freeAt J.whole
        (by simpa using hy.trans J.right_top_le) (Or.inr rfl) hfree
      have hmem : rayPt ((l, y) : Point) (-1) (J.whole.hitParam (l, y) (-1)) ∈ e := by
        rw [heq]; exact Geometry.right_mem_segment _ _
      grind [hseg]
  · obtain ⟨σ, hσ, hfree, heq⟩ := chord_eq_shoot_of_end J.whole ((F₂plus_subset J hS₂) he) hre fun h => hH.right_not (dom_right J h hy)
    rcases hσ with rfl | rfl
    · exfalso
      obtain ⟨hT0, -⟩ := Merge.hit_of_freeAt J.whole
        (by simpa using hy.trans J.right_top_le) (Or.inl rfl) hfree
      have hmem : rayPt ((r, y) : Point) 1 (J.whole.hitParam (r, y) 1) ∈ e := by
        rw [heq]; exact Geometry.right_mem_segment _ _
      grind [hseg]
    grind
