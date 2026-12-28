module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepDetect
public import Chazelle.Core.SweepQuery

/-!
# The sweep (WP-D), part 14: detection shots (decision rule, soundness and completeness)

Gap S3 of the design (§10.r).  The sweep shoots, in the model of a chain `C` (the chain `C₁`),
from a point `a` of the domain (an endpoint of a candidate chord of `S₂`) at the arcs of a region
of `S₁`.  A hit at `w = rayPt a σ τ` is **genuine** (`Genuine`) if the ray stays in the domain
before `w` and `w` is off the domain: then `w` is the first point of the walk hit from `a`.  The
RAM decides genuineness from the **arrival position** of the hit (`Arrival`: the walk position of
`w` whose left sector contains the ray arriving at `w`):

* **non-cut key** inside an arc of the shot region: accept (`genuine_of_arc`);
* **cut walk vertex**, no chord of `S₁` along the arriving ray: accept if the shot at the arcs of
  the region of the arc beginning at the vertex (the arriving ray turns counterclockwise from the
  next walk edge) or ending there (clockwise from the previous edge) hits first at `w`
  (`genuine_of_after`, `genuine_of_before`);
* **a chord `e` of `S₁` along the arriving ray**: accept iff `a ∈ e` (`genuine_of_chord`,
  `mem_chord_of_genuine`).

Completeness: a genuine hit is the first hit on any list of subarcs containing it
(`firstHit_of_genuine`); it has an arrival position (`arrival_exists`); if no chord lies along the
arriving ray, a cut key inside a walk edge is impossible (`not_cut_of_edge`), and at a cut walk
vertex the chords avoid the ray and one of the two turning conditions holds
(`vertex_cases_of_genuine`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCross freeIn regionsIn IsHChordIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)

namespace Sweep

variable {a w : Point} {σ τ t : ℝ}

/-- **A genuine hit**: the ray from `a` stays in the domain of `C` before the parameter `τ` and is
off the domain at `τ`. -/
def Genuine (C : Chain) (a : Point) (σ τ : ℝ) : Prop :=
  0 < τ ∧ (∀ s, 0 < s → s < τ → rayPt a σ s ∈ C.dom) ∧ rayPt a σ τ ∉ C.dom

/-- **An arrival position** of the ray in direction `σ` at the point `w`: a walk position of `w`
whose left sector contains the points just before `w` on the ray. -/
def Arrival (W : Polygon) (w : Point) (σ : ℝ) (p : ℕ) (t : ℝ) : Prop :=
  p < W.n ∧ 0 ≤ t ∧ t < 1 ∧ W.sidePt p t = w ∧ sideLeft W p t (rayPt w (-σ) 1)

/-- A genuine hit is the first hit of the chain. -/
theorem genuine_iff (C : Chain) (ha : a.2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1)
 : Genuine C a σ τ ↔ C.FreeAt a σ ∧ C.hitParam a σ = τ := by
  constructor
  · rintro ⟨h0, hin⟩
    have hfree : C.FreeAt a σ := by
      filter_upwards [Ioo_mem_nhdsGT h0] with s hs
      grind
    refine ⟨hfree, ?_⟩
    obtain ⟨hT⟩ := auto Merge.hit_of_freeAt C
    grind
  · rintro ⟨hfree, rfl⟩
    obtain ⟨hT⟩ := auto Merge.hit_of_freeAt C
    grind [Genuine]

section ChainModel

variable (C : Chain)

/-! ## Soundness -/

/-! ## Completeness -/

/-- **A genuine hit has an arrival position.** -/
theorem arrival_exists (hP : C.P.Simple) (ha : a.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1) (hg : Genuine C a σ τ) :
    ∃ p t, Arrival C.model.W (rayPt a σ τ) σ p t := by
  obtain ⟨hT, hdom, hwD⟩ := hg
  set T := τ
  set w := rayPt a σ T with hw
  have hzR : |a.2| < C.radius := by
    have_C
  have hee : w ≠ rayPt w (-σ) (T / 2) := by
    grind
  obtain ⟨p, t, hp, ht, ht1, hpt, hl⟩ :=
    auto C.sideSees_chordEnd hP C.sideBeta hee _ (by
      intro s hs
      rw [show lerp w (rayPt w (-σ) (T / 2)) s = rayPt a σ (T - s * (T / 2)) by
          grind]
      exact hdom _ (by nlinarith [hs.2]) (by nlinarith [hs.1])) (by
      rcases_not_mem_dom_iff
      · right
        refine ⟨le_antisymm ?_ ?_, by grind⟩
        · by_contra hgt
          push Not at hgt
          set_ε
          have h2 : |w.1| ≤ |(rayPt a σ (T - ε)).1| + ε := by
            rw [show w.1 = (rayPt a σ (T - ε)).1 + σ * ε by grind]
            refine (abs_add_le _ _).trans ?_
            grind
          grind
        · by_contra hlt
          push Not at hlt
          exact h ⟨hlt, by grind⟩
      grind)
  refine ⟨p, t, hp, ht, ht1, hpt, ?_⟩
  have := (sideLeft_rayPt_iff _ p t (-σ) (by linarith) one_pos).1 (show sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) (-σ) (T / 2)) by
      grind [Chain.model])
  grind [Chain.model]

/-! ## The arriving ray at a cut key -/

set_option hygiene false

local macro "refine_script_5" : tactic => `(tactic| (
    refine ⟨by grind, ?_, ?_⟩ <;> grind <;> grind))

/-- A horizontal ray from `w` either starts along an admissible chord or eventually avoids it. -/
theorem ray_chord_dichotomy {e : Set Point} (he : e ∈ C.augChords) (w : Point)
    (hτ : τ = 1 ∨ τ = -1) :
    (∀ᶠ s in 𝓝[>] 0, rayPt w τ s ∈ e) ∨ (∀ᶠ s in 𝓝[>] 0, rayPt w τ s ∉ e) := by
  obtain_y_4
  by_cases hy : w.2 = y
  swap
  · right
    exact Filter.Eventually.of_forall fun s hs => hy (by simpa [rayPt] using hs.1)
  rcases hτ with rfl | rfl
  · by_cases h1 : w.1 < l
    · right
      filter_upwards [Ioo_mem_nhdsGT (show 0 < l - w.1 by linarith)] with s hs hm
      have := hm.2.1; grind
    · by_cases h2 : w.1 < r
      · left
        filter_upwards [Ioo_mem_nhdsGT (show 0 < r - w.1 by linarith)] with s hs
        refine_script_5
      · right
        filter_upwards [self_mem_nhdsWithin] with s hs hm
        have := hm.2.2; grind
  · by_cases h1 : r < w.1
    · right
      filter_upwards [Ioo_mem_nhdsGT (show 0 < w.1 - r by linarith)] with s hs hm
      have := hm.2.2; grind
    · by_cases h2 : l < w.1
      · left
        filter_upwards [Ioo_mem_nhdsGT (show 0 < w.1 - l by linarith)] with s hs
        refine_script_5
      · right
        filter_upwards [self_mem_nhdsWithin] with s hs hm
        have := hm.2.1; grind

/-- **No cut inside a walk edge under an arriving ray off the chords**: at an arrival position
inside a walk edge, if no chord of the family lies along the arriving ray, the key is not a
cut (a chord attached inside an edge leaves it in the only horizontal direction of the left
half-plane, which is the direction of the arriving ray reversed). -/
theorem not_cut_of_edge (hP : C.P.Simple) {Q : Polygon} {F : Set (Set Point)}
    (hFam : C.model.ChordFamily Q F) (hσ : σ = 1 ∨ σ = -1) {p : ℕ}
 (hA : Arrival C.model.W w σ p t) (ht0 : 0 < t)
    (hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∈ e) :
    ¬ C.model.IsCut F (p + t) := by
  obtain ⟨hp, -, ht1, hpt, hsec⟩ := hA
  rintro ⟨c, hcF, p', t', hAc, hkey⟩
  obtain ⟨hp', ht'0, ht'1, hc', r₀, hr₀, hnear⟩ := hAc
  obtain ⟨rfl, rfl⟩ := auto Chazelle.Chain.sideKey_inj ht0.le
  obtain ⟨y, l, r, hH, -, hceq, -⟩ := Merge.augChords_spec (hFam.2.1 hcF)
  subst hceq
  rw [hpt] at hc' hnear
  obtain ⟨hwy, hwl, hwr⟩ := hc'
  have hwD : w ∉ C.dom := by
    rw [← hpt]; exact (FactsChain.walkAx C hP).trace p hp t ht0.le ht1.le
  have hne := (FactsChain.walkAx C hP).nd p hp
  set u := C.model.W.vtx p with hu
  set v := C.model.W.vtx ((p + 1) % C.model.W.n) with hv
  have hwlerp : w = lerp u v t := hpt.symm
  have hedge : ∀ x, sideLeft C.model.W p t x ↔ 0 < det u v x :=
    (Chazelle.Chain.sideLeft_edge hne (by grind))
  have hshift : ∀ α, det u v ((w.1 + α, w.2) : Point) = -α * (v.2 - u.2) := by
    grind
  -- the arriving ray reversed is in the left half-plane
  have h1 : 0 < σ * (v.2 - u.2) := by
    grind
  have hlr := hH.lt
  set δ := min r₀ (r - l) / 2 with hδ
  have hδ0 : 0 < δ := by
    grind
  have hδl : δ < r - l := by grind
  have hdist : ∀ α, |α| = δ → dist ((w.1 + α, w.2) : Point) w < r₀ := by
    intro α hα
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, add_sub_cancel_left]
    grind
  have hno' := hno
  -- `w` is an end of the chord
  rcases hwl.lt_or_eq with hl | hl
  · rcases hwr.lt_or_eq with hr | hr
    · exact hwD (by rw [show w = ((w.1, y) : Point) from Prod.ext rfl hwy]; exact auto hH.open_mem)
    · -- `w` is the right end: the chord leaves it to the left
      have hx : sideLeft C.model.W p t ((w.1 + -δ, w.2) : Point) :=
        auto hnear _ ⟨by omega, by linarith, by linarith⟩
          _
          (hdist _ (by rw [abs_neg, abs_of_pos hδ0]))
      rw [hedge, hshift] at hx
      have hσ1 : σ = 1 := by
        rcases hσ with rfl | rfl
        · rfl
        · nlinarith
      subst hσ1
      apply hno' _ hcF
      filter_upwards_Ioo_mem_nhdsGT_2
      refine_script_5
  · -- `w` is the left end: the chord leaves it to the right
    have hx :=
      auto hnear _ ⟨by omega, by linarith, by linarith⟩
        _
        (hdist _ (abs_of_pos hδ0))
    rw [hedge, hshift] at hx
    have hσ1 : σ = -1 := by
      rcases hσ with rfl | rfl
      · nlinarith
      grind
    subst hσ1
    apply hno' _ hcF
    filter_upwards_Ioo_mem_nhdsGT_2
    refine_script_5
