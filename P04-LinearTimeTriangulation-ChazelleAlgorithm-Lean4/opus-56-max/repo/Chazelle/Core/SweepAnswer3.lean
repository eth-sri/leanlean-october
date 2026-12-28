module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepAnswer2

/-!
# The sweep (WP-D), part 16: rays leaving a walk position; the box-gap queries (gap S5)

A query of `SweepSpec` is a walk position of the model of its own chain whose direction points
into the left sector.  Its ray leaves the position

* along a chord of the family attached there (`leave_cases`, first case; then its first hit in
  that chain is the far end of the chord, `genuine_along_chord`), or
* into the region of the arc around a non-cut key (`ray_mem_region_of_arc`), or
* at a cut walk vertex (chords avoiding the ray, `p ≥ 1`) into the region of the arc beginning
  or ending there, by the turning condition (`ray_mem_region_after`, `ray_mem_region_before`);
  a cut inside a walk edge forces the first case.

**Box-gap queries (S5).**  When the top of `C` lies on `C₂`, the box block of the model of `C₁`
is not part of the left stretch of `C`, and the sweep never passes its queries.  Such a query
point `z` (on a vertical box wall or the bottom of the box, below both tops) is a walk position of
both chain models (the boxes coincide, `FuseMath.radius_of_P`), so it is answered by a double
identification: `leave_cases` in each model gives a genuine first hit per chain (a region shot or
a chord end), and `whole_of_genuine` combines them (`answer_two_positions`).  Computing the
position of `z` in the model of `C₂` from its position in the model of `C₁` is a RAM primitive
(box edge indices depend on the slit abscissa and the orientation bit).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext)

namespace Sweep

section ChainModel

variable {Q : Polygon} {F : Set (Set Point)} {w z : Point} {σ t : ℝ} {p : ℕ}

variable (C : Chain)

section
variable (hP : C.P.Simple)
include hP

/-- **The cases at a cut walk vertex** for a ray arriving (equivalently, its reverse leaving)
off the chords: the chords attached there avoid the ray, and one of the two turning conditions
holds (`vertex_cases_of_genuine` without the genuine hypothesis, given `1 ≤ p`). -/
theorem vertex_cases
    (hFam : C.model.ChordFamily Q F) (hσ : σ = 1 ∨ σ = -1)
 (hA : Arrival C.model.W w σ p 0) (hp1 : 1 ≤ p)
    (hcut : C.model.IsCut F (p + 0))
    (hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∈ e) :
    (∀ c ∈ F, C.model.W.SideAttach c p 0 →
      ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∉ c) ∧
      (0 < sideCross (C.model.W.vtx ((p + 1) % C.model.W.n) -
          C.model.W.vtx p) ((-σ, 0)) ∨
        0 < sideCross ((-σ, 0)) (C.model.W.vtx
          ((p + C.model.W.n - 1) % C.model.W.n) - C.model.W.vtx p)) := by
  have hM := FactsChain.walkAx C hP
  have_hnσ
  obtain ⟨hp, -, -, hpt, hsec⟩ := hA
  have hnot : ∀ c ∈ F, ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∉ c := by
    intro c hc
    rcases ray_chord_dichotomy C (hFam.2.1 hc) w hnσ with h | h
    · exact by grind
    · exact h
  refine ⟨by grind, ?_⟩
  -- the arriving ray reversed lies in a region
  obtain ⟨r₀, hr₀, hsf⟩ := sector_free hM hFam.2.1 hFam.1 hp le_rfl one_pos
  have hsec' : ∀ s > 0, sideLeft C.model.W p 0 (rayPt w (-σ) s) := by
    intro s hs
    have := (sideLeft_rayPt_iff _ p 0 (-σ) one_pos hs).1 (show sideLeft C.model.W p 0 (rayPt (C.model.W.sidePt p 0) (-σ) 1) by
        grind)
    grind
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((hFam.1.eventually_all).2 hnot).and (Ioo_mem_nhdsGT hr₀))
  have hfree : ∀ s ∈ Ioo 0 δ, rayPt w (-σ) s ∈ freeIn C.dom F := by
    intro s hs
    refine ⟨(hsf _ (by rw [hpt, mem_ball, dist_rayPt _ hnσ hs.1.le]; grind) (hsec' s hs.1)).1, ?_⟩
    grind
  set z := rayPt w (-σ) (δ / 2) with hz
  set U := connectedComponentIn (freeIn C.dom F) z with hU
  have hsubU : (fun s => rayPt w (-σ) s) '' Ioo 0 δ ⊆ U :=
    auto (isPreconnected_Ioo.image _ (by unfold rayPt; fun_prop)).subset_connectedComponentIn _
      (by rintro _ ⟨s, hs, rfl⟩; grind)
  have happ : ∀ᶠ s in 𝓝[>] 0, rayPt (C.model.W.sidePt p 0) (-σ) s ∈ U := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    grind
  exact ((auto approach_vertex hM hFam.2.1 hFam.1 (Chazelle.Chain.mem_regionsIn (show z ∈ freeIn C.dom F by grind))).2 hcut).1

/-- **A query ray is free in its own chain**: a ray leaving a walk position into its left sector
starts in the domain. -/
theorem freeAt_of_leave (hσ : σ = 1 ∨ σ = -1)
 (hp : p < C.model.W.n) (ht : 0 ≤ t) (ht1 : t < 1)
    (hpt : C.model.W.sidePt p t = z) (hsec : sideLeft C.model.W p t (rayPt z σ 1)) :
    C.FreeAt z σ := by
  obtain ⟨r, hr, hsf⟩ := auto sector_free (FactsChain.walkAx C hP) (empty_subset _)
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have hsec' : sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ s) := by
    rw [hpt]
    have := (sideLeft_rayPt_iff _ p t σ one_pos hs.1).1 (show sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ 1) by
        grind)
    grind
  have hball : rayPt (C.model.W.sidePt p t) σ s ∈ ball (C.model.W.sidePt p t) r := by
    rw [mem_ball, dist_rayPt _ hσ hs.1.le]; grind
  grind [Chain.model]

/-- **The cases of a ray leaving a walk position** (a query in its own chain): along a chord of
the family attached there; or the key is not a cut (then `ray_mem_region_of_arc` applies to the
arc around it); or a cut walk vertex `p ≥ 1` whose chords avoid the ray, with one of the two
turning conditions (then `ray_mem_region_after` / `ray_mem_region_before` apply). -/
theorem leave_cases
    (hFam : C.model.ChordFamily Q F) (hσ : σ = 1 ∨ σ = -1)
 (hp : p < C.model.W.n) (ht : 0 ≤ t) (ht1 : t < 1)
    (hpt : C.model.W.sidePt p t = z) (hsec : sideLeft C.model.W p t (rayPt z σ 1))
    (hzR : |z.2| < C.radius) :
    (∃ e ∈ F, C.model.W.SideAttach e p t ∧ ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e) ∨
      ¬ C.model.IsCut F (p + t) ∨
      (t = 0 ∧ 1 ≤ p ∧ (∀ c ∈ F, C.model.W.SideAttach c p 0 →
          ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∉ c) ∧
        (0 < sideCross (C.model.W.vtx ((p + 1) % C.model.W.n) -
            C.model.W.vtx p) ((σ, 0)) ∨
          0 < sideCross ((σ, 0)) (C.model.W.vtx
            ((p + C.model.W.n - 1) % C.model.W.n) - C.model.W.vtx p))) := by
  have hA : Arrival C.model.W z (-σ) p t := ⟨hp, ht, ht1, hpt, by grind⟩
  have hsec' : ∀ s > 0, sideLeft C.model.W p t (rayPt z σ s) := by
    intro s hs
    have := (sideLeft_rayPt_iff _ p t σ one_pos hs).1 (show sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ 1) by
        grind)
    grind
  have hzD : z ∉ C.dom := by rw [← hpt]; exact (FactsChain.walkAx C hP).trace p hp t ht ht1.le
  by_cases hch : ∃ e ∈ F, ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e
  · left
    obtain ⟨e, he, hev⟩ := hch
    refine ⟨e, he, ?_, hev⟩
    obtain ⟨y, l, r, hH, -, rfl, -⟩ := Merge.augChords_spec (hFam.2.1 he)
    obtain ⟨s₁, hs₁, hs₁0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hzy : z.2 = y := by simpa [rayPt] using hs₁.1
    have hzpt : ∀ x : ℝ, x = z.1 → ((x, y) : Point) = z := by grind
    refine ⟨hp, ht, ht1, ?_, 1, one_pos, fun x hx hxz _ => ?_⟩
    · rw [hpt]
      rcases hσ with rfl | rfl
      · exact ⟨hzy, by
            by_contra h
            obtain ⟨s, hs, hs'⟩ := (hev.and (Ioo_mem_nhdsGT (show 0 < l - z.1 by linarith))).exists
            have := hs.2.1; grind, by
            have := hs₁.2.2; grind⟩
      · exact ⟨hzy, by
            have := hs₁.2.1; grind, by
            by_contra h
            obtain ⟨s, hs, hs'⟩ := (hev.and (Ioo_mem_nhdsGT (show 0 < z.1 - r by linarith))).exists
            have := hs.2.2; grind⟩
    · rw [hpt] at hxz
      obtain ⟨hxy⟩ := hx
      rcases hσ with rfl | rfl
      · -- σ = 1: `z` is the left end
        have hzl : z.1 = l := by
          rcases (show l ≤ z.1 by
              by_contra_h
              have := hs.2.1; grind).lt_or_eq with h | h
          · exact absurd (by rw [← hzpt z.1 rfl]; exact hH.open_mem _ h (by
                                                      have := hs₁.2.2; grind)) hzD
          grind
        have hxl' : l < x.1 := by
          grind
        have e : x = rayPt z 1 (x.1 - l) := by grind
        grind
      · -- σ = -1: `z` is the right end
        have hzr : z.1 = r := by
          rcases (show z.1 ≤ r by
              by_contra_h_2
              have := hs.2.2; grind).lt_or_eq with h | h
          · exact absurd (by rw [← hzpt z.1 rfl]; exact hH.open_mem _ (by
                                                      have := hs₁.2.1; grind) h) hzD
          omega
        have e : x = rayPt z (-1) (r - x.1) :=
          by grind
        grind
  · right
    have hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] 0, rayPt z (-(-σ)) s ∈ e := by
      grind
    by_cases hcut : C.model.IsCut F (p + t)
    · right
      rcases ht.lt_or_eq with ht0 | ht0
      · exact absurd hcut (not_cut_of_edge C hP hFam (by grind) hA ht0 hno)
      · subst ht0
        have hp1 : 1 ≤ p := by
          by_contra h0
          have hp0 : p = 0 := by omega
          subst hp0
          have h0 : C.model.W.sidePt 0 0 = C.slitTop := by
            rw [Chazelle.Chain.sidePt_zero]; rfl
          grind [Chain.slitTop]
        obtain ⟨h1, h2⟩ := auto vertex_cases C hP hFam _ hA hp1 hcut hno
        refine ⟨rfl, hp1, fun c hc hAc => by simpa using h1 c hc hAc, ?_⟩
        grind
    grind

end

end ChainModel

section Junction

variable (J : Merge.Junction)
