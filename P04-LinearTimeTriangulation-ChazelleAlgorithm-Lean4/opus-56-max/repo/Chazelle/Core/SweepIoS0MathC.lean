module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0MathB

/-!
# The side-0 answer cases (sweep, `Side0MathSpec`), part 3: rays along a chord of `F₂⁺`

* `F₂plus_origin`: a chord of `F₂⁺` is the chord of `C` shot from the shared vertex, the top of
  `C₂`, or an end of a chord of `S₂` (into the chord);
* `along_end`: a ray from a point `z` off the domain along such a chord, `z` other than the
  origin, first hits `C` at the origin, in the direction opposite to the shot, and the shot ends
  at `z`;
* `arrival_of_attach`: a position at which a chord along the ray is attached is an arrival
  position of the reversed ray;
* `stopSet_eq`, `endOrigin_big`: the stop chord is the shot from its origin; the origin of an
  endpoint query out of range lies on the vertical line of the top of `C₂`.
-/

namespace Chazelle.Core.S0Math

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open Sweep

@[expose] public section

variable {e : Set Point} {z o : Point} {σ d t : ℝ} {p j : ℕ}

variable (J : Merge.Junction)

/-- **The origins of the chords of `F₂⁺`.** -/
theorem F₂plus_origin {S₂ : Set (Set Point)} (he : e ∈ J.F₂plus S₂) :
    ∃ o d, (d = 1 ∨ d = -1) ∧ J.whole.FreeAt o d ∧ e = J.whole.shoot o d ∧
      (o = J.shared ∨ o = J.right.top ∨
        ∃ c ∈ S₂, (d = 1 ∧ o = Merge.lend c) ∨ (d = -1 ∧ o = Merge.rend c)) := by
  rcases he with ((⟨c₀, hc₀, hfr, rfl⟩ | ⟨c₀, hc₀, hfr, rfl⟩) | ⟨σ, hσ, hfr, rfl⟩) |
      ⟨σ, hσ, hfr, rfl⟩
  · grind
  · grind
  · exact ⟨J.shared, σ, hσ, hfr, rfl, Or.inl rfl⟩
  · have_hv_5
    refine ⟨J.right.top, σ, hσ, ?_, ?_, by grind⟩
    · rwa [← hv]
    · rw [← hv]; rfl

/-- **A ray along a shot chord from its far end.** -/
theorem along_end (he : e ∈ J.whole.augChords)
    (hσ : σ = 1 ∨ σ = -1) (hd : d = 1 ∨ d = -1) (hzD : z ∉ J.whole.dom)
    (hoD : o ∉ J.whole.dom) (hzo : z ≠ o) (heo : e = J.whole.shoot o d)
    (hfo : J.whole.FreeAt o d) (hev : ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e) :
    rayPt z σ (J.whole.hitParam z σ) = o ∧ d = -σ ∧ rayPt o d (J.whole.hitParam o d) = z ∧
      0 < J.whole.hitParam z σ ∧ (∀ p ∈ e, p ∉ J.whole.dom → p = z ∨ p = o) ∧
      (∀ p ∈ e, p.2 = z.2) := by
  obtain ⟨y, l, r, hH, hy, hcd, -⟩ := Merge.augChords_spec he
  have hmem : ∀ p : Point, p ∈ e ↔ p.2 = y ∧ l ≤ p.1 ∧ p.1 ≤ r := by
    grind [hseg]
  have hlr := hH.lt
  have hends : ∀ p ∈ e, p ∉ J.whole.dom → p.1 = l ∨ p.1 = r := by
    intro p hp hpD
    obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
    rcases h2.lt_or_eq with h2 | h2
    · rcases h3.lt_or_eq with h3 | h3
      · exact absurd (by
          have := hH.open_mem p.1 h2 h3
          grind) hpD
      grind
    grind
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ' : 0 < δ := hδ
  have hray : ∀ s, 0 < s → s < δ → z.2 = y ∧ l ≤ z.1 + σ * s ∧ z.1 + σ * s ≤ r := by
    intro s h0 h1
    have := (hmem _).1 (hsub ⟨h0, h1⟩)
    grind
  have hzy := (hray (δ / 2) (by linarith) (by linarith)).1
  -- the side of `z`
  have hzlr : (σ = 1 ∧ z.1 = l) ∨ (σ = -1 ∧ z.1 = r) := by
    have hz1 : l ≤ z.1 ∧ z.1 ≤ r := by
      constructor
      · by_contra h
        push Not at h
        set s := min (δ / 2) ((l - z.1) / 2) with hs
        have_hs0
        have hs1 := min_le_left (δ / 2) ((l - z.1) / 2)
        have hs2 := min_le_right (δ / 2) ((l - z.1) / 2)
        have := (hray s hs0 (by linarith)).2.1
        rcases hσ with rfl | rfl <;> nlinarith
      · by_contra h
        set s := min (δ / 2) ((z.1 - r) / 2) with hs
        have_hs0
        have hs1 := min_le_left (δ / 2) ((z.1 - r) / 2)
        have hs2 := min_le_right (δ / 2) ((z.1 - r) / 2)
        have := (hray s hs0 (by linarith)).2.2
        rcases hσ with rfl | rfl <;> nlinarith
    have hs1 := min_le_left (δ / 2) ((r - l) / 2)
    have h := auto hray (min (δ / 2) ((r - l) / 2)) _ (by linarith)
    rcases auto hends z with h1 | h1 <;> rcases hσ with rfl | rfl
    all_goals grind
  have hoe : o ∈ e := by rw [heo]; exact origin_mem J
  have hoz1 : o.1 ≠ z.1 := by grind
  have hoend := hends o hoe hoD
  set τ := r - l with hτ
  have hwo : rayPt z σ τ = o := by
    grind
  have hT : J.whole.hitParam z σ = τ :=
    ((genuine_iff J.whole (by grind) hσ).1 (auto genuine_along_chord J.whole he _ hzD hσ (by linarith))).2
  -- the shot from the origin ends at `z`
  obtain ⟨hτo, hhD, -⟩ := auto Merge.hit_of_freeAt J.whole _ hd hfo
  have hhe : rayPt o d (J.whole.hitParam o d) ∈ e := by
    rw [heo]; exact Geometry.right_mem_segment _ _
  grind

/-- **An attachment of a chord along the ray is an arrival position of the reversed ray.** -/
theorem arrival_of_attach {W : Polygon}
    (hσ : σ = 1 ∨ σ = -1) (hA : W.SideAttach e p t) (hpt : W.sidePt p t = z)
    (hev : ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e) : Arrival W z (-σ) p t := by
  obtain ⟨hp, ht0, ht1, -, r, hr, hcl⟩ := hA
  refine ⟨hp, ht0, ht1, hpt, ?_⟩
  rw [neg_neg]
  obtain ⟨s, ⟨hse⟩, hs0⟩ := ((hev.and (Ioo_mem_nhdsGT hr)).and self_mem_nhdsWithin).exists
  have hdist := dist_rayPt z hσ hs0.le
  have h1 : sideLeft W p t (rayPt z σ s) := by
    grind
  rw [← hpt] at h1 ⊢
  exact (sideLeft_rayPt_iff W p t σ hs0 one_pos).1 h1

section
variable (Q : Polygon) (N : NF)

/-- **The stop chord is the shot from its origin.** -/
theorem stopSet_eq (kind k b : ℕ) :
    J.stopSet Q N kind k b = J.whole.shoot (SweepIo.stopOrig J Q N kind k b) (dirOf b) := by
  unfold Merge.Junction.stopSet SweepIo.stopOrig
  grind

/-- **The origin of an endpoint query out of range** is on the vertical line of the top of `C₂`
(the default chord record is the slit top). -/
theorem endOrigin_big (hj : N.nChords ≤ j / 2) :
    (J.endOrigin Q N j).1 = J.right.top.1 := by
  have hpos : J.right.model.pos Q ⟨0, 0 + 1⟩ = J.right.slitTop := by
    have hwa : J.right.model.wa 0 = J.right.slitTop := rfl
    have hwb : J.right.model.wb 0 = ((-J.right.radius, J.right.radius) : Point) := by
      show J.right.model.W.vtx ((0 + 1) % J.right.model.W.n) = _
      rfl
    grind [Chain.slitTop, Model.pos, Model.param]
  have hset : (N.chord (j / 2)).toSet J.right.model Q =
      hseg (Q.vtx 0).2 J.right.slitTop.1 J.right.slitTop.1 := by
    rw [show N.chord (j / 2) = ⟨0, 0, 0, 0, 0⟩ by
        exact auto List.getD_eq_default]
    unfold CRec.toSet CRec.lpos CRec.rpos
    grind
  unfold Merge.Junction.endOrigin
  split_ifs
  · rw [hset, Merge.lend_hseg le_rfl]; rfl
  · rw [hset, Merge.rend_hseg le_rfl]; rfl
