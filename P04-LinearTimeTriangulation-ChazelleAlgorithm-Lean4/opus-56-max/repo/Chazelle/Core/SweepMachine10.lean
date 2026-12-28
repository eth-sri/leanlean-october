module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine9

/-!
# The sweep (WP-D), part 26: the abstract machine, the region of a query ray

A query ray leaves its walk position into the left sector.  When it does not run along a chord of
the family, it starts in a region `U`, which is the region faced just after the position (non-cut
key, or cut walk vertex turning counterclockwise from the next walk edge) or just before it (cut
walk vertex turning clockwise from the previous edge) — so the machine's label for that region
answers the query (`answer_of_label_gen`).

* `afterFaces_of_arc`, `beforeFaces_of_arc_end`: arcs face their region just after a key inside
  or at their start, and just before their end.
* `leave_region`: the region of the ray and the side on which it is faced.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace Sweep

variable {F : Set (Set Point)} {U : Set Point} {l r t σ : ℝ} {p : ℕ}

variable {M : Model}

/-- **An arc faces its region just after a key inside it** (or at its start). -/
theorem afterFaces_of_arc
    (harc : M.IsArc F U l r) (hp : p < M.W.n) (ht0 : 0 ≤ t)
    (hin : ∀ᶠ s in 𝓝[>] 0, sideInArc l r (p + t + s)) : AfterFaces M p t U := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hin
  refine ⟨δ, hδ, fun s hs0 hs1 hs2 => ?_⟩
  exact harc.2.2.2.2.2.2 p (t + s) hp (by linarith) hs2 (by rw [← add_assoc]; exact hsub ⟨hs0, hs1⟩)

/-- **An arc faces its region just before its end at a walk vertex.** -/
theorem beforeFaces_of_arc_end
    (hp : p < M.W.n) (hp1 : 1 ≤ p) (harc : M.IsArc F U l (p + 0)) (hlr : l ≠ p + 0) :
    BeforeFaces M p 0 U := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (sideInArc_before_end hlr)
  refine ⟨min δ 1, lt_min hδ one_pos, by grind, fun _ s hs0 hs1 => ?_⟩
  have hs2 : s < 1 := by grind
  rw [prev_mod hp hp1]
  refine_2
  rw [show ((p - 1 : ℕ)) + (1 - s) = p + 0 - s by
      rw [Nat.cast_sub hp1]; grind]; exact hsub ⟨hs0, by grind⟩

section ChainModel

variable (C : Chain)

/-- **The region of a query ray off the chords**: the ray from the point of the position `(p, t)`
into its left sector, along no chord of the family, starts in a region `U`, faced just after the
position (a non-cut key, or a cut vertex turning counterclockwise from the next walk edge) or just
before it (a cut vertex turning clockwise from the previous walk edge). -/
theorem leave_region (hP : C.P.Simple) {Q : Polygon}
    (hFam : C.model.ChordFamily Q F) {z : Point} (hσ : σ = 1 ∨ σ = -1)
 (hp : p < C.model.W.n) (ht : 0 ≤ t) (ht1 : t < 1)
    (hpt : C.model.W.sidePt p t = z) (hsec : sideLeft C.model.W p t (rayPt z σ 1))
    (hzR : |z.2| < C.radius)
    (hno : ∀ e ∈ F, ¬ ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e) :
    ∃ U ∈ C.model.regions F, (∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ U) ∧
      ((¬ C.model.IsCut F (p + t) ∧ AfterFaces C.model p t U) ∨
        (t = 0 ∧ 0 < sideCross (C.model.W.vtx ((p + 1) % C.model.W.n) -
            C.model.W.vtx p) ((σ, 0)) ∧ AfterFaces C.model p t U) ∨
        (t = 0 ∧ 0 < sideCross ((σ, 0)) (C.model.W.vtx
            ((p + C.model.W.n - 1) % C.model.W.n) - C.model.W.vtx p) ∧
          BeforeFaces C.model p t U)) := by
  have hGM : C.model.GoodModel := Or.inl (by grind)
  have hsec' : sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ 1) := by
    grind
  by_cases hcut : C.model.IsCut F (p + t)
  · rcases leave_cases C hP hFam hσ hp ht ht1 hpt hsec hzR with ⟨e, he, -, hev⟩ | hnc |
        ⟨rfl, hp1, hnot, hcr⟩
    · grind
    · grind
    · obtain ⟨c, hc, p', t', hAc, hkey⟩ := hcut
      obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hAc.2.1 hAc.2.2.1 le_rfl one_pos hkey.symm
      obtain ⟨U, V, l, r, hU, hV, -, harcU, harcV, -⟩ := (FactsChain.walkAx C hP).attach_face hFam.2.1 hFam.1 hc hAc
      have hnot' : ∀ c ∈ F, C.model.W.SideAttach c p' 0 →
          ∀ᶠ s in 𝓝[>] 0, rayPt (C.model.W.sidePt p' 0) σ s ∉ c := by
        grind
      rcases hcr with hcr | hcr
      · have hray := ray_mem_region_after hGM hFam hU hp harcU hc hAc hσ hsec' hnot' hcr
        rw [hpt] at hray
        refine ⟨U, hU, hray, Or.inr (Or.inl ⟨rfl, hcr, ?_⟩)⟩
        exact afterFaces_of_arc harcU hp le_rfl
          (WalkAx.eventually_after_start (WalkAx.arc_cuts ⟨c, hc⟩ harcU).2.2)
      · have hray := auto ray_mem_region_before
        rw [hpt] at hray
        exact ⟨V, hV, hray, Or.inr (Or.inr ⟨rfl, hcr,
          beforeFaces_of_arc_end hp hp1 harcV (WalkAx.arc_cuts ⟨c, hc⟩ harcV).2.2⟩)⟩
  · -- a non-cut key: the arc around it
    obtain ⟨U, hU, l, r, harc, hin⟩ := exists_arc_around hGM hFam (by
        by_contra hle
        have_hp0
        have h0 : C.model.W.sidePt 0 0 = C.slitTop := by
          rw [Chazelle.Chain.sidePt_zero]; rfl
        grind [Chain.slitTop]) hcut
    have hray := auto ray_mem_region_of_arc
    rw [hpt] at hray
    exact ⟨U, hU, hray, Or.inl ⟨hcut, afterFaces_of_arc harc hp ht (sideInArc_eventually_add hin)⟩⟩
