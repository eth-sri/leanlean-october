module

public import Chazelle.Auto
public import Chazelle.Core.SweepMachine16

/-!
# The sweep (WP-D), part 33: the abstract machine, wall pieces

A chord of `S₂` with an endpoint `b` on a box wall gives the wall piece `shoot J.whole b σ`
(precomputed stop).  Where the box of `C` lies decides its kind:

* `off_box`: the box positions of the walk of `C` (edges `0 … 5`) have offsets inside the open right
  stretch when the box lies in it (`rlen = 2 m₂ + 7`), and at least `L` otherwise;
* `sideLabel_sub` (the general rule for a chord inside a chord `c ∈ S₂`): if it is attached at a
  point of `C₂` other than the shared vertex and the top of `C₂`, or at a position inside a walk
  edge of the open right stretch, its side labels are the regions of `S₂` on the same side of `c`.
  This covers the fused chords, the wall pieces ending on `C₂`, and the wall pieces starting on a
  wall of the right stretch.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open WalkEmbed

namespace Sweep

section Machine

variable {c f V : Set Point} {tB ρ : ℝ}

variable (J : Merge.Junction)

/-- **The rule for a chord inside a chord of `S₂`** (fused chords and wall pieces): let `f ∈ F₂⁺`,
`f ⊆ c ∈ S₂`, be attached at a position `(pB, tB)` of the open right stretch which is not the
split vertex (for instance at a point of `C₂` other than the top of `C₂`, or inside a walk edge);
then its side labels are the regions of `S₂` on the same side of `c`. -/
theorem sideLabel_sub (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hc : c ∈ S₂)
    (hf : f ∈ J.F₂plus S₂) (hfc : f ⊆ c) {pB : ℕ}
    (hB : J.whole.model.W.SideAttach f pB tB)
    (h0 : 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB))
    (hL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hns : tB = 0 → J.whole.model.W.sidePt pB tB ≠ J.right.top)
 (hρ : ρ = 1 ∨ ρ = -1)
    (hV : V ∈ J.right.model.regions S₂) (hVs : J.right.model.SideOf ρ c V) :
    SideLabel J S₂ f ρ V := by
  obtain ⟨d, hd, hd0, hpd⟩ := stretch_decomp J hP hS₂.2.1 hS₂.1 hB.1 hB.2.1 hB.2.2.1 h0 hL
  have hns' := hns
  rw [hpd] at hB hns'
  exact sideLabel_fused J hP hS₂ hF hf hc hfc hd hB.2.1 hB.2.2.1 (by
      intro ht
      refine ⟨hd0 ht, fun hdr => ?_⟩
      apply hns' ht
      rw [ht, hdr]
      exact auto sidePt_split J hP hS₂.2.1 hS₂.1) hB hρ hV hVs
