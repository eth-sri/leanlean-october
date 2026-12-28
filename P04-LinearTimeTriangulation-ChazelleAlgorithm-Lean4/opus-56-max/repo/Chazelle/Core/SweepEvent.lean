module

public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepQuery
public import Chazelle.Core.Facts2

/-!
# The sweep (WP-D), part 7: events (lemma (E), the local cases)

The sweep walks the part of the walk of `C = J.whole` outside the right stretch (the `C₁` part)
and keeps a label (a region of `S₂`) for the current region of `F₂⁺`.  When it crosses a chord `e`
of `F₂⁺` attached on the `C₁` part, the new region is on the other side of `e`:

* `label_above`, `label_below` (**transition across a fused chord**): if `e` is the chord of the
  fusion contained in `c ∈ S₂`, attached at a position of the right stretch (at the endpoint of `c`
  on `C₂`) where no other chord of `F₂⁺` is attached, the region of `F₂⁺` above (below) `e` has as
  label the region of `S₂` above (below) `c` — the region recorded as `up`/`dn` of `c` in the
  normal form of `S₂` (`ChordSidesOK`).
* `no_label_of_bracket` (**brackets**): a region faced between the two attachments of a chord of
  `F₂⁺` whose both attachments lie on the `C₁` part (on the side away from the right stretch) has
  no label: no query in it sees `C₂` (`query_right`), so the sweep need not know a label there.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft freeIn regionsIn sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace Sweep

section Bracket

variable {G e : Set Point} {pa pb px : ℕ} {ta tb tx : ℝ}

variable (J : Merge.Junction)

/-- **Brackets have no label.**  Let a chord `e` of `F₂⁺` be attached at two positions of the
`C₁` part (offsets from the base of the right stretch at least the length of the stretch), and let
a non-cut position inside a walk edge, strictly between them in offsets, face the region `G`.
Then `G` has no label. -/
theorem no_label_of_bracket (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂)
    (hA : J.whole.model.W.SideAttach e pa ta) (hB : J.whole.model.W.SideAttach e pb tb)
    (hAB : J.whole.model.W.sidePt pa ta ≠ J.whole.model.W.sidePt pb tb)
    (hAo : ((J.rL1 + J.rL2 : ℕ)) ≤
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pa + ta))
    (hBo : ((J.rL1 + J.rL2 : ℕ)) ≤
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb))
 (hpx : px < J.whole.model.W.n) (htx : tx ∈ Ioo 0 1)
    (hcx : ¬ J.whole.model.IsCut (J.F₂plus S₂) (px + tx))
    (hfx : J.whole.model.Faces px tx G)
    (hbtw : Btw (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pa + ta))
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb))
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (px + tx))) :
    ∀ V, ¬ J.RLabel S₂ G V := by
  rintro_V
  set g := 6 + J.whole.tpos J.m₁ with hgdef
  apply_eq_iff_not_separates
  obtain_a0
  have hyrl : d + t < ((J.rL1 + J.rL2 : ℕ)) := by
    have_d
    grind
  grind [sideInArc, Btw, off]

end Bracket

/-! ## Transition across a fused chord -/

section Transition

variable (J : Merge.Junction)

/-- Two regions containing the points just above (below) an open point of a chord are equal. -/
theorem region_eq_of_side {M : Model} {F : Set (Set Point)} {U U' : Set Point}
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) {z : Point} {τ : ℝ}
    (h : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ U)
    (h' : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ U') : U = U' := by
  obtain ⟨δ, h1, h2⟩ := (h.and h').exists
  rw [Chazelle.Chain.regionsIn_eq_component hU h1, Chazelle.Chain.regionsIn_eq_component hU' h2]

/-- A region containing the points just above (below) a point of a chord in the domain touches
the chord (it is an exit chord of the region). -/
theorem touches_of_side {D : Set Point} {c U : Set Point} {z : Point} (hz : z ∈ c) (hzD : z ∈ D)
    {τ : ℝ} (h : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ U) :
    Chazelle.Chain.TouchesIn D c U := by
  refine ⟨z, by grind, ?_⟩
  exact mem_closure_of_tendsto (by
      have := ((show Continuous (fun δ : ℝ => ((z.1, z.2 + τ * δ) : Point)) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      grind) h
