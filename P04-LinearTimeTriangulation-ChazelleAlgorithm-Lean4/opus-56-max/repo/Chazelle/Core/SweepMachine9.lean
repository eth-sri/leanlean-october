module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine8

/-!
# The sweep (WP-D), part 25: the abstract machine, the rule for a fused chord

* `endpoint_attach`: an admissible chord of `C` is attached at a position of each of its ends.
* `stretch_decomp`: a position of the open right stretch is `(g + d, t)` with `d < L` and
  `(t = 0 → d ≠ 0)`.
* `sideLabel_piece` (**the rule for a fused chord**, design §9.4): the chord seen from an endpoint
  `a` of a chord `c ∈ S₂` (on `C₂`, neither the shared vertex nor the top of `C₂`) has, on each side
  `ρ`, the side label of the region of `S₂` on the side `ρ` of `c` (read from the `up`/`dn` field of
  the record of `c`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

/-- **An admissible chord is attached at a position of each of its ends.** -/
theorem endpoint_attach {M : Model} (hM : WalkAx M) {e : Set Point} (he : e ∈ M.Adm) {x : Point}
    (hx : x ∈ e) (hxD : x ∉ M.D) :
    ∃ p t, M.W.SideAttach e p t ∧ M.W.sidePt p t = x := by
  obtain ⟨a, b, -, hcab, -, hopen, ⟨⟨pa⟩, -⟩, ⟨⟨pb⟩, -⟩⟩ := hM.ends e he
  by_cases hxa : x = a
  · grind
  · rw [hcab] at hx
    have := auto seg_end
    grind

section Machine

variable (J : Merge.Junction)

/-- **A position of the open right stretch** is `(g + d, t)` with `d < L`, and `d ≠ 0` at a vertex. -/
theorem stretch_decomp (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {p : ℕ}
    (hp : p < J.whole.model.W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h0 : 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t))
    (hL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
      ((J.rL1 + J.rL2 : ℕ))) :
    ∃ d, d < J.rL1 + J.rL2 ∧ (t = 0 → d ≠ 0) ∧
      p = (6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n := by
  obtain ⟨hpd, hoff⟩ := auto (auto corr_right0 J).decomp
  set d := dOf J.whole.model.W.n (6 + J.whole.tpos J.m₁) p
  rw [hoff] at h0 hL
  refine ⟨d, ?_, fun ht => ?_, hpd.symm⟩
  · have_d_2
    exact_mod_cast this
  · rw [ht, add_zero] at h0
    intro hd; rw [hd] at h0; grind
