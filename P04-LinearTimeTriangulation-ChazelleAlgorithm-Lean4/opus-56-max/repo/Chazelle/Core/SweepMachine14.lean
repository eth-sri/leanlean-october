module

public import Chazelle.Core.SweepMachine13

/-!
# The sweep (WP-D), part 30: the abstract machine, the start of the `C₁` part

* `start_pt`: the first position of the left stretch is the shared vertex.
* `start_chord`: a chord of `F₂⁺` attached there is a shared chord (the RAM precomputes them).
* `afterOK_of_noncut_vertex`: at a vertex key without chords the label passes from the region
  before the key to the region after it (the start without shared chords, `valid_start`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open WalkEmbed

namespace Sweep

section Machine

variable (J : Merge.Junction)

/-- **The first position of the left stretch is the shared vertex.** -/
theorem start_pt (hP : J.P.Simple) :
    J.whole.model.W.sidePt
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + 0) % J.whole.model.W.n) 0 = J.shared := by
  rw [(corr_left0 J hP (empty_subset _) finite_empty).sidePt_eq (by rw [lL1_add_lL2]; unfold llen; have := J.one_le_m₁; grind) 0, Chazelle.Chain.sidePt_zero]
  unfold dq
  rw [ite_eq_left (by
    unfold lL1; have := J.one_le_m₁; have := tpos_lt J.left J.m₁
    grind), add_zero]
  have := walk_tour J.left J.m₁ 0 (by have := tpos_lt J.left J.m₁; omega)
  rw [add_zero] at this
  rw [this]
  exact tourV_left_zero J
