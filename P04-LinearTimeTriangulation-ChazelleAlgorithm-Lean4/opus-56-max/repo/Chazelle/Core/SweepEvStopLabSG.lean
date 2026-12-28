module

public import Chazelle.Core.SweepEvStopLab

/-!
# The sweep (WP-D), stage 2: the middle of a split tie with a partner ending on `C₂` (contract)

`SplitGapTask` (mathematics): in case G (`0 < rδ`), let two chords `e ≠ e'` of `F₂⁺` be attached
at the split vertex of the right stretch (the copy `(gW + rL1, 0)` of the top `u` of `C₂`), `e`
also attached on the `C₁` part, `e'` also attached at a point `Y ≠ u` of the open right stretch (a
second point of `C₂` at the height of `u`: no `TopStrict`).  Then the region `G` on the same side
of both (the middle region of the tie) has a gap label (`GapLab`), as a label (`RLabel`) or a
virtual label (`VLabel`).

Intended proof: `e'` is an augmented chord of `C₂` (`partner_cases`), horizontal at the height
of `u` from `u` to `Y`; the points just above (below) it near `u` lie on one side of the slit of
`C₂` (`copy_facts`, `split_copy`, `other_copy_not_cut`) and form, with the points just beyond `Y`,
a connected set above the top height avoiding the chords of `S₂` (all at heights `≤ u.2`); so the
region of `S₂` faced just after `Y` (or just before, by the direction of the walk edge) in the
walk of `C₂` is faced along the slit — a gap label — and `G` is faced at `Y` in the walk of `C`
(`rlabel_after2` / `rlabel_before2`).
-/

namespace Chazelle.Core.SweepEv

open Set Sweep

@[expose] public section

/-- **Task SG (mathematics): the middle region of a split tie with a partner ending on `C₂`.** -/
def SplitGapTask : Prop :=
  ∀ (J : Merge.Junction) (Q : Polygon) (S₂ : Set (Set Point)), J.P.Simple →
    J.right.model.ChordFamily Q S₂ → J.whole.model.ChordFamily Q (J.F₂plus S₂) →
    0 < J.rδ →
    ∀ e ∈ J.F₂plus S₂, ∀ e' ∈ J.F₂plus S₂, e' ≠ e →
    J.whole.model.W.SideAttach e ((gW J + J.rL1) % J.whole.model.W.n) 0 →
    J.whole.model.W.SideAttach e' ((gW J + J.rL1) % J.whole.model.W.n) 0 →
    (∃ (q : ℕ) (s : ℝ), J.whole.model.W.SideAttach e q s ∧ (Lst J : ℝ) ≤ J.oW (q + s)) →
    (∃ (q : ℕ) (s : ℝ), J.whole.model.W.SideAttach e' q s ∧
      J.whole.model.W.sidePt q s ≠
        J.whole.model.W.sidePt ((gW J + J.rL1) % J.whole.model.W.n) 0 ∧
      0 < J.oW (q + s) ∧ J.oW (q + s) < Lst J) →
    ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → ∀ G ∈ J.whole.model.regions (J.F₂plus S₂),
      J.whole.model.SideOf ρ e G → J.whole.model.SideOf ρ e' G →
      ∃ Vg, J.GapLab S₂ Vg ∧ (J.RLabel S₂ G Vg ∨ VLabel J S₂ G Vg)

attribute [grind =] SplitGapTask
