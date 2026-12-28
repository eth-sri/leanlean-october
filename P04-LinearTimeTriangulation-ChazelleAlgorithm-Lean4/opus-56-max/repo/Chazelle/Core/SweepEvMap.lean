module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStep

/-!
# The sweep (WP-D), stage 3: the `C₁` part of the walk of `C` read in the walk of `C₁`

The `C₁` part of the walk of `M = chainModel J.whole` (offsets `[Lst, n)` from `gW`) is the walk of
`M₁ = chainModel J.left` read from the vertex `b₁` (`= g₁ = 6 + tpos C₁ m₁`, except `2m₁ + 6`
when the box block of `M` precedes the left stretch, case `Lst < lOff`), for `E₁` steps; the
position at `b₁`-offset `d` corresponds to the offset `Lst + ψ d` of `M` (`ψ` is the identity
except in the left case G, where the box block of `M₁` is a gap `[lL1, lL1 + 7]` whose two ends are
the split vertex).  `MValid d t`: the position has a counterpart and its point is not `v`.

* `map_sound`: a genuine hit of the model of `C₁` arriving at such a position (which is the hit of
  `C`) gives the chord of `C` attached at the corresponding position of `M`, at offset
  `Lst + ψ d + t`;
* `map_complete`: conversely, a chord of `C` seen from `a` (not above the top of `C₁`) whose far
  attachment lies beyond the start (not at `v`) is a genuine hit of the model of `C₁`, arriving at
  a valid position that corresponds to the attachment.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Visibility (rayPt)
open WalkEmbed

namespace Sweep

section Map

variable (J : Merge.Junction)

/-- The first vertex of the walk of `C₁` read along the `C₁` part. -/
noncomputable def b₁ : ℕ := if Lst J < lOff J then 2 * J.left.m + 6 else 6 + J.left.tpos J.m₁

/-- The number of steps of the walk of `C₁` read along the `C₁` part. -/
noncomputable def E₁ : ℕ := J.whole.model.W.n - Lst J + J.lδ

/-- The `C₁`-part offset (beyond `Lst`) of the `b₁`-offset `d`. -/
noncomputable def ψ (d : ℕ) : ℕ :=
  if 0 < J.lδ ∧ lL1 J < d then (if d < lL1 J + J.lδ then lL1 J else d - J.lδ) else d

/-- The walk edge of `M` at the `C₁`-part offset of `d`. -/
noncomputable def mEdge (d : ℕ) : ℕ := (gW J + (Lst J + ψ J d)) % J.whole.model.W.n

/-- A `b₁`-offset `d` and parameter `t` of the walk of `C₁` with a counterpart on the `C₁` part,
whose point is not the shared vertex. -/
def MValid (d : ℕ) (t : ℝ) : Prop :=
  d < E₁ J ∧ ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ) ∧ ¬ (0 < J.lδ ∧ d = lL1 J ∧ t ≠ 0) ∧
    (t = 0 → J.left.model.W.sidePt ((b₁ J + d) % J.left.model.W.n) 0 ≠ J.shared)

/-! ## The cases -/

theorem vtx_tpos' (C : Chain) {k : ℕ} (hk : k ≤ C.m) :
    C.model.W.vtx (6 + C.tpos k) = C.vertex k := by
  have hn := cm_n C
  have hτ := tpos_lt C k
  have := auto walk_tour C k 0
  rwd [Nat.add_zero, Nat.mod_eq_of_lt] at this
  rw [this]
  unfold Chain.tourV
  rwd [Nat.add_zero, Nat.mod_eq_of_lt]
  grind

theorem Lst_rlen : Lst J = rlen J := rL1_add_rL2 J

/-- When `v` is the top of `C` it is the top of `C₁`, at the tour position `0` of `C₁`, and the left
correspondence has no gap. -/
theorem nvt_left (hP : J.P.Simple) (hv : ¬ VNotTop J) :
    J.left.tpos J.m₁ = 0 ∧ J.lδ = 0 ∧ lL1 J = 2 * J.m₁ ∧ lL2 J = 0 ∧ llen J = 2 * J.m₁ := by
  have htop := left_top_eq J hv
  have_hm1_2
  have hk : J.left.topIdx = J.m₁ := by
    exact auto J.left.sideVertex_inj hP J.left.topIdx_le
  have h1 := J.one_le_m₁
  have hτ : J.left.tpos J.m₁ = 0 := by
    unfold Chain.tpos bS Chain.sideS
    rw [hk, hm1]
    split_ifs
    · rw [show J.m₁ + 2 * J.m₁ - J.m₁ = 2 * J.m₁ by omega, Nat.mod_self]
    · rw [show J.m₁ + 2 * J.m₁ - (2 * J.m₁ - J.m₁) = 2 * J.m₁ by omega, Nat.mod_self]
  have_hm
  have hA : ¬ 2 * J.whole.m - J.whole.tpos (J.m₁ + 2 * J.m₂) < 2 * J.m₁ := by
    rw [tpos_second J]
    rcases vtop_cases J hv with h | h
    · rw [h, zero_add, auto Nat.mod_eq_of_lt]
      omega
    · rw [h, Nat.mod_self]; omega
  grind [llen, lL2, Merge.Junction.lδ, lL1]

/-- Case b: the box block of `M` precedes the left stretch. -/
theorem caseB_facts (hlt : Lst J < lOff J) :
    ¬ VNotTop J ∧ lOff J = Lst J + 7 ∧ J.whole.tpos J.m₁ + 2 * J.m₂ = 2 * J.whole.m ∧
      Lst J = 2 * J.m₂ := by
  have hτ := tpos_lt J.whole J.m₁
  have_hm
  rw [Lst_rlen, lOff_eq] at *
  grind [VNotTop, rlen]

/-- Case c: `v` is the top of `C` and the box block of `M` follows the left stretch. -/
theorem caseC_facts (hv : ¬ VNotTop J) (hle : ¬ Lst J < lOff J) :
    J.whole.tpos J.m₁ = 0 ∧ lOff J = Lst J ∧ Lst J = 2 * J.m₂ := by
  have hτ := tpos_lt J.whole J.m₁
  have_hm
  have h2 := J.right.one_le
  have_hm2_2
  have hc := vtop_cases J hv
  rw [Lst_rlen, lOff_eq] at *
  grind [rlen]

/-- The base of the left stretch is `gW + lOff`. -/
theorem gL_eq : (gW J + lOff J) % J.whole.model.W.n = 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) := by
  have_hn_6
  have_hτ
  unfold gW lOff
  exact auto add_dOf

/-- The walk edge of the left stretch at `d` is the edge at offset `lOff + d`. -/
theorem left_edge_eq (d : ℕ) :
    (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n =
      (gW J + (lOff J + d)) % J.whole.model.W.n := by
  rw [← gL_eq J, ← add_assoc, Nat.mod_add_mod]
