module

public import Chazelle.Core.SweepPrimJun
public import Chazelle.Core.SweepLabelJG
public import Chazelle.Core.SweepLabelJL0

/-!
# Sweep RAM primitives (WP-D2), part 12: index conversions along a junction

With the constants of `junConst`, the conversions of design-merge-v2 §9.1 are index arithmetic
(design §9.6 item 5):

* `corrR`/`corrL` (offset `d` of a stretch of `M` to the walk index of `M₂`/`M₁`):
  `(g' + dq L1 δ d) mod n'` — `dqP`, then `modAdd`;
* `wholePos` (offset `d` to the walk index of `M`): `(g + d) mod n` — `modAdd`;
* the inverse direction (a walk index `p'` of `M₂`/`M₁` to its offset, and back to `M`):
  `(p' + n' - g') mod n'` — `modSub`, then `dqInv` (which also detects the box gap `δ > 0`).

Each is a standalone procedure writing only band `bLocate` (inputs `50201 … 50203`, outputs
`50210`, `50211`), with a `Meets` contract whose postcondition is the arithmetic value.  The
geometric meaning is `Sweep.Corr.sidePt_eq`, `attach_iff`, `faces_iff`, `off_M`, `off_M₂` of the
correspondences `Sweep.corr_right` and `Sweep.corr_left` (`corrR_sidePt`, `corrL_sidePt` restate
the first for the junction).  `boxTwin`: a position on a vertical side of the box is the same
position in both chain models (`boxTwin_pos`: equal radii give equal walks there).
-/

namespace Chazelle.Core.SweepPrim

@[expose] public section

variable {d e : ℕ}

/-- The registers the index procedures write. -/
def Bidx (r : ℕ) : Bool := decide (50100 ≤ r ∧ r < 50110) || decide (50210 ≤ r ∧ r < 50212)

attribute [grind =] Bidx

/-! ## `(a + b) mod n` -/

/-! ## `(p + n - g) mod n` -/

/-! ## The offset of the other walk: `dq` and its inverse -/

/-! ## The geometric meaning -/

section
variable (J : Merge.Junction) (hP : J.P.Simple)
include hP

/-- **`corrR`**: the walk point at offset `d` of the right stretch of `M` is the walk point of
`M₂` at `dq rL1 rδ d` from its base. -/
theorem corrR_sidePt
    (hd : d < J.rL1 + J.rL2) (t : ℝ) :
    J.whole.model.W.sidePt ((6 + J.whole.tpos J.m₁ + d) %
        J.whole.model.W.n) t =
      J.right.model.W.sidePt ((6 + J.right.tpos 0 +
        Sweep.dq J.rL1 J.rδ d) % J.right.model.W.n) t :=
  (Sweep.corr_right0 J hP (S₂ := ∅) (Set.empty_subset _) Set.finite_empty).sidePt_eq hd t

/-- **`corrL`**: the walk point at offset `d` of the left stretch of `M` is the walk point of
`M₁` at `dq lL1 lδ d` from its base. -/
theorem corrL_sidePt
    (hd : d < Sweep.lL1 J + Sweep.lL2 J) (t : ℝ) :
    J.whole.model.W.sidePt ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) %
        J.whole.model.W.n) t =
      J.left.model.W.sidePt ((6 + J.left.tpos J.m₁ +
        Sweep.dq (Sweep.lL1 J) J.lδ d) % J.left.model.W.n) t :=
  (Sweep.corr_left0 J hP (S₁ := ∅) (Set.empty_subset _) Set.finite_empty).sidePt_eq hd t

end

/-- **`boxTwin`**: on the vertical sides of the box (walk edges `1` and `3`) two chain models with
the same box have the same positions. -/
theorem boxTwin_pos {C₁ C₂ : Chain} (hR : C₁.radius = C₂.radius) (he : e = 1 ∨ e = 3)
    (Q : Polygon) (h : ℕ) :
    C₁.model.wa e = C₂.model.wa e ∧ C₁.model.wb e = C₂.model.wb e ∧
      C₁.model.param Q ⟨e, h⟩ = C₂.model.param Q ⟨e, h⟩ ∧
      C₁.model.pos Q ⟨e, h⟩ = C₂.model.pos Q ⟨e, h⟩ := by
  have ha : C₁.model.wa e = C₂.model.wa e := by
    simp only [Model.wa]
    rcases he with rfl | rfl
    · rw [show C₁.model.W = C₁.sideWalk C₁.sideBeta from rfl,
        show C₂.model.W = C₂.sideWalk C₂.sideBeta from rfl, C₁.sideWalk_vtx_one,
        C₂.sideWalk_vtx_one, hR]
    · rw [show C₁.model.W = C₁.sideWalk C₁.sideBeta from rfl,
        show C₂.model.W = C₂.sideWalk C₂.sideBeta from rfl, C₁.sideWalk_vtx_three,
        C₂.sideWalk_vtx_three, hR]
  have hb : C₁.model.wb e = C₂.model.wb e := by
    simp only [Model.wb]
    rwd [show C₁.model.W = C₁.sideWalk C₁.sideBeta from rfl,
      show C₂.model.W = C₂.sideWalk C₂.sideBeta from rfl,
      C₁.sideWalk_mod_small,
      C₂.sideWalk_mod_small]
    rcases he with rfl | rfl
    · rw [C₁.sideWalk_vtx_two, C₂.sideWalk_vtx_two, hR]
    · rw [C₁.sideWalk_vtx_four, C₂.sideWalk_vtx_four, hR]
  grind [Model.pos, Model.param]
