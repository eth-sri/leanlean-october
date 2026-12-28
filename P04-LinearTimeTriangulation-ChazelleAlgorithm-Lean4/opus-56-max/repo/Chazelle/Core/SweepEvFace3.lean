module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvFace2

/-!
# The sweep (WP-D), stages 2–3: the region faced at a walk vertex of `C₂` (task D1, RAM part 2)

`face`: the prefix `faceLoc` (spine answer `j`, the regions of the arcs at `j - 1`, `j`, `j + 1`,
the ends of the arc at `j`), the normalisation of both ends (`normS`), and the selection
`faceSel`: `fR := ` the region of the arc at `j`, replaced (before, `fA = 0`) by the region of the
arc at `j - 1` when the arc at `j` starts at the vertex `(fE, 0)`, or (after, `fA = 1`) by the
region of the arc at `j + 1` when it ends there (`face_before_eq`, `face_after_eq`, …).

**`faceTask : FaceTask`**, cost `30000 (TLR + 1)`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

/-! ## The selection -/

/-- `fR := src` if the position `(xe, xh)` (normalised) is the vertex `(fE, 0)`. -/
def faceChk (xe xh src : ℕ) : Stmt :=
  .ifLtN xe fE .skip (.ifLtN fE xe .skip (.ifLtN K0 xh .skip (block [.copyN fR src])))

/-- The selection of the answer. -/
def faceSel : Stmt :=
  block [.copyN fR lR1] ;; .ifLtN fA K1 (faceChk fSE fSH lR0) (faceChk fEE fEH lR2)

/-- **The procedure `face`.** -/
def face : Stmt :=
  faceLoc ;; normS (sw 21) fSE fSH fO ;; normS (sw 21) fEE fEH fO ;; faceSel

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem iscr_fR : IScr fR := by grind

section
variable (hI : IInv W c₀ c) (hk0 : c.nreg K0 = 0)
include hI hk0

theorem faceChk_irs {xe xh src : ℕ} :
    IRS P W c₀ (faceChk xe xh src) c 7 (fun c' =>
      c'.nreg fR = (if c.nreg xe = c.nreg fE ∧ c.nreg xh = 0 then c.nreg src else c.nreg fR) ∧
      keeps c' c [fR] ∧ c'.nmem = c.nmem) := by
  unfold faceChk
  by_cases h1 : c.nreg xe < c.nreg fE
  · refine (IRS.ifT h1 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩)).mono (by omega)
      fun _ h => h
    rwd [ite_eq_right]
  by_cases h2 : c.nreg fE < c.nreg xe
  · refine (IRS.ifF h1 (IRS.ifT h2 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))).mono
      (by omega) fun _ h => h
    rwd [ite_eq_right]
  by_cases h3 : c.nreg K0 < c.nreg xh
  · refine (IRS.ifF h1 (IRS.ifF h2 (IRS.ifT h3 (IRS.skip (K := 0) hI ⟨?_, fun _ _ => rfl, rfl⟩))))
      |>.mono (by omega) fun _ h => h
    rwd [ite_eq_right]
  · refine (IRS.ifF h1 (IRS.ifF h2 (IRS.ifF h3 (IRS.block [.copyN fR src] hI
      ⟨iscr_fR, trivial⟩)))).mono (by simp) ?_
    rintro_c_2
    · simp only [regB, regI, upd, ite_true]
      grind
    · simp only [regB, regI, upd, ite_eq_right hr]

theorem faceSel_irs :
    IRS P W c₀ faceSel c 10 (fun c' =>
      c'.nreg fR = (if c.nreg fA < c.nreg K1 then
          (if c.nreg fSE = c.nreg fE ∧ c.nreg fSH = 0 then c.nreg lR0 else c.nreg lR1)
        else (if c.nreg fEE = c.nreg fE ∧ c.nreg fEH = 0 then c.nreg lR2 else c.nreg lR1)) ∧
      keeps c' c [fR] ∧ c'.nmem = c.nmem) := by
  refine (IRS.seq (IRS.block [.copyN fR lR1] hI ⟨iscr_fR, trivial⟩) ?_).mono (K := 1 + (7 + 2))
    (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have v1 : c₁.nreg fR = c.nreg lR1 := by
    rw [hc1]; simp only [regB, regI, upd, ite_true]
  have o1 : keeps c₁ c [fR] := by
    intro r hr; rw [hc1]; simp only [regB, regI, upd, ite_eq_right hr]
  by_cases hA : c₁.nreg fA < c₁.nreg K1
  · refine (IRS.ifT hA (auto faceChk_irs)).mono le_rfl ?_
    grind
  · refine (IRS.ifF hA (auto faceChk_irs)).mono le_rfl ?_
    grind

end

/-! ## The task -/

set_option maxRecDepth 20000 in
theorem face_cost (L : ℕ) : faceLocK L + (11015 + (11015 + 10)) ≤ 30000 * (L + 1) := by
  grind

set_option maxRecDepth 20000 in
theorem face_room1 {a L W : ℕ} (h : a + 30000 * (L + 1) ≤ W) : a + faceLocK L ≤ W := by
  grind
