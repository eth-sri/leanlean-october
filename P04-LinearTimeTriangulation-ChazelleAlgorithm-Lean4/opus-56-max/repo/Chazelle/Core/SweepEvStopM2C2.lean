module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopM2C

/-!
# The sweep (WP-D), stage 2: the candidate of `C₂` of a stop origin (task M2, part 2)

`m2c_lh_irs`: the local hit in the model of `C₂` from a position `(e, h)` (setting `lE, lH, lD`,
then `lhSave` into `r2F`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {e h r : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}
variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
include E hI

theorem m2c_nr :
    c.nreg (sw 34) = 2 * J.right.m + 7 := by
  rw [auto hI.hin]
  obtain ⟨H, -, hst⟩ := E.hst
  exact hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 20000 in
/-- **The local hit of `C₂` from a position** `(e, h)`, saved at `r2F`. -/
theorem m2c_lh_irs
    (hM : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c)
    (he : e ≠ lE ∧ e ≠ lH) (hh : h ≠ lE) (hb : c.nreg oB ≤ 1)
    (hxe : c.nreg e < J.right.model.W.n)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hcl : PosClass J.right P.sheared ⟨c.nreg e, c.nreg h⟩)
    (hy : |(J.right.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩).2| < J.right.radius)
    (hon : J.right.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩ ∈ J.right.set ∨
      |(J.right.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩).1| = J.right.radius)
    {Gd : Prop}
    (hGd : Gd → sideLeft J.right.model.W (c.nreg e)
        (J.right.model.param P.sheared ⟨c.nreg e, c.nreg h⟩)
        (rayPt (J.right.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩) (dirOf (c.nreg oB)) 1) ∧
      (J.right.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩).2 ≤ J.right.top.2)
    (hroom : c.nreg ALLOC +
      (3 + (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7)) ≤ W) :
    IRS P W c₀ (block (m2cSet e h) ;; lhSave sh gMD2 gCD2 (sw 4) (sw 34) r2F) c
      (3 + (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7)) (fun c' =>
      ResOK P J.right (J.right.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩)
        (dirOf (c.nreg oB)) Gd r2F c' ∧
      EFr (fun r => (r = lE ∨ r = lH ∨ r = lD) ∨ LHSW r2F r) c c') := by
  refine IRS.seq (IRS.block (m2cSet e h) hI (m2cSet_ok _ _ e h)) ?_
  rintro c₁ hI₁ - - hc1
  obtain ⟨vE, vH, vD, vo⟩ := m2cSet_val c.nmem c.nreg he hh
  have v1D : c₁.nreg lD = c.nreg oB := by rw [hc1]; omega
  have k1 : keeps c₁ c [lE, lH, lD] := fun q a b d => by
    rw [hc1]; grind
  have_hm1
  have_hA1
  refine (lhSave_irs E.hsh E.hBs E.hXl (by grind)
    (by grind) ((by grind))
    (by grind) (by grind) hI₁ E.hK E.hG
    E.hWh (auto MCtx.transport) E.hP E.hNF₂ E.hX E.hcap E.hOk₂ E.hsg₂ E.hdeg₂ (m2c_nr E hI₁) (by rw [hc1]; omega) (by rw [hc1]; omega)
    (by omega) hxe hpp hcl hy hon (Gd := Gd) (by grind)
    (by omega)).mono le_rfl ?_
  rintro c' ⟨hres, hfr⟩
  rw [v1D] at hres
  refine ⟨hres, EFr.trans ⟨by grind, by omega, by grind⟩
    (auto hfr.mono)⟩
  all_goals omega

end

theorem m2c_M2R_lh' (h : (r = lE ∨ r = lH ∨ r = lD) ∨ LHSW r2F r) : M2R r := by
  grind
