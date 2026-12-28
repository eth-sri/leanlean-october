module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopTasks

/-!
# The sweep (WP-D), stage 2: the fixed facts, conversions, the attachment at the origin (RAM)

* `Fx`: the facts of the fixed registers used by stage 2 (`EvEnv.fx`);
* `convR_irs`, `convL_irs`: a position of the model of `C₂` (`C₁`) of the class of `convS` to a
  position of the model of `C` with the same point and parameter;
* `stA`: the origin's position in `M` and its arrival position there (`stA_irs`): the flag is
  the freeness of the direction, the position the attachment of the stop chord at its origin.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {pe po h kind k b : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **The fixed facts** at a configuration of the run steps. -/
structure Fx (P : Polygon) (W : ℕ) (J : Merge.Junction) (c : Config) : Prop where
  k : Consts c
  r40 : ∀ k, k < 5 → c.nreg (sw (40 + k)) = cstR J k
  r45 : ∀ k, k < 5 → c.nreg (sw (45 + k)) = cstL J k
  n1 : c.nreg (sw 33) = 2 * J.left.m + 7
  n2 : c.nreg (sw 34) = 2 * J.right.m + 7
  nw : c.nreg (sw 35) = 2 * J.whole.m + 7
  gw : c.nreg cGW = gW J
  mpk : MapK J c
  ctxW : ChainCtx P W c (sw 2) J.whole
  ctx2 : ChainCtx P W c (sw 21) J.right
  ctx1 : ChainCtx P W c CD₁ J.left

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

theorem EvEnv.fx (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) : Fx P W J c := by
  obtain ⟨H, -, hst⟩ := E.hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, h45, h33, h34, h35, -⟩ := hst
  have fix : ∀ i, i < 700 → c.nreg (sw i) = c₀.nreg (sw i) := fun i hi =>
    auto hI.hin
  refine ⟨E.hK.fix hI, by grind,
    by grind, by grind,
    by grind, by grind, E.gw' hI,
    E.hM.fix hI, E.ctxW' hI, E.ctx2' hI, E.ctx1' hI⟩

/-! ## Conversions -/

section
variable (hP : J.P.Simple) (hI : IInv W c₀ c) (hK : Consts c₀) (hfx : Fx P W J c)
  (hpe : pe ≠ cX ∧ pe ≠ cT ∧ pe ≠ cDd ∧ 240000 ≤ pe)
  (hpo : IScr po ∧ po ≠ cX ∧ po ≠ cT ∧ po ≠ cDd)
include hP hI hK hfx hpe hpo

/-- **A position of the model of `C₂` converted to the model of `C`.** -/
theorem convR_irs
    (hcl : PosClass J.right P.sheared ⟨c.nreg pe, h⟩) (hW : J.whole.model.W.n ≤ W) :
    IRS P W c₀ (convS (sw 40) (sw 34) pe po) c 22 (fun c' =>
      c'.nreg po < J.whole.model.W.n ∧
      J.whole.model.param P.sheared ⟨c'.nreg po, h⟩ =
        J.right.model.param P.sheared ⟨c.nreg pe, h⟩ ∧
      J.whole.model.pos P.sheared ⟨c'.nreg po, h⟩ =
        J.right.model.pos P.sheared ⟨c.nreg pe, h⟩ ∧
      (agreesOn r c' c, ¬ CvSet po r) ∧ c'.nmem = c.nmem) := by
  have hn₂ := cm_n J.right
  have hn := cm_n J.whole
  have g0 := auto hfx.r40 0
  have g1 := auto hfx.r40 1
  have g2 := auto hfx.r40 2
  have g4 := auto hfx.r40 4
  simp only [cstR, List.getD_cons_zero, List.getD_cons_succ] at g0 g1 g2 g4
  have hpen : c.nreg pe < c.nreg (sw 34) := by
    rw [hfx.n2]
    rcases hcl with (h | h) | ⟨-, h⟩ | ⟨h, -⟩ <;> grind <;> omega
  have hτ := tpos_lt J.right 0
  have hτw := tpos_lt J.whole J.m₁
  have hmm : J.whole.m = J.left.m + J.right.m := rfl
  rw [hn] at hW
  refine (convS_irs (Or.inl rfl) (Or.inr rfl) (by omega) hpo hI hK hpen
    (by grind [Fx.n2]) (by rw [hfx.n2]; omega)
    (by grind [Fx.nw]) (by grind [Fx.nw])).mono
    le_rfl ?_
  rintro c' ⟨hv, hr⟩
  have hS := sideConvR J hP
  have e1 : c.nreg (sw 40 + 1) = 6 + J.right.tpos 0 := g1
  have e2 : c.nreg (sw 40 + 2) = J.rL1 := g2
  have e4 : c.nreg (sw 40 + 4) = J.rδ := g4
  rw [g0, e1, e2, e4, hfx.n2, hfx.nw, ← hn₂, ← hn] at hv
  obtain ⟨a1⟩ := conv_pos hS P.sheared (e := c.nreg pe) (h := h) (by grind [PosClass])
  grind

/-- **A position of the model of `C₁` converted to the model of `C`.** -/
theorem convL_irs
    (hcl : PosClass J.left P.sheared ⟨c.nreg pe, h⟩) (hW : J.whole.model.W.n ≤ W) :
    IRS P W c₀ (convS (sw 45) (sw 33) pe po) c 22 (fun c' =>
      c'.nreg po < J.whole.model.W.n ∧
      J.whole.model.param P.sheared ⟨c'.nreg po, h⟩ =
        J.left.model.param P.sheared ⟨c.nreg pe, h⟩ ∧
      J.whole.model.pos P.sheared ⟨c'.nreg po, h⟩ =
        J.left.model.pos P.sheared ⟨c.nreg pe, h⟩ ∧
      (agreesOn r c' c, ¬ CvSet po r) ∧ c'.nmem = c.nmem) := by
  have hn₁ := cm_n J.left
  have hn := cm_n J.whole
  have g0 := auto hfx.r45 0
  have g1 := auto hfx.r45 1
  have g2 := auto hfx.r45 2
  have g4 := auto hfx.r45 4
  simp only [cstL, List.getD_cons_zero, List.getD_cons_succ] at g0 g1 g2 g4
  have hpen : c.nreg pe < c.nreg (sw 33) := by
    rw [hfx.n1]
    rcases hcl with (h | h) | ⟨-, h⟩ | ⟨h, -⟩ <;> grind <;> omega
  have hτ := tpos_lt J.left J.m₁
  have hτw := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have hmm : J.whole.m = J.left.m + J.right.m := rfl
  rw [hn] at hW
  refine (convS_irs (Or.inr rfl) (Or.inl rfl) (by omega) hpo hI hK hpen
    (by grind [Fx.n1]) (by rw [hfx.n1]; omega)
    (by grind [Fx.nw]) (by grind [Fx.nw])).mono
    le_rfl ?_
  rintro c' ⟨hv, hr⟩
  have hS := sideConvL J hP
  have e1 : c.nreg (sw 45 + 1) = 6 + J.left.tpos J.m₁ := g1
  have e2 : c.nreg (sw 45 + 2) = lL1 J := g2
  have e4 : c.nreg (sw 45 + 4) = J.lδ := g4
  rw [g0, e1, e2, e4, hfx.n1, hfx.nw, ← hn₁, ← hn] at hv
  obtain ⟨a1⟩ := conv_pos hS P.sheared (e := c.nreg pe) (h := h) (by grind [PosClass])
  grind

end

/-! ## The attachment at the origin -/

def oKd : ℕ := sw 4010
def oKk : ℕ := sw 4011
def oB : ℕ := sw 4012
def oNB : ℕ := sw 4013
def oPE : ℕ := sw 4014
def oPH : ℕ := sw 4015
def oXE : ℕ := sw 4018
def oF0 : ℕ := sw 4020

/-- **The origin's position in `M` and its arrival position** (direction code `oB`). -/
def stA : Stmt := convS (sw 40) (sw 34) oPE oXE ;; callArr (sw 2) oXE oPH oB oF0

/-- The registers `stA` writes (besides the oracle bands). -/
def StAW (r : ℕ) : Prop := CvSet oXE r ∨ (oF0 ≤ r ∧ r ≤ oF0 + 2)

attribute [grind =] oKd oKk oB oNB oPE oPH oXE oF0 StAW

set_option maxRecDepth 20000 in
theorem stA_irs (hP : J.P.Simple) (hNF : J.right.model.IsNF P.sheared N₂)
    (hI : IInv W c₀ c) (hK : Consts c₀) (hfx : Fx P W J c)
 (hok : StOK P J N₂ kind k b) (hb : c.nreg oB = b)
    (hpos : J.right.model.pos P.sheared ⟨c.nreg oPE, c.nreg oPH⟩ = J.stOrig P.sheared N₂ kind k b)
    (hcl : PosClass J.right P.sheared ⟨c.nreg oPE, c.nreg oPH⟩)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg oPE, c.nreg oPH⟩)
    (hW : J.whole.model.W.n ≤ W) (hroom : c.nreg ALLOC + 35029 ≤ W) :
    IRS P W c₀ stA c 35029 (fun c' => c'.nreg oF0 ≤ 1 ∧
      (c'.nreg oF0 = 1 ↔ J.whole.FreeAt (J.stOrig P.sheared N₂ kind k b) (dirOf b)) ∧
      (c'.nreg oF0 = 1 → c'.nreg (oF0 + 1) < J.whole.model.W.n ∧
        J.whole.model.ProperPos P.sheared P.n ⟨c'.nreg (oF0 + 1), c'.nreg (oF0 + 2)⟩ ∧
        Arrival J.whole.model.W (J.stOrig P.sheared N₂ kind k b) (-dirOf b)
          (c'.nreg (oF0 + 1))
          (J.whole.model.param P.sheared ⟨c'.nreg (oF0 + 1), c'.nreg (oF0 + 2)⟩)) ∧
      EFr StAW c c') := by
  obtain ⟨-, -, hay, hset, hwall⟩ := auto stOrig_facts
  set a := J.stOrig P.sheared N₂ kind k b with ha
  refine IRS.seq (K₂ := 35007) (convR_irs hP hI hK hfx
    ⟨by unfold oPE cX sw; omega, by unfold oPE cT sw; omega, by unfold oPE cDd sw; omega,
      by unfold oPE sw; omega⟩
    ⟨iscr_sw (by unfold oXE sw; omega) (by unfold oXE sw; omega), by unfold oXE cX sw; omega,
      by unfold oXE cT sw; omega, by unfold oXE cDd sw; omega⟩ hcl hW) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨hxn, hxpar, hxpos⟩
  have k1 : keeps c₁ c [oXE, cX, cT, cDd] :=
    by grind
  have_hA1
  have hH1 : c₁.nreg oPH = c.nreg oPH := by grind
  refine (callArr_irs hI₁ (auto hfx.ctxW.transport)
    (by grind) (by grind) hxn
    ⟨by rw [hH1, hxpar]; exact hpp.1, by rw [hH1, hxpar]; exact hpp.2.1,
      by rw [hH1]; exact hpp.2.2⟩ (by grind) (by omega)).mono le_rfl ?_
  rintro c' ⟨⟨hf1, hf2, hf3⟩, hr2⟩
  rw [show J.whole.model.pos P.sheared ⟨c₁.nreg oXE, c₁.nreg oPH⟩ = a by
      grind, show c₁.nreg oB = c.nreg oB by grind, hb] at hf2 hf3
  have hiff := freeAt_iff_arr J.whole hP (SweepStop.dirOf_cases' b) (show a ∈ J.whole.set ∨ (|a.1| = J.whole.radius ∧ |a.2| < J.whole.radius) by
      by_cases h1 : kind = 1
      · grind
      · exact Or.inl (J.right_set_subset (hset h1)))
  refine ⟨hf1, ⟨by grind, fun h => by grind⟩, hf2, ?_⟩
  grind [EFr]
