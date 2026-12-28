module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopRB

/-!
# The sweep (WP-D), stage 2: a local hit saved as a candidate (RAM)

`lhSave sh md cd nf nr F`: the local hit (`lhRun`) and the save of its result into `F … F + 6`
(`lhSave_irs`, post `ResOK`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {E md cd nf nr Fo : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **A local hit, saved** into `F … F + 6`. -/
def lhSave (sh : Stmt) (md cd nf nr F : ℕ) : Stmt :=
  lhRun sh md cd nf nr ;; block (saveL F)

/-- The registers of `lhSave` (besides the oracle bands). -/
def LHSW (F : ℕ) (r : ℕ) : Prop := LHR r ∨ (F ≤ r ∧ r ≤ F + 6)

attribute [grind =] LHSW

theorem lhSave_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {C : Chain} {N : NF}
    (hd : DR md) (hc : DR cd) (hn : DR nf) (hr : DR nr) (hFo : 244000 ≤ Fo ∧ Fo + 6 < 250000)
    (hI : IInv W c₀ c) (hK : Consts c₀) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hM : MCtx P W C N E md cd nf c) (hPs : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hX : X.holds P c₀.nmem (c₀.nreg (sw 10)) (c₀.nreg ALLOC))
    (hcap : c₀.nreg (sw 5) ≤ X.cap P c₀.nmem (c₀.nreg (sw 10)))
    (hOk : Ok P C.model)
    (hsg : C.model.Semigranular (N.F C.model P.sheared) (c₀.nreg (sw 5)))
    (hdeg : C.model.DegLe (N.F C.model P.sheared) (c₀.nreg (sw 6)))
    (hnr : c.nreg nr = 2 * C.m + 7) {x : WPos} (hxE : c.nreg lE = x.edge)
    (hxH : c.nreg lH = x.hgt) (hxD : c.nreg lD ≤ 1) (he : x.edge < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n x) (hcl : PosClass C P.sheared x)
    (hy : |(C.model.pos P.sheared x).2| < C.radius)
    (hon : C.model.pos P.sheared x ∈ C.set ∨
      |(C.model.pos P.sheared x).1| = C.radius)
    {Gd : Prop}
    (hGd : Gd → sideLeft C.model.W x.edge (C.model.param P.sheared x)
        (rayPt (C.model.pos P.sheared x) (dirOf (c.nreg lD)) 1) ∧
      (C.model.pos P.sheared x).2 ≤ C.top.2)
    (hroom : c.nreg ALLOC + (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7) ≤ W) :
    IRS P W c₀ (lhSave sh md cd nf nr Fo) c
      (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 7) (fun c' =>
      ResOK P C (C.model.pos P.sheared x) (dirOf (c.nreg lD)) Gd Fo c' ∧
      EFr (LHSW Fo) c c') := by
  refine IRS.seq (auto lhRun_irs) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨L', hacc, hL, hgeo, hfr⟩
  refine (auto save_irs hI₁ hFo hacc hL (fun g => hgeo (hGd g)) _
    (SweepStop.dirOf_cases' _)).mono le_rfl ?_
  rintro c' ⟨hres, hk, hm⟩
  refine ⟨hres, fun r h1 h2 h3 => ?_, (show c'.nreg ALLOC = c₁.nreg ALLOC by grind) ▸ hfr.2.1, fun a ha => ?_⟩
  · have h2' : ¬ (LHR r ∨ (Fo ≤ r ∧ r ≤ Fo + 6)) := h2
    rwd [hk]
    exact auto hfr.1 r
  · rw [hm]; exact hfr.2.2 a ha
