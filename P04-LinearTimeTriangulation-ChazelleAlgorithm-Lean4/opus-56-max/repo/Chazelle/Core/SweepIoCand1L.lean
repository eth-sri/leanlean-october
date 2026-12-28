module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand1G

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, local hits

`lhs md nf nr e t sh`: the inputs of the local hit (`setL`: the model descriptor in `md`, its
chain descriptor at the next address, the normal form in `nf`, the position `(e, qH)`, the
direction `qD`, the walk length in `nr`, the tag `t`), then the local hit.  `lhsR_irs`,
`lhsL_irs`: its run step in the models of `C₂` (`sw 31, 4, 34`) and `C₁` (`sw 30, 3, 33`).
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

namespace Cand1

variable {md nf nr e t : ℕ} {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {Mod : ℕ → Chain} {R₀ : ℝ}
  {L : Set ℝ} {z : Point}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The inputs of the local hit. -/
def setL (md nf nr e t : ℕ) : List Instr :=
  [.copyN lMD md, .addN lCD lMD K1, .copyN lNF nf, .copyN lE e, .copyN lH qH, .copyN lD qD,
    .copyN lN nr, .constN lT t]

/-- A register outside the inputs of the local hit. -/
def OutL (r : ℕ) : Prop := r < sw 1100 ∨ sw 1107 < r

attribute [grind =] OutL

section
variable (m f : ℕ → ℕ)

theorem setL_val (hmd : OutL md) (hnf : OutL nf) (hnr : OutL nr)
    (he : OutL e) :
    regB m (setL md nf nr e t) f lMD = f md ∧ regB m (setL md nf nr e t) f lCD = f md + f K1 ∧
    regB m (setL md nf nr e t) f lNF = f nf ∧ regB m (setL md nf nr e t) f lE = f e ∧
    regB m (setL md nf nr e t) f lH = f qH ∧ regB m (setL md nf nr e t) f lD = f qD ∧
    regB m (setL md nf nr e t) f lN = f nr ∧ regB m (setL md nf nr e t) f lT = t ∧
    (∀ q, OutL q → regB m (setL md nf nr e t) f q = f q) := by
  have ne : ∀ r, OutL r → r ≠ 241100 ∧ r ≠ 241101 ∧ r ≠ 241102 ∧ r ≠ 241103 ∧ r ≠ 241104 ∧
      r ≠ 241105 ∧ r ≠ 241106 ∧ r ≠ 241107 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩ <;>
    simp [setL, regB, regI, upd, lMD, lCD, lNF, lE, lH, lD, lN, lT, sw, K1, qH, qD, *]

theorem setL_ok (_hmd : OutL md) (hW : f md + 1 ≤ W)
    (hk : f K1 = 1) (ht : t ≤ W) : okB W m (setL md nf nr e t) f := by
  simp only [setL, okB, okI, regI]
  grind

end

/-- **A local hit with its inputs.** -/
def lhs (md nf nr e t : ℕ) (sh : Stmt) : Stmt := block (setL md nf nr e t) ;; localHit sh

/-- The cost of `lhs`. -/
def lhsK (T Fg D : ℕ) : ℕ := 8 + localK T Fg (D + 1) D

attribute [grind =] lhsK

/-- The post-condition of a local hit with its inputs at the position `(e, qH)`. -/
def LhPost (P : Polygon) (C : Chain) (Mod : ℕ → Chain) (R₀ : ℝ) (z : Point) (L : Set ℝ)
    (e : ℕ) (c c' : Config) : Prop :=
  (∃ L', AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
      (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ C.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
      (LHGeo P C ⟨c.nreg e, c.nreg qH⟩ (c.nreg qD) → C.hitParam z (dirOf (c.nreg qD)) ∈ L')) ∧
    (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC) ∧
    c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

section Run

variable {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {H : Host}
  {N₁ N₂ : NF} {E : ℕ}

section
variable (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)
  (hA : AEnv P W X Ok J H N₁ N₂ E c₀)
include hsh hBs hXl hA

/-- **The local hit with its inputs** (generic: the local-hit context from the inputs). -/
theorem lhs_irs
    {C : Chain} {N : NF}
    (hfix : IFix md ∧ IFix nf ∧ IFix nr) (heo : OutL e) (hI : IInv W c₀ c)
    (hctx : ∀ c₁ : Config, IInv W c₀ c₁ → c₁.nreg lMD = c₀.nreg md →
      c₁.nreg lCD = c₀.nreg md + 1 → c₁.nreg lNF = c₀.nreg nf → LCtx P W C N E c₁)
    (hmdA : c₀.nreg md + 1 ≤ c₀.nreg ALLOC)
    (hOk : Ok P C.model)
    (hsg : C.model.Semigranular (N.F C.model P.sheared) (c₀.nreg (sw 5)))
    (hdeg : C.model.DegLe (N.F C.model P.sheared) (c₀.nreg (sw 6)))
    (hnr : c₀.nreg nr = 2 * C.m + 7)
    (he : c.nreg e < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg qH⟩)
    (hz : C.model.pos P.sheared ⟨c.nreg e, c.nreg qH⟩ = z)
    (hy : |z.2| < C.radius)
    (hloc : (c.nreg e = 1 ∨ c.nreg e = 3) ∨ (6 ≤ c.nreg e ∧ z ∈ C.set))
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L c) (ht : t ≤ 2) (hMod : Mod t = C)
    (hR : C.radius = R₀)
    (hroom : c.nreg ALLOC + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (lhs md nf nr e t sh) c
      (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)))
      (LhPost P C Mod R₀ z L e c) := by
  obtain_hfm
  have h8 : 8 ≤ lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) := by grind
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ :=
    setL_val c.nmem c.nreg (t := t) (om _ hfm) (om _ hfn) (om _ hfr) heo
  refine IRS.seq
    ((IRS.block (setL md nf nr e t) hI (auto setL_ok c.nmem c.nreg (om _ hfm) (by
      rw [hI.hin _ hfm]
      have := hI.hA; omega) hK.2.1)).mono (by simp [setL]) fun _ h => h) ?_
  rintro c₁ hI₁ hA₁ hA₁' hc₁
  subst hc₁
  simp only at *
  set c₁ := { c with nreg := regB c.nmem (setL md nf nr e t) c.nreg } with hc₁d
  have hL := hctx c₁ hI₁
    (by show regB _ _ _ lMD = _; rw [v1, hI.hin _ hfm])
    (by show regB _ _ _ lCD = _; rw [v2, hI.hin _ hfm, hK.2.1])
    (by show regB _ _ _ lNF = _; rw [v3, hI.hin _ hfn])
  obtain ⟨hAr, hCh⟩ := SweepEv.region_bounds hL.hP hL.hNF hdeg
  have eTL : c₁.nreg TLR = c₀.nreg TLR := auto hI₁.hin
  have a1 : c₁.nreg lE = c.nreg e := v4
  have a2 : c₁.nreg lH = c.nreg qH := v5
  have a3 : c₁.nreg lD = c.nreg qD := v6
  have h := auto localHit_irs hsh hBs hXl hI₁ hA.hK hL hA.hX hA.hcap
    hOk hsg hAr hCh rfl rfl rfl
    _
    _
    _
    _
    (show AccOK P accA Mod R₀ (C.model.pos P.sheared ⟨c₁.nreg lE, c₁.nreg lH⟩)
      (dirOf (c₁.nreg lD)) L c₁ by
      rw [a1, a2, a3, hz]
      exact auto hacc.transport) _
    _ hR
    (by rw [show c₁.nreg lN = c.nreg nr from v7, hI.hin _ hfr]; omega)
  rw [eTL] at h
  refine h.mono le_rfl ?_
  rintro c' ⟨⟨L', a', s', g', geo'⟩, fr, hA', hm'⟩
  rw [a1, a2, a3, hz] at a' g' geo'
  refine ⟨⟨L', a', s', g', by grind⟩, by grind, hA', by grind⟩
  all_goals grind

/-- **The local hit in the model of `C₂`** (model descriptor `sw 31`, normal form `sw 4`). -/
theorem lhsR_irs
    (heo : OutL e) (hI : IInv W c₀ c)
    (he : c.nreg e < J.right.model.W.n)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg qH⟩)
    (hz : J.right.model.pos P.sheared ⟨c.nreg e, c.nreg qH⟩ = z)
    (hy : |z.2| < J.right.radius)
    (hloc : (c.nreg e = 1 ∨ c.nreg e = 3) ∨ (6 ≤ c.nreg e ∧ z ∈ J.right.set))
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L c) (ht : t ≤ 2) (hMod : Mod t = J.right)
    (hR : J.right.radius = R₀)
    (hroom : c.nreg ALLOC + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (lhs (sw 31) (sw 4) (sw 34) e t sh) c
      (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)))
      (LhPost P J.right Mod R₀ z L e c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h34, -, -, -, -, w31⟩ := hA.hst
  exact auto lhs_irs hsh hBs hXl hA
    _ heo hI
    (fun c₁ hI₁ a b d => auto AEnv.lctxR) (by have := w31.1; omega) hA.hOk₂ hA.hsg₂
    hA.hdeg₂

/-- **The local hit in the model of `C₁`** (model descriptor `sw 30`, normal form `sw 3`). -/
theorem lhsL_irs
    (heo : OutL e) (hI : IInv W c₀ c)
    (he : c.nreg e < J.left.model.W.n)
    (hpp : J.left.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg qH⟩)
    (hz : J.left.model.pos P.sheared ⟨c.nreg e, c.nreg qH⟩ = z)
    (hy : |z.2| < J.left.radius)
    (hloc : (c.nreg e = 1 ∨ c.nreg e = 3) ∨ (6 ≤ c.nreg e ∧ z ∈ J.left.set))
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L c) (ht : t ≤ 2) (hMod : Mod t = J.left)
    (hR : J.left.radius = R₀)
    (hroom : c.nreg ALLOC + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (lhs (sw 30) (sw 3) (sw 33) e t sh) c
      (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)))
      (LhPost P J.left Mod R₀ z L e c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h33, -, -, -, w30, -⟩ := hA.hst
  exact auto lhs_irs hsh hBs hXl hA
    _ heo hI
    (fun c₁ hI₁ a b d => auto AEnv.lctxL) (by have := w30.1; omega) hA.hOk₁ hA.hsg₁
    hA.hdeg₁
