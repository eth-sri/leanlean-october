module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand0M

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `0`, local hits

`lhs md nf nr e t sh`: the inputs of the local hit (`setL`: the model descriptor in `md`, its
chain descriptor at the next address, the normal form in `nf`, the position `(e, qH)`, the
direction `qD`, the walk length in `nr`, the tag `t`), then the local hit.

* `SideD`: the facts of `c₀` about one side (chain, model descriptor and its chain descriptor
  copy (`AEnv.hmd₁`, `hmd₂`), normal form); `sideD₁` (`C₁`: `sw 30, 20, 3, 33`), `sideD₂` (`C₂`:
  `sw 31, 21, 4, 34`);
* `lctx_of`: the local-hit context from `SideD`;
* `lhs_irs`: the run step of `lhs`.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam
open Chazelle.Visibility (rayPt)
open ShotList (chainDescAt_copy chainWF_copy)

@[expose] public section

variable {C : Chain} {cd md nf nr e t D : ℕ} {N : NF}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## The facts of one side -/

/-- **The facts of `c₀` about one side** (chain `C`, normal form `N` with bound `E`): the chain
descriptor in `cd`, the model descriptor in `md` holding a copy of it, the normal form in `nf`,
the walk length in `nr`. -/
structure SideD (P : Polygon) (W : ℕ) (Ok : Polygon → Model → Prop) (c₀ : Config) (C : Chain)
    (N : NF) (E md cd nf nr : ℕ) : Prop where
  hctx : ChainCtx P W c₀ cd C
  hmd : ModelDescAt c₀.nmem (c₀.nreg md) P.sheared C.model
  hmwf : ModelDescWF P (c₀.nreg ALLOC) c₀.nmem (c₀.nreg md)
  hcopy : ∀ j, j < 5 → c₀.nmem (c₀.nreg md + 1 + j) = c₀.nmem (c₀.nreg cd + j)
  hNW : NFWithin c₀.nmem (c₀.nreg nf) E N
  hE : E ≤ c₀.nreg ALLOC
  hNF : C.model.IsNF P.sheared N
  hOk : Ok P C.model
  hsg : C.model.Semigranular (N.F C.model P.sheared) (c₀.nreg (sw 5))
  hdeg : C.model.DegLe (N.F C.model P.sheared) (c₀.nreg (sw 6))
  hbig : N.arcs.length < 2 ^ c₀.nreg TLR
  hnr : c₀.nreg nr = 2 * C.m + 7

theorem chainModel_ne_int (C : Chain) (Q : Polygon) : C.model ≠ Q.interiorModel := by
  intro_h

section AEnv

variable {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {H : Host}
  {N₁ N₂ : NF} {E : ℕ}

section
variable (hA : AEnv P W X Ok J H N₁ N₂ E c₀)
include hA

/-- The chain context of a chain descriptor of the stage-0 state. -/
theorem ctx_of_aenv
    (hC : ChainDescAt c₀.nmem (c₀.nreg cd) P.sheared H C)
    (hw : ChainWF P (c₀.nreg ALLOC) c₀.nmem (c₀.nreg cd)) (hP : C.P.Simple)
    (hm : C.m ≤ J.whole.m) : ChainCtx P W c₀ cd C := by
  obtain ⟨-, -, -, -, hJ, hJW, -⟩ := hA.hst
  refine ⟨hA.hG, hA.hWh, hw, ⟨H, hC, hJW.2.2.2 H hJ.2.2.1⟩, hP, ?_⟩
  have := hA.hWm; omega

/-- **The side of `C₁`.** -/
theorem sideD₁ :
    SideD P W Ok c₀ J.left N₁ E (sw 30) (sw 20) (sw 3) (sw 33) := by
  obtain ⟨-, -, -, -, -, -, d20, w20, -, -, -, -, -, -, h33, -, -, d30, w30, -⟩ := hA.hst
  exact ⟨ctx_of_aenv hA d20 w20 hA.hP (by grind [Merge.Junction.left, Merge.Junction.whole]), d30, w30, hA.hmd₁,
    hA.hN₁, hA.hE, hA.hNF₁, hA.hOk₁, hA.hsg₁, hA.hdeg₁, hA.hbig₁, h33⟩

/-- **The side of `C₂`.** -/
theorem sideD₂ :
    SideD P W Ok c₀ J.right N₂ E (sw 31) (sw 21) (sw 4) (sw 34) := by
  obtain ⟨-, -, -, -, -, -, -, -, d21, w21, -, -, -, -, -, h34, -, -, -, d31, w31⟩ := hA.hst
  exact ⟨ctx_of_aenv hA d21 w21 hA.hP (by grind [Merge.Junction.right, Merge.Junction.whole]), d31, w31, hA.hmd₂,
    hA.hN₂, hA.hE, hA.hNF₂, hA.hOk₂, hA.hsg₂, hA.hdeg₂, hA.hbig₂, h34⟩

end

end AEnv

/-- **The local-hit context** at a configuration whose `lMD`, `lCD`, `lNF` hold the model
descriptor, its chain descriptor and the normal form of a side. -/
theorem lctx_of {Ok : Polygon → Model → Prop} {E : ℕ}
    (hS : SideD P W Ok c₀ C N E md cd nf nr) (hI : IInv W c₀ c)
    (htab : ∀ j, j < c₀.nreg TLR → c₀.nmem (c₀.nreg TBR + j) = 2 ^ j)
    (hTB : E ≤ c₀.nreg TBR) (hTW : c₀.nreg TBR + c₀.nreg TLR ≤ c₀.nreg ALLOC)
    (hmd : c.nreg lMD = c₀.nreg md) (hcd : c.nreg lCD = c₀.nreg md + 1)
    (hnf : c.nreg lNF = c₀.nreg nf) : LCtx P W C N E c := by
  obtain ⟨hG, hWh, hwf, ⟨H, hC, hreg⟩, hP, hWm⟩ := hS.hctx
  obtain_hEb
  have hm0 : c₀.nmem (c₀.nreg md) = 0 := by
    rcases hS.hmd with ⟨h0, -⟩ | ⟨-, -, hI'⟩
    all_goals grind [chainModel_ne_int]
  have he : sameBelow (c₀.nreg ALLOC) c.nmem c₀.nmem := hI.hm
  have hc : ∀ j, j < 5 → c.nmem (c₀.nreg md + 1 + j) = c₀.nmem (c₀.nreg cd + j) := fun j hj => by
    rw [he _ (by have := hS.hmwf.1; omega)]; exact hS.hcopy j hj
  have hC' := auto chainDescAt_copy
  have hw' :=
    chainWF_copy hwf hC he hc (by have := hS.hmwf.1; have := hI.hA; omega) hI.hA
  have hm0' : c.nmem (c₀.nreg md) = 0 := by rw [he _ (by have := hS.hmwf.1; omega)]; omega
  have eTB : c.nreg TBR = c₀.nreg TBR := auto hI.hin
  have eTL : c.nreg TLR = c₀.nreg TLR := auto hI.hin
  refine ⟨hG, hWh, ⟨hG, hWh, by grind, by grind, hP, hWm⟩,
    by omega, by grind [ModelDescAt],
    by grind [ModelDescWF, ChainWF],
    by grind, hP, by rw [hnf]; exact hS.hNW.transport (by grind), by have := hI.hA; omega, hS.hNF,
    fun j hj => ?_, by rw [eTL]; exact hS.hbig, by omega,
    by rw [eTB, eTL]; have := hI.hA; omega⟩
  rw [eTL] at hj
  rwd [eTB, he]
  exact htab j hj

/-! ## The inputs of the local hit -/

/-- The inputs of the local hit: model descriptor `md` (its chain descriptor at the next
address), normal form `nf`, walk length `nr`, the position `(e, qH)`, the direction `qD`, the
tag `t`. -/
def setL (md nf nr e t : ℕ) : List Instr :=
  [.copyN lMD md, .addN lCD lMD K1, .copyN lNF nf, .copyN lE e, .copyN lH qH, .copyN lD qD,
    .copyN lN nr, .constN lT t]

/-- A register outside the inputs of the local hit. -/
def OutL (r : ℕ) : Prop := r < sw 1100 ∨ sw 1107 < r

attribute [grind =] OutL

section
variable (m f : ℕ → ℕ)

theorem setL_val (hnf : OutL nf) (hnr : OutL nr)
    (he : OutL e) :
    regB m (setL md nf nr e t) f lMD = f md ∧ regB m (setL md nf nr e t) f lCD = f md + f K1 ∧
    regB m (setL md nf nr e t) f lNF = f nf ∧ regB m (setL md nf nr e t) f lE = f e ∧
    regB m (setL md nf nr e t) f lH = f qH ∧ regB m (setL md nf nr e t) f lD = f qD ∧
    regB m (setL md nf nr e t) f lN = f nr ∧ regB m (setL md nf nr e t) f lT = t ∧
    (∀ q, OutL q → regB m (setL md nf nr e t) f q = f q) := by
  unfold OutL sw at hnf hnr he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩ <;>
  · try unfold OutL sw at hq
    simp (disch := omega) only [setL, regB, regI, lMD, lCD, lNF, lE, lH, lD, lN, lT, K1, qH, qD,
      sw, Nat.reduceAdd, upd_same, upd_other]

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

/-! ## Region bounds -/

/-- **Arcs and exit chords of the regions** of a normal form of degree `≤ D`. -/
theorem region_bounds' {Q : Polygon} (hP : C.P.Simple)
    (hNF : C.model.IsNF Q N) (hdeg : C.model.DegLe (N.F C.model Q) D) :
    (∀ r, r < N.nRegions → (N.region r).arcs.length ≤ D + 1) ∧
      (∀ r, r < N.nRegions → (N.region r).chords.length ≤ D) := by
  have hNF' := hNF
  obtain_reg
  · have := auto Restore.arcs_le_deg
    have_hdeg
  · have := auto Restore.chords_le_deg
    have_hdeg

/-! ## The run step -/

section Run

variable {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {H : Host}
  {N₁ N₂ : NF} {E : ℕ}

/-- **The local hit with its inputs**: from `AEnv` and the facts `SideD` of a side, at the
position `x = (e, qH)` of its chain model. -/
theorem lhs_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} (hsh : ShooterOK sh Bs F X Ok)
    (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal) (hA : AEnv P W X Ok J H N₁ N₂ E c₀)
 (hS : SideD P W Ok c₀ C N E md cd nf nr)
    (hfix : IFix md ∧ IFix nf ∧ IFix nr) (heo : OutL e) (hI : IInv W c₀ c)
    {Mod : ℕ → Chain} {R₀ : ℝ} {L : Set ℝ} {z : Point}
    (he : c.nreg e < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg qH⟩)
    (hz : C.model.pos P.sheared ⟨c.nreg e, c.nreg qH⟩ = z)
    (hy : |z.2| < C.radius)
    (hloc : (c.nreg e = 1 ∨ c.nreg e = 3) ∨ (6 ≤ c.nreg e ∧ z ∈ C.set))
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L c) (ht : t ≤ 2) (hMod : Mod t = C)
    (hR : C.radius = R₀)
    (hroom : c.nreg ALLOC + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (lhs md nf nr e t sh) c
      (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) (fun c' =>
      (∃ L', AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
        (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ C.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
        (LHGeo P C ⟨c.nreg e, c.nreg qH⟩ (c.nreg qD) → C.hitParam z (dirOf (c.nreg qD)) ∈ L')) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain_hfm
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, vo⟩ :=
    setL_val c.nmem c.nreg (md := md) (t := t) (om _ hfn) (om _ hfr) heo
  refine IRS.seq
    ((IRS.block (setL md nf nr e t) hI (auto setL_ok c.nmem c.nreg (om _ hfm) (by
      rw [hI.hin _ hfm]
      have := hS.hmwf.1; have := hI.hA; omega) hK.2.1)).mono (by simp [setL]) fun _ h => h) ?_
  rintro c₁ hI₁ hA₁ hA₁' hc₁
  have hm₁ : c₁.nmem = c.nmem := by grind
  rw [← show c₁.nreg = regB c.nmem (setL md nf nr e t) c.nreg by grind] at v1 v2 v3 v4 v5 v6 v7 v8 vo
  have hL := lctx_of hS hI₁ hA.htab hA.hTB hA.hTW
    (by rw [v1, hI.hin _ hfm])
    (by rw [v2, hI.hin _ hfm, hK.2.1])
    (by rw [v3, hI.hin _ hfn])
  obtain ⟨hAr, hCh⟩ := region_bounds' hL.hP hS.hNF hS.hdeg
  have eTL : c₁.nreg TLR = c₀.nreg TLR := auto hI₁.hin
  have h := auto localHit_irs (x := ⟨c₁.nreg lE, c₁.nreg lH⟩) hsh hBs hXl hI₁ hA.hK hL hA.hX hA.hcap hS.hOk hS.hsg hAr hCh rfl rfl rfl
    _ _ _
    _
    (by
      rw [v4, v5, v6, hz]
      exact auto hacc.transport) _ _ hR
    (by rw [v7, hI.hin _ hfr]; exact hS.hnr)
  rw [eTL] at h
  refine h.mono le_rfl ?_
  rintro c' ⟨⟨L', a', s', g', geo'⟩, fr⟩
  rw [v4, v5, v6, hz] at a' g'
  rw [v4, v5, v6, hz] at geo'
  refine ⟨⟨L', a', s', g', by grind⟩, by grind, by omega,
    by grind⟩
  all_goals grind
