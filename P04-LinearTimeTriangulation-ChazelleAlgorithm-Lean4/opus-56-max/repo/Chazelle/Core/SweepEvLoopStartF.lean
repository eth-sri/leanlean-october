module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvLoopStartS
public import Chazelle.Core.SweepEvFace3

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, RAM part 3: faced regions)

`face_irs`: the run step of the procedure `face` of `SweepEvFace3` (the proof of `faceTask`, for the
concrete program).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {dst a b side v : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The region of `N₂` faced at a walk vertex of `C₂`** (the run step of `face`). -/
theorem face_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction}
    {N₁ N₂ : NF} (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hfe : c.nreg fE < J.right.model.W.n)
    (hroom : c.nreg ALLOC + 30000 * (c₀.nreg TLR + 1) ≤ W) :
    IRS P W c₀ face c (30000 * (c₀.nreg TLR + 1)) (FaceOut P J N₂ c) := by
  have hP₂ : J.right.P.Simple := E.hP
  have hNF := E.hNF₂
  unfold face
  refine IRS.mono ?_
    (face_cost _) fun _ h => h
  -- 1. the prefix
  refine IRS.seq (faceLoc_irs E hI hfe (face_room1 hroom)) ?_
  rintro c₁ hI₁ - - ⟨j, hj, hl1, hl2, r0, r1, r2, vSE, vSH, vEE, vEH, hm1, hAl1, hk1⟩
  have hfe1 : c₁.nreg fE = c.nreg fE :=
    auto hk1 _ (not_oracle_sw (by grind) (by grind))
  have hfa1 : c₁.nreg fA = c.nreg fA :=
    auto hk1 _ (not_oracle_sw (by grind) (by grind))
  obtain ⟨⟨pps, hse, hsy⟩, ⟨ppe, hee, hey⟩⟩ := arc_end_facts hP₂ hNF (NFLoc.seq_lt hNF hj)
  refine IRS.seq (normS_irs hI₁ (E.hK.fix hI₁)
    (E.ctx2' hI₁) (by grind)
    ⟨by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind⟩
    (by grind [sj]) (by rwa [vSE, vSH]) (by rwa [vSE, vSH])
    (by grind)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨v2SE, v2SH, k2, hA2, hm2⟩
  have n2' : agreesOn q c₂ c₁, (q = fEE ∨ q = fEH ∨ q = fE ∨ q = fA ∨ q = lR0 ∨ q = lR1 ∨ q = lR2) := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact auto k2 _ (not_oracle_sw (by grind)
        (by grind))
  -- 3. normalise the end of the arc
  refine IRS.seq (normS_irs hI₂ (E.hK.fix hI₂)
    (E.ctx2' hI₂) (by grind)
    ⟨by grind, by grind, by grind,
      by grind, by grind, by grind,
      by grind⟩
    (by grind [sj])
    (by rwd [n2', n2', vEE, vEH]; exact ppe)
    (by rwd [n2', n2', vEE, vEH]; exact hey)
    (by grind)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨v3EE, v3EH, k3, hA3, hm3⟩
  have n3' : agreesOn q c₃ c₂, (q = fSE ∨ q = fSH ∨ q = fE ∨ q = fA ∨ q = lR0 ∨ q = lR1 ∨ q = lR2 ∨
      q = K0 ∨ q = K1) := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact k3 _ (not_oracle_sw (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, sw]))
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, fEH, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, fO, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, fO, sw])
        (by simp [fSE, fSH, fE, fA, lR0, lR1, lR2, K0, K1, ALLOC, sw])
  have hK₃ := E.hK.fix hI₃
  -- 4. the selection
  refine (faceSel_irs hI₃ hK₃.1).mono le_rfl ?_
  rintro c₄ ⟨v4R, k4, hm4⟩
  -- the values at the selection
  have eE : c₃.nreg fE = c.nreg fE := by grind
  have eK1 := hK₃.2.1
  have eSE : c₃.nreg fSE = (N₂.arc (sj N₂ j)).s.edge := by grind
  have eSH : c₃.nreg fSH = nhgt J.right.model P.sheared (N₂.arc (sj N₂ j)).s := by
    rw [n3' fSH (by simp), v2SH, vSE, vSH]
  have eEE : c₃.nreg fEE = (N₂.arc (sj N₂ j)).e.edge := by grind
  have eEH : c₃.nreg fEH = nhgt J.right.model P.sheared (N₂.arc (sj N₂ j)).e := by
    rwd [v3EH, n2', n2', vEE, vEH]
  have eR0 : c₃.nreg lR0 = (N₂.arc (sj N₂ (predP N₂.arcs.length j))).reg := by
    grind
  have eR1 : c₃.nreg lR1 = (N₂.arc (sj N₂ j)).reg := by
    grind
  have eR2 : c₃.nreg lR2 = (N₂.arc (sj N₂ (succP N₂.arcs.length j))).reg := by
    grind
  rw [show c₃.nreg fA = c.nreg fA by grind, eE, eK1, eSE, eSH, eEE, eEH, eR0, eR1, eR2] at v4R
  -- the key tests
  have hS : (N₂.arc (sj N₂ j)).s.edge = c.nreg fE ∧
      nhgt J.right.model P.sheared (N₂.arc (sj N₂ j)).s = 0 ↔
      sk J.right.model P.sheared N₂ j = c.nreg fE :=
    (key_eq_nat_iff pps (c.nreg fE)).symm
  have hE : (N₂.arc (sj N₂ j)).e.edge = c.nreg fE ∧
      nhgt J.right.model P.sheared (N₂.arc (sj N₂ j)).e = 0 ↔
      ek J.right.model P.sheared N₂ j = c.nreg fE :=
    (key_eq_nat_iff ppe (c.nreg fE)).symm
  refine ⟨?_, fun h0 => ?_, fun h1 => ?_, ?_, ?_, ?_⟩
  · rw [v4R]
    split_ifs
    · exact (arc_regOf hNF (OracleQ.predP_lt hj)).1
    · exact (arc_regOf hNF hj).1
    · exact (arc_regOf hNF (OracleQ.succP_lt hj)).1
    · exact (arc_regOf hNF hj).1
  · rwd [v4R, ite_eq_left]
    split_ifs with h
    · exact face_before_eq hP₂ hNF hfe hj (hS.1 h)
    · exact auto face_before_ne
  · rwd [v4R, ite_eq_right]
    split_ifs with h
    · exact face_after_eq hP₂ hNF hfe hj (hE.1 h)
    · exact auto face_after_ne
  · grind
  · rw [auto k4 ALLOC]; omega
  · intro r hr hFR hra
    have hout : r < sw 1102 ∨ sw 1203 < r := by grind
    have h1 : r ≠ fEH := by grind
    have h3 : r ≠ fO := by grind
    have h4 : r ≠ fO + 1 := by grind
    grind


/-! ## The constants of the right correspondence -/

section Consts

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

theorem cst_regs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) :
    c.nreg (sw 41) = 6 + J.right.tpos 0 ∧ c.nreg (sw 42) = J.rL1 ∧ c.nreg (sw 43) = J.rL2 ∧
      c.nreg (sw 44) = J.rδ ∧ c.nreg (sw 34) = J.right.model.W.n := by
  obtain ⟨H, -, hst⟩ := E.hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, -, -, h34, -⟩ := hst
  have fx : ∀ k, k < 700 → c.nreg (sw k) = c₀.nreg (sw k) := fun k hk =>
    auto hI.hin
  refine_script_3
  · grind [cstR]
  · grind [cstR]
  · grind [cstR]
  · rwd [fx, show sw 44 = sw (40 + 4) from rfl, h40]; simp [cstR]
  · rwd [fx, h34, cm_n]

end Consts

/-! ## Reduction modulo -/

/-- `dst := a mod b` for `a < 2 b`. -/
def modR (dst a b : ℕ) : Stmt := .ifLtN a b (.instr (.copyN dst a)) (.instr (.subN dst a b))

theorem modR_irs {P : Polygon} {W : ℕ} {c₀ c : Config} (hI : IInv W c₀ c)
    (hd : IScr dst) (h2 : c.nreg a < 2 * c.nreg b) :
    IRS P W c₀ (modR dst a b) c 3 (fun c' => c'.nreg dst = c.nreg a % c.nreg b ∧
      keeps c' c [dst] ∧ c'.nmem = c.nmem) := by
  refine_ite
  · refine (IRS.instr1 (i := .copyN dst a) hI hd).mono le_rfl ?_
    rintro c' rfl
    refine ⟨by simp [regI, Nat.mod_eq_of_lt h], fun q hq => by simp [regI, upd_other _ _ _ hq], rfl⟩
  · refine (IRS.instr1 (i := .subN dst a b) hI hd).mono le_rfl ?_
    rintro c' rfl
    refine ⟨?_, fun q hq => by simp [regI, upd_other _ _ _ hq], rfl⟩
    simp only [regI, upd_same]
    rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

/-! ## A faced region at a computed vertex -/

/-- Compute `zT` (block `l`), `fE := zT mod n₂`, `fA := side`, run `face`. -/
def fpos (l : List Instr) (side : ℕ) : Stmt :=
  block l ;; modR fE zT (sw 34) ;; .instr (.constN fA side) ;; face

/-- The cost of `fpos`. -/
def fposK (L T : ℕ) : ℕ := L + (3 + (1 + 30000 * (T + 1)))

/-- The registers `fpos` may write besides `FR`. -/
def FPR (r : ℕ) : Prop := FR r ∨ r = zT ∨ r = fE ∨ r = fA

attribute [grind =] fposK FPR

set_option maxRecDepth 20000 in
/-- **The region faced at a computed vertex.** -/
theorem fpos_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction}
    {N₁ N₂ : NF} (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) {l : List Instr}
 (hok : okB W c.nmem l c.nreg) (hv : regB c.nmem l c.nreg zT = v)
    (hl : ∀ q, q ≠ zT → regB c.nmem l c.nreg q = c.nreg q)
    (hv2 : v < 2 * J.right.model.W.n) (hs : side ≤ 1)
    (hroom : c.nreg ALLOC + fposK l.length (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ (fpos l side) c (fposK l.length (c₀.nreg TLR)) (fun c' =>
      c'.nreg fR < N₂.nRegions ∧
      (side = 0 → BeforeFaces J.right.model (v % J.right.model.W.n) 0
        (regOf J.right.model P.sheared N₂ (c'.nreg fR))) ∧
      (side = 1 → AfterFaces J.right.model (v % J.right.model.W.n) 0
        (regOf J.right.model P.sheared N₂ (c'.nreg fR))) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ FPR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  unfold fpos fposK
  unfold fposK at hroom
  refine IRS.seq (IRS.block l hI hok) ?_
  rintro c₁ hI₁ - - rfl
  have h34 := (cst_regs E hI₁).2.2.2.2
  refine IRS.seq (modR_irs hI₁
    (iscr_sw (by simp [fE, sw]) (by simp [fE, sw])) (by
      show regB c.nmem l c.nreg zT < 2 * regB c.nmem l c.nreg (sw 34)
      rwa [hv, hl _ (by simp [zT, sw]), (cst_regs E hI).2.2.2.2])) ?_
  rintro c₂ hI₂ - - ⟨e2⟩
  refine IRS.seq (IRS.instr1 hI₂
    ⟨by grind, by omega⟩) ?_
  rintro c₃ hI₃ hA₃ - hc₃
  have e3E : c₃.nreg fE = v % J.right.model.W.n := by
    rw [hc₃]; simp [regI, upd_other _ _ _ (show fE ≠ fA by simp [fE, fA, sw])]; grind
  have e3A : c₃.nreg fA = side := by rw [hc₃]; simp [regI]
  have hA3 : c₃.nreg ALLOC = c.nreg ALLOC := by
    rw [hc₃]; simp [regI, upd_other _ _ _ (show ALLOC ≠ fA by simp [ALLOC, fA, sw])]; grind
  refine (face_irs E hI₃ (by rw [e3E]; exact auto Nat.mod_lt)
    (by grind)).mono le_rfl ?_
  rintro c₄ ⟨r4, hb4, ha4, m4, A4, k4⟩
  rw [e3A, e3E] at hb4 ha4
  refine ⟨r4, hb4, ha4, fun r hr hfp hra => ?_, by omega, fun a ha => ?_⟩
  · rw [auto k4 r, hc₃]
    simp only [regI]
    grind
  · rwd [m4]
    have : c₃.nmem = c₂.nmem := by grind
    grind
