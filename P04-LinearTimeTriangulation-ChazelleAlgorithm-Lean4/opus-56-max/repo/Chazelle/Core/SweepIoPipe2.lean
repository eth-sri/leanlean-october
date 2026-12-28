module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoPipe

/-!
# The sweep RAM (WP-D), answers: register steps of the per-query pipeline

* `loadQ`: read the query `j` at `pA` (and its index into `qJ`);
* `bitT`, `bitsQ`: the bits `bL`, `bR` (symbolic top of a chain, one sign test);
* `store4`: four result words at `pR`;
* `convQ`: the query position converted to the walk of `C` (by the side);
* `qryP`: the per-query program.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {dsc bt i v0 v1 v2 v3 : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- A pipeline scratch register. -/
def tAq : ℕ := sw 3228

attribute [grind =] tAq

/-- **Read the query** `j` (at `pA`) and its index. -/
def loadQ : Stmt :=
  block [.copyN qJ pJ, .loadN qE pA, .addN tAq pA K1, .loadN qH tAq, .addN tAq pA K2, .loadN qD tAq]

theorem loadQ_irs (hI : IInv W c₀ c) (hK : Consts c₀) (hW : c.nreg pA + 2 ≤ W) :
    IRS P W c₀ loadQ c 6 (fun c' => c'.nreg qJ = c.nreg pJ ∧ c'.nreg qE = c.nmem (c.nreg pA) ∧
      c'.nreg qH = c.nmem (c.nreg pA + 1) ∧ c'.nreg qD = c.nmem (c.nreg pA + 2) ∧
      keeps c' c [qJ, qE, qH, qD, tAq] ∧
      c'.nmem = c.nmem) := by
  have hKc := hK.fix hI
  have k1 := hKc.2.1
  have k2 := hKc.2.2.2.2.2.1
  refine (IRS.block _ hI (by
      simp only [qJ, pJ, qE, pA, tAq, K1, K2, qH, qD, sw, Nat.reduceAdd] at k1 k2 hW ⊢
      simp only [okB, okI, regI, upd, Nat.reduceEqDiff, ite_false, k1, k2]
      grind)).mono le_rfl ?_
  rintro c' rfl
  simp only [qJ, pJ, qE, pA, tAq, K1, K2, qH, qD, sw, Nat.reduceAdd] at k1 k2 ⊢
  simp only [regB, regI, upd, Nat.reduceEqDiff, ite_false, ite_true, k1, k2]
  grind

/-! ## The bits -/

/-- The position `(6, 0)` of a chain model is the top. -/
theorem top_pos (C : Chain) (Q : Polygon) : C.model.pos Q ⟨6, 0⟩ = C.top := by
  show Geometry.lerp (C.model.wa 6) (C.model.wb 6) 0 = C.top
  rw [Geometry.lerp_zero]; exact C.sideWalk_vtx_six _

/-- Registers of the bit test. -/
def sZ : ℕ := sw 3240
def sTq : ℕ := sw 3244
def kO : ℕ := sw 3249

attribute [grind =] sZ sTq kO

/-- **The bit `bt`**: `1` iff the height of the query code is not above the top of the chain of
the descriptor `dsc`. -/
def bitT (dsc bt : ℕ) : Stmt :=
  block [.copyN sZ K0, .subN (sZ + 1) qH K1] ;;
    callSym dsc K6 K0 sTq ;; callKb (sTq + 1) sZ 1 kO ;; block [.subN bt K1 kO]

section
variable (hI : IInv W c₀ c) (hK : Consts c₀)
include hI hK

theorem bitT_irs {C : Chain}
    (hctx : ChainCtx P W c dsc C) (hdsc : IFix dsc) (hbt : bt = bL ∨ bt = bR)
    (hqH : 1 ≤ c.nreg qH ∧ c.nreg qH ≤ P.n) (hroom : c.nreg ALLOC + 16962 ≤ W) :
    IRS P W c₀ (bitT dsc bt) c 16962 (fun c' => c'.nreg bt ≤ 1 ∧
      (c'.nreg bt = 1 ↔ (P.sheared.vtx (c.nreg qH - 1)).2 ≤ C.top.2) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ bt → ¬ (sw 3230 ≤ r ∧ r < sw 3300) → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hKc := hK.fix hI
  have k0 := hKc.1
  have k1 := hKc.2.1
  have hWh := hctx.2.1
  have hbt' : 243225 ≤ bt ∧ bt ≤ 243226 := by grind
  have hdl : 240000 ≤ dsc ∧ dsc < 240700 := hdsc
  -- 1. the vertex point of the height code
  refine (IRS.seq (K₂ := 16960) (IRS.block _ hI (by grind [okB, okI])) ?_).mono (by simp) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have v1 : c₁.nreg sZ = 0 ∧ c₁.nreg (sZ + 1) = c.nreg qH - 1 ∧
      (agreesOn r c₁ c, r ≠ sZ → r ≠ sZ + 1) ∧ c₁.nmem = c.nmem := by
    subst hc1
    simp only [sZ, K0, K1, qH, sw, Nat.reduceAdd] at k0 k1 ⊢
    simp only [regB, regI, upd, Nat.reduceEqDiff, ite_false, ite_true, k0, k1]
    grind
  obtain ⟨z1, z2, r1, m1⟩ := v1
  have hsz : c₁.SymPtIn sZ (.vtx (c.nreg qH - 1)) := ⟨z1, z2⟩
  have_hA1
  have rK6 : c₁.nreg K6 = 6 := by rwd [r1]; exact hKc.2.2.1
  have rK0 : c₁.nreg K0 = 0 := by grind
  have hm1 := C.one_le
  have hn := cm_n C
  -- 2. the top
  refine IRS.seq (K₂ := 251 + 2) (auto callSym_irs hI₁ (auto hctx.transport) _ _
      _ (by grind [Core.Model.ProperPos, Model.param])
      (by rw [rK6, rK0, top_pos]; exact absy_lt C C.top_mem_set)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨sp, hsp, hlt, hev, f2, hA2⟩
  rw [rK6, rK0, top_pos] at hev
  refine IRS.seq (auto callKb_irs _ hI₂ hctx.1 _
      _
      _
      _ hsp (symPtIn_copy hsz
      (auto f2 _ (not_oracle_sw (by grind) (by grind)))
      (auto f2 _ (not_oracle_sw (by grind) (by grind)))
      (auto f2 _ (not_oracle_sw (by grind) (by grind)))) hlt
      (show c.nreg qH - 1 < P.n by omega)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨o1, o2, f3, hA3⟩
  refine (IRS.block [.subN bt K1 kO] hI₃ ⟨(show ∀ r, 240700 ≤ r → r < 250000 → IScr r by grind) _ (by omega) (by omega), trivial⟩).mono (by norm_num) ?_
  rintro c' rfl
  have vb : regB c₃.nmem [.subN bt K1 kO] c₃.nreg bt = 1 - c₃.nreg kO := by
    simp only [regB, regI, upd_same, (hK.fix hI₃).2.1]
  have kb : ∀ r, r ≠ bt → regB c₃.nmem [.subN bt K1 kO] c₃.nreg r = c₃.nreg r := by
    intro_r_2
  refine ⟨by grind, ?_, fun r h1 h2 h3 h4 => ?_, ?_, ?_⟩
  · grind [SignTest, SymPt.eval]
  · simp only; rw [kb r h2, auto f3 r,
      auto f2 r,
      auto r1 r]
  · simp only
    rw [auto kb ALLOC]; omega
  grind

/-- **The two bits**: the bit of the query chain is `1`, the other one is tested. -/
def bitsQ : Stmt :=
  .ifLtN sSide K1 (block [.copyN bL K1] ;; bitT (sw 21) bR)
    (block [.copyN bR K1] ;; bitT (sw 20) bL)

theorem bitsQ_irs {J : Merge.Junction}
    (hi : i ≤ 1) (hs : c.nreg sSide = i)
    (hL : ChainCtx P W c (sw 20) J.left) (hR : ChainCtx P W c (sw 21) J.right)
    (hqH : 1 ≤ c.nreg qH ∧ c.nreg qH ≤ P.n)
    (h0 : i = 0 → (P.sheared.vtx (c.nreg qH - 1)).2 ≤ J.left.top.2)
    (h1 : i = 1 → (P.sheared.vtx (c.nreg qH - 1)).2 ≤ J.right.top.2)
    (hroom : c.nreg ALLOC + 16966 ≤ W) :
    IRS P W c₀ bitsQ c 16966 (fun c' => (c'.nreg bL ≤ 1 ∧
      (c'.nreg bL = 1 ↔ (P.sheared.vtx (c.nreg qH - 1)).2 ≤ J.left.top.2)) ∧
      (c'.nreg bR ≤ 1 ∧ (c'.nreg bR = 1 ↔ (P.sheared.vtx (c.nreg qH - 1)).2 ≤ J.right.top.2)) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ bL → r ≠ bR → ¬ (sw 3230 ≤ r ∧ r < sw 3300) →
        r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have k1 := (hK.fix hI).2.1
  have br : ∀ (b₁ b₂ d) (C₁ C₂ : Chain), (b₁ = bL ∧ b₂ = bR ∨ b₁ = bR ∧ b₂ = bL) →
      IFix d → ChainCtx P W c d C₂ →
      IRS P W c₀ (block [.copyN b₁ K1] ;; bitT d b₂) c 16963 (fun c' =>
        c'.nreg b₁ = 1 ∧ c'.nreg b₂ ≤ 1 ∧
        (c'.nreg b₂ = 1 ↔ (P.sheared.vtx (c.nreg qH - 1)).2 ≤ C₂.top.2) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ b₁ → r ≠ b₂ → ¬ (sw 3230 ≤ r ∧ r < sw 3300) →
          r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
    intro b₁ b₂ d C₁ C₂ hb hd hctx
    have hb1 : 243225 ≤ b₁ ∧ b₁ ≤ 243226 ∧ 243225 ≤ b₂ ∧ b₂ ≤ 243226 ∧ b₁ ≠ b₂ := by
      grind
    refine IRS.seq (K₂ := 16962) (IRS.block [.copyN b₁ K1] hI ⟨(show ∀ r, 240700 ≤ r → r < 250000 → IScr r by grind) _ (by omega) (by omega), trivial⟩) ?_
    rintro c₁ hI₁ - - rfl
    have v1 : ∀ r, r ≠ b₁ → regB c.nmem [.copyN b₁ K1] c.nreg r = c.nreg r := by
      intro_r_2
    refine (bitT_irs hI₁ hK (auto hctx.transport) hd (by omega)
      (by grind)
      (by grind)).mono le_rfl ?_
    rintro c' ⟨q1, q2, q3, q4, q5⟩
    simp only [show regB c.nmem [.copyN b₁ K1] c.nreg qH = c.nreg qH by grind, show regB c.nmem [.copyN b₁ K1] c.nreg ALLOC = c.nreg ALLOC by grind] at q1 q2 q3 q4 q5
    refine ⟨?_, q1, q2, fun r r0 r1 r2 r3 r4 => ?_, q4, q5⟩
    · rw [auto q3 b₁ (not_oracle_sw (by omega) (by omega)) hb1.2.2.2.2, show regB c.nmem [.copyN b₁ K1] c.nreg b₁ = 1 by
          simp only [regB, regI, upd_same, k1]]
    · rw [auto q3 r, v1 r r1]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · refine (IRS.ifT (by omega) (auto br bL bR (sw 21) J.left J.right)).mono (by norm_num) ?_
    grind
  · refine (IRS.ifF (by omega) (auto br bR bL (sw 20) J.right J.left)).mono (by norm_num) ?_
    grind

/-! ## The result store -/

/-- **Store four words** at `pR`. -/
def store4 (v0 v1 v2 v3 : ℕ) : Stmt :=
  .instr (.storeN pR v0) ;; .instr (.addN tAq pR K1) ;; .instr (.storeN tAq v1) ;;
    .instr (.addN tAq pR K2) ;; .instr (.storeN tAq v2) ;;
    .instr (.addN tAq pR K3) ;; .instr (.storeN tAq v3)

/-- The memory after four stores. -/
def mem4' (m : ℕ → ℕ) (A v0 v1 v2 v3 : ℕ) : ℕ → ℕ :=
  upd (upd (upd (upd m A v0) (A + 1) v1) (A + 2) v2) (A + 3) v3

theorem store4_irs
    (h1 : v1 ≠ tAq) (h2 : v2 ≠ tAq) (h3 : v3 ≠ tAq)
    (hA : c₀.nreg ALLOC ≤ c.nreg pR) (hW : c.nreg pR + 3 ≤ W) :
    IRS P W c₀ (store4 v0 v1 v2 v3) c 7 (fun c' =>
      c'.nmem = mem4' c.nmem (c.nreg pR) (c.nreg v0) (c.nreg v1) (c.nreg v2) (c.nreg v3) ∧
      keeps c' c [tAq]) := by
  have hKc := hK.fix hI
  have k1 := hKc.2.1
  have k2 := hKc.2.2.2.2.2.1
  have k3 := hKc.2.2.2.2.2.2
  have pRA : pR ≠ tAq := by grind
  refine (IRS.seq (K₂ := 6) (IRS.store hI hA) ?_).mono (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - rfl
  refine IRS.seq (K₂ := 5) (IRS.instr1 hI₁ ⟨by grind, by
    grind⟩) ?_
  rintro c₂ hI₂ - - rfl
  simp only [regI] at hI₂ ⊢
  refine IRS.seq (K₂ := 4) (auto IRS.store) ?_
  rintro c₃ hI₃ - - rfl
  refine IRS.seq (K₂ := 3) (IRS.instr1 hI₃ ⟨by grind, by
    grind⟩) ?_
  rintro c₄ hI₄ - - rfl
  simp only [regI] at hI₄ ⊢
  refine IRS.seq (K₂ := 2) (auto IRS.store) ?_
  rintro c₅ hI₅ - - rfl
  refine IRS.seq (K₂ := 1) (IRS.instr1 hI₅ ⟨by grind, by
    grind⟩) ?_
  rintro c₆ hI₆ - - rfl
  simp only [regI] at hI₆ ⊢
  refine (IRS.store hI₆ (by grind)).mono le_rfl ?_
  rintro c' rfl
  dsimp only
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [upd_same, upd_other _ _ _ pRA, upd_other _ _ _ (show K2 ≠ tAq by grind),
      upd_other _ _ _ (show K3 ≠ tAq by grind), upd_other _ _ _ h1, upd_other _ _ _ h2, upd_other _ _ _ h3, k1, k2, k3]
    rfl
  · rw [auto upd_other, auto upd_other, auto upd_other]

end


/-! ## The per-query program -/

/-- The query position converted to the walk of `C`. -/
def convQ : Stmt := .ifLtN sSide K1 (convS (sw 45) (sw 33) qE zE) (convS (sw 40) (sw 34) qE zE)

/-- A pipeline register: the height code minus one. -/
def tH : ℕ := sw 3229

attribute [grind =] tH

/-- **The per-query program** with the candidate steps `c0` (side `0`) and `c1` (side `1`). -/
def qryP (c0 c1 : Stmt) : Stmt :=
  loadQ ;; convQ ;; flagS ;;
    .ifLtN zF K1 (store4 K0 K0 K0 K0)
      (bitsQ ;; block [.constN accA 0] ;; .ifLtN sSide K1 c0 c1 ;;
        winQ ;; recS ;; block [.subN tH qH K1] ;; store4 K1 tH rL rR)
