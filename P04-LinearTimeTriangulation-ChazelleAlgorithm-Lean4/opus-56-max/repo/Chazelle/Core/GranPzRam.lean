module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranPz

/-!
# WP-F, init part 2: the bit `pz` on the RAM

`pzStmt` decides, for the walk position `⟨e, h⟩` (`r110 = e`, `r111 = h`), whether its edge is
counted and its parameter is nonzero, into `r112` (`pz_exec`).  It reuses the host and index
routines of double identification (`NFLoc`): `chHead`, `chIdx`, `cntStmt`, `hostPt` (chain
model, via `chPts`, the two walk vertices of a tour edge) and `intIdx` (interior model), and
compares height-vertex indices (distinct heights, `GranPz`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs SignK NFLoc
open Chazelle.Chain (sideE)

@[expose] public section

variable {P : Polygon} {W b dst r a k : ℕ} {s t : Stmt} {c c' : Config}

/-- The two host points of tour edge `r56` into `lr 40` and `lr 43` (`chGeneral` without the
comparison). -/
def chPts : Stmt :=
  chIdx ;; cntStmt ;; block [.copyN 50087 50063, .copyN 50091 50078] ;;
    hostPt ;; block [.copyN 50040 50046, .copyN 50041 50047, .copyN 50042 50048,
        .copyN 50091 50079] ;;
      hostPt ;; block [.copyN 50043 50046, .copyN 50044 50047, .copyN 50045 50048]

theorem wr_chPts : wr Bdir chPts = true := by decide

/-- **The two walk vertices of a tour edge.** -/
theorem chPts_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) {H : Host} {Hh s m T i : ℕ} (hH : HostAt c.nmem Hh H)
    (hwf : HostWF P.n H) (haW : Hh + 3 * H.length + 4 ≤ W)
    (hNW : 2 * (H.pts P.n).length ≤ W) (hs : s < (H.pts P.n).length)
    (hmN : m < (H.pts P.n).length) (hT : T ≤ m) (hi : i < 2 * m)
    (h32 : c.nreg 50032 = 1) (h60 : c.nreg 50060 = Hh) (h52 : c.nreg 50052 = s)
    (h53 : c.nreg 50053 = m) (h54 : c.nreg 50054 = T) (h55 : c.nreg 50055 = b)
    (h56 : c.nreg 50056 = i) :
    runs P W chPts c (70 * H.length + 500) c', FrameB Bdir c c' ∧
      ∃ sp₁ sp₂,
        (H.pts P.n)[(s + sideE m (((if b = 1 then T else 2 * m - T) + i) % (2 * m))) %
          (H.pts P.n).length]? = some sp₁ ∧
        (H.pts P.n)[(s + sideE m (((if b = 1 then T else 2 * m - T) + i) % (2 * m) + 1)) %
          (H.pts P.n).length]? = some sp₂ ∧
        c'.SymPtIn 50040 sp₁ ∧ c'.SymPtIn 50043 sp₂ ∧ sp₁.Lt P.n ∧ sp₂.Lt P.n := by
  set N := (H.pts P.n).length with hNdef
  have_hLt
  have_hk1
  obtain_c₂
  obtain_c₄
  have ex : Exec P W chPts c c₇ _ := e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇
  exact ⟨c₇, _, ex, by omega, exec_frameB ex wr_chPts, sp₁, sp₂, hsp₁, hsp₂, a₇, b₇, hLt _ (List.mem_of_getElem? hsp₁), hLt _ (List.mem_of_getElem? hsp₂)⟩

/-! ## Height-vertex indices and bit tests -/

/-- `dst := hv` of the symbolic point at `r` (`r50032 = 1`). -/
def hvS (dst r : ℕ) : Stmt :=
  .ifLtN r 50032 (.instr (.copyN dst (r + 1))) (.instr (.copyN dst (r + 2)))

theorem hvS_exec (c : Config) (hw : WordsBounded W c)
    {sp : SymPt} (h32 : c.nreg 50032 = 1) (hsp : c.SymPtIn r sp) :
    runs P W (hvS dst r) c 3 c', c'.nreg dst = hv sp ∧
      keeps c' c [dst] ∧ c'.nmem = c.nmem := by
  cases sp with
  | vtx i =>
    obtain ⟨h0, h1⟩ := hsp
    exact ⟨_, _, auto .ifLtN_true _ (auto Exec.copyN), by omega,
      by simp [upd, h1, hv], by grind, rfl⟩
  | onEdge e k =>
    obtain ⟨h0, -, h2⟩ := hsp
    exact ⟨_, _, auto .ifLtN_false _ (auto Exec.copyN), by omega,
      by simp [upd, h2, hv], by grind, rfl⟩

/-- `s` if `r a ≠ r b`, else `t`. -/
def ifNe (a b : ℕ) (s t : Stmt) : Stmt := .ifLtN a b s (.ifLtN b a s t)

theorem ifNe_ne
    (h : c.nreg a ≠ c.nreg b) (e : Exec P W s c c' k) :
    ∃ k', Exec P W (ifNe a b s t) c c' k' ∧ k' ≤ k + 3 := by
  by_cases hlt : c.nreg a < c.nreg b
  · exact ⟨_, .ifLtN_true hlt e, by omega⟩
  · exact ⟨_, .ifLtN_false hlt (auto .ifLtN_true), by omega⟩

theorem ifNe_eq
    (h : c.nreg a = c.nreg b) (e : Exec P W t c c' k) :
    Exec P W (ifNe a b s t) c c' (k + 2 + 2) :=
  auto .ifLtN_false _ (auto .ifLtN_false)

/-- `r112 := 1` if `r111 ≠ 0`, `r ra ≠ r rb` and `r rc ≠ r rd` (else unchanged). -/
def tail3 (ra rb rc rd : ℕ) : Stmt :=
  .ifLtN 90111 90019 .skip (ifNe ra rb (ifNe rc rd (.instr (.constN 90112 1)) .skip) .skip)

theorem tail3_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W)
    (ra rb rc rd : ℕ) (h19 : c.nreg 90019 = 1) (h112 : c.nreg 90112 = 0) :
    runs P W (tail3 ra rb rc rd) c 10 c', c'.nreg 90112 ≤ 1 ∧
      (c'.nreg 90112 = 1 ↔ (c.nreg 90111 ≠ 0 ∧ c.nreg ra ≠ c.nreg rb ∧ c.nreg rc ≠ c.nreg rd)) ∧
      keeps c' c [90112] ∧ c'.nmem = c.nmem := by
  unfold tail3
  by_cases h0 : c.nreg 90111 = 0
  · exact ⟨c, _, .ifLtN_true (by omega) (.skip hw), by omega, by omega,
      by omega, by omega, rfl⟩
  by_cases h1 : c.nreg ra = c.nreg rb
  · exact ⟨c, _, .ifLtN_false (by omega) (ifNe_eq h1 (.skip hw)), by omega, by omega,
      by omega, by omega, rfl⟩
  by_cases h2 : c.nreg rc = c.nreg rd
  · obtain ⟨k', e', hk'⟩ := ifNe_ne
      (t := .skip) h1 (ifNe_eq (P := P) (s := .instr (.constN 90112 1)) h2 (.skip hw))
    exact ⟨c, _, .ifLtN_false (by omega) e', by omega, by omega, by omega,
      by omega, rfl⟩
  · obtain ⟨k₁, e₁, hk₁⟩ := ifNe_ne (t := .skip) h2
      (Exec.constN (P := P) hw 90112 1 hW)
    obtain ⟨k', e', hk'⟩ := ifNe_ne
      (t := .skip) h1 e₁
    exact ⟨_, _, .ifLtN_false (by omega) e', by omega, by grind, by grind,
      by grind, rfl⟩

/-! ## The procedure -/

/-- The chain model (after `chHead`). -/
def pzChain : Stmt :=
  .ifLtN 50002 50081 (.instr (.constN 90112 0))
    (block [.subN 50056 50002 50081, .subN 50057 50056 50053] ;;
      .ifLtN 50057 50053
        (chPts ;; hvS 90113 50040 ;; hvS 90114 50043 ;;
          block [.constN 90112 0, .subN 90115 90111 90019] ;;
            tail3 90113 90114 90115 90113)
        (.instr (.constN 90112 0)))

/-- The interior model. -/
def pzInt : Stmt :=
  intIdx ;; block [.constN 90112 0, .subN 90115 90111 90019] ;;
    tail3 90115 50041 90115 50041

/-- **The bit `pz`** of the position `⟨r110, r111⟩` into `r112`. -/
def pzStmt : Stmt :=
  .instr (.copyN 50002 90110) ;; .ifLtN 90023 90019 (chHead ;; pzChain) pzInt

/-- The registers `pzStmt` writes. -/
def Bpz (r : ℕ) : Bool := Bdir r || decide (r = 50002) || decide (90110 ≤ r ∧ r < 90120)

attribute [grind =] Bpz

theorem wr_pzStmt : wr Bpz pzStmt = true := by decide

/-- The registers `chPts` writes. -/
def Bpts (r : ℕ) : Bool := decide (50040 ≤ r ∧ r < 50049) || decide (50056 ≤ r ∧ r < 50100)

attribute [grind =] Bpts

theorem wr_chPts_fine : wr Bpts chPts = true := by decide
