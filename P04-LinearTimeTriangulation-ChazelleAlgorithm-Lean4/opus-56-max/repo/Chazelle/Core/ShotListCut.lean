module

public import Chazelle.Auto
public import Chazelle.Core.ShotListMath
public import Chazelle.Core.SweepPrimOff

/-!
# Shooting at a list of arcs with holes, part 2: cutting an arc by a hole on the RAM

The wrapper `shotList sh R` (module `ShotList`) keeps its registers at `R + i` (`i < 300`), in a
band of the caller.  This file computes, at the cutting level `ℓ ≤ 2`, the pieces of the current
arc `[a, b]` (registers `L, L + 1` and `L + 2, L + 3`, `L = R + 40 + 10 ℓ`) outside the hole
`(x, y)` (the walk vertices in `R + 10 + 2 ℓ`, `R + 11 + 2 ℓ`), if the hole is present
(`ℓ < H`, `H = R + 9`).

Arc ends are **normalised** walk positions: proper (`ProperPos`) with `hgt = 0` exactly when the
parameter is `0` (`NormPos`).  Then the order of the keys of two positions is lexicographic in
(edge, interior bit), except for two interior positions of one edge, where `offCmp` decides
(`key_lt_iff`).  The bits of the twelve key comparisons give the tests of `cutK` (`kltB`, the
compiled formulas `siaF`), and the selection block writes the pieces: the first into the next
level's arc registers `L + 10 … L + 13`, the second into `L + 4 … L + 7`, their number into
`L + 8` (`cutB_exec`).
-/

namespace Chazelle.Core.ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## Normalised positions and the order of their keys -/

variable {M : Model} {Q P : Polygon} {n W d L hx hy z N S Cn : ℕ} {x y : WPos}

/-- A **normalised** walk position: proper, and its height code is `0` exactly when its parameter
is `0`. -/
def NormPos (M : Model) (Q : Polygon) (n : ℕ) (x : WPos) : Prop :=
  M.ProperPos Q n x ∧ (x.hgt = 0 ∨ 0 < M.param Q x)

/-- The interior bit of a position (`1` iff its height code is positive). -/
def ibit (x : WPos) : ℕ := if 0 < x.hgt then 1 else 0

theorem param_of_norm (h : NormPos M Q n x) :
    (x.hgt = 0 → M.param Q x = 0) ∧ (0 < x.hgt → 0 < M.param Q x) := by
  refine ⟨fun h0 => by unfold Model.param; grind, fun hp => ?_⟩
  rcases h.2 with h0 | h0
  all_goals omega

/-- **The order of two normalised keys**, when they are not both inside one edge: lexicographic
in the edge and the interior bit. -/
theorem key_lt_iff (hx : NormPos M Q n x)
    (hy : NormPos M Q n y) (hne : ¬ (x.edge = y.edge ∧ 0 < x.hgt ∧ 0 < y.hgt)) :
    M.key Q x < M.key Q y ↔ x.edge < y.edge ∨ (x.edge = y.edge ∧ ibit x < ibit y) := by
  have px := param_of_norm hx
  have py := param_of_norm hy
  obtain ⟨⟨hx0, hx1, -⟩, -⟩ := hx
  obtain ⟨⟨hy0, hy1, -⟩, -⟩ := hy
  unfold Model.key ibit
  constructor
  · intro h
    rcases lt_trichotomy x.edge y.edge with he | he | he
    · omega
    · grind
    · exfalso
      have : (y.edge : ℝ) + 1 ≤ x.edge := by exact_mod_cast he
      linarith
  · rintro (he | ⟨he, hi⟩)
    · have : (x.edge : ℝ) + 1 ≤ y.edge := by exact_mod_cast he
      linarith
    grind

/-- The order of two keys is the order of their offsets from `0`. -/
theorem key_lt_iff_off (hx0 : 0 ≤ M.param Q x)
    (hy0 : 0 ≤ M.param Q y) :
    M.key Q x < M.key Q y ↔
      WalkEmbed.off M.W.n 0 (M.key Q x) < WalkEmbed.off M.W.n 0 (M.key Q y) := by
  grind [Model.key, WalkEmbed.off]

/-! ## The comparison blocks -/

/-- The interior bit of a height code. -/
def ibv (h : ℕ) : ℕ := if 0 < h then 1 else 0

/-- Lexicographic order of (edge, interior bit) pairs. -/
def LexLt (e i e' i' : ℕ) : Prop := e < e' ∨ (e = e' ∧ i < i')

/-- `d := 1` if `(eu, ibv hu) < (ev, ibv hv)` lexicographically, else `0` (`z` holds `0`). -/
def kltB (eu hu ev hv d z : ℕ) : Stmt :=
  .ifLtN eu ev (.instr (.constN d 1))
    (.ifLtN ev eu (.instr (.constN d 0))
      (.ifLtN z hu (.instr (.constN d 0))
        (.ifLtN z hv (.instr (.constN d 1)) (.instr (.constN d 0)))))

/-- The registers `kltB` writes. -/
def Bone (d : ℕ) (r : ℕ) : Bool := r == d

attribute [grind =] ibv LexLt Bone

theorem wr_kltB (eu hu ev hv d z : ℕ) : wr (Bone d) (kltB eu hu ev hv d z) = true := by
  simp [wr, kltB, wrOK, Bone]

theorem kltB_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W)
    (eu hu ev hv d z : ℕ) (hz : c.nreg z = 0) :
    runs P W (kltB eu hu ev hv d z) c 9 c',
      BitIs c' d (LexLt (c.nreg eu) (ibv (c.nreg hu)) (c.nreg ev) (ibv (c.nreg hv))) ∧
      FrameB (Bone d) c c' := by
  have e1 := Exec.constN (P := P) hw d 1 hW
  have e0 := auto Exec.constN (P := P) hw d 0
  have v1 : ∀ p : Prop, p → BitIs { c with nreg := upd c.nreg d 1 } d p :=
    fun p hp => ⟨by simp, by grind⟩
  have v0 : ∀ p : Prop, ¬ p → BitIs { c with nreg := upd c.nreg d 0 } d p :=
    fun p hp => ⟨by simp, by grind⟩
  unfold LexLt ibv
  by_cases h1 : c.nreg eu < c.nreg ev
  · have ex : Exec P W (kltB eu hu ev hv d z) c _ _ := .ifLtN_true h1 e1
    grind
  by_cases h2 : c.nreg ev < c.nreg eu
  · have ex : Exec P W (kltB eu hu ev hv d z) c _ _ := .ifLtN_false h1 (.ifLtN_true h2 e0)
    grind
  by_cases h3 : c.nreg z < c.nreg hu
  · have ex : Exec P W (kltB eu hu ev hv d z) c _ _ :=
      .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_true h3 e0))
    grind
  by_cases h4 : c.nreg z < c.nreg hv
  · have ex : Exec P W (kltB eu hu ev hv d z) c _ _ :=
      .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_false h3 (.ifLtN_true h4 e1)))
    grind
  · have ex : Exec P W (kltB eu hu ev hv d z) c _ _ :=
      .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_false h3 (.ifLtN_false h4 e0)))
    grind

/-! ## The selection of the pieces -/

/-- The four ends of an arc and a hole. -/
inductive End where
  | A | B | X | Y
  deriving DecidableEq

/-- **The pieces selected by the bits**: `hp` the hole is present, `c1 … c6` the tests of
`cutK` (`(x, y) ∋ a`, `(a, b) ∋ y`, `(y, b) ∋ x`, `(a, b) ∋ x`, `(x, b) ∋ y`, `x = a`). -/
def selT (hp c1 c2 c3 c4 c5 c6 : Bool) : List (End × End) :=
  if !hp then [(.A, .B)]
  else if c1 then (if c2 then (if c3 then [(.Y, .X)] else [(.Y, .B)]) else [])
  else if c4 then (.A, .X) :: (if c5 then [(.Y, .B)] else [])
  else if c6 then (if c2 then [(.Y, .B)] else [])
  else [(.A, .B)]

/-- The value of an end. -/
def End.val {α : Type} (a b x y : α) : End → α
  | .A => a
  | .B => b
  | .X => x
  | .Y => y

/-- **`cutK` is the selection** at the truth values of its tests. -/
theorem cutK_eq_selT {α : Type} (ka kb kx ky : ℝ) (a b x y : α) {c1 c2 c3 c4 c5 c6 : Bool}
    (h1 : c1 = true ↔ sideInArc kx ky ka) (h2 : c2 = true ↔ sideInArc ka kb ky)
    (h3 : c3 = true ↔ sideInArc ky kb kx) (h4 : c4 = true ↔ sideInArc ka kb kx)
    (h5 : c5 = true ↔ sideInArc kx kb ky) (h6 : c6 = true ↔ kx = ka) :
    cutK ka kb kx ky a b x y =
      (selT true c1 c2 c3 c4 c5 c6).map (fun e => (End.val a b x y e.1, End.val a b x y e.2)) := by
  grind [End.val, selT, cutK]

/-- The register pair of an end: `A = (L, L + 1)`, `B = (L + 2, L + 3)`, `X = (hx, z)`,
`Y = (hy, z)`. -/
def End.regs (L hx hy z : ℕ) : End → ℕ × ℕ
  | .A => (L, L + 1)
  | .B => (L + 2, L + 3)
  | .X => (hx, z)
  | .Y => (hy, z)

/-- Write the piece with ends `u`, `v` into `d … d + 3`. -/
def putPiece (d : ℕ) (u v : ℕ × ℕ) : List Instr :=
  [.copyN d u.1, .copyN (d + 1) u.2, .copyN (d + 2) v.1, .copyN (d + 3) v.2]

/-- The leaves of the selection tree: the pieces into `N …` and `S …`, their number into `Cn`. -/
def selLeaf (L hx hy z N S Cn : ℕ) : List (End × End) → Stmt
  | [] => block [.constN Cn 0]
  | [p] => block (putPiece N (End.regs L hx hy z p.1) (End.regs L hx hy z p.2)) ;;
      block [.constN Cn 1]
  | p :: q :: _ => block (putPiece N (End.regs L hx hy z p.1) (End.regs L hx hy z p.2)) ;;
      block (putPiece S (End.regs L hx hy z q.1) (End.regs L hx hy z q.2)) ;;
        block [.constN Cn 2]

/-- **The selection tree** on the bit registers `hpA < hpB` (hole present) and `c1 … c6`
(tested against the zero register `z`). -/
def selB (L hx hy z N S Cn hpA hpB c1 c2 c3 c4 c5 c6 : ℕ) : Stmt :=
  let lf := selLeaf L hx hy z N S Cn
  .ifLtN hpA hpB
    (.ifLtN z c1
      (.ifLtN z c2 (.ifLtN z c3 (lf [(.Y, .X)]) (lf [(.Y, .B)])) (lf []))
      (.ifLtN z c4 (.ifLtN z c5 (lf [(.A, .X), (.Y, .B)]) (lf [(.A, .X)]))
        (.ifLtN z c6 (.ifLtN z c2 (lf [(.Y, .B)]) (lf [])) (lf [(.A, .B)]))))
    (lf [(.A, .B)])

/-- The walk position in the registers `e`, `h`. -/
def _root_.Chazelle.Config.posR (c : Config) (r : ℕ × ℕ) : WPos := ⟨c.nreg r.1, c.nreg r.2⟩

/-- The piece in the registers `d … d + 3`. -/
def _root_.Chazelle.Config.pieceR (c : Config) (d : ℕ) : WPos × WPos := (c.posR (d, d + 1), c.posR (d + 2, d + 3))

/-- **The pieces in the registers**: their number in `Cn`, the first in `N …`, the second in
`S …`. -/
def PiecesAt (c : Config) (N S Cn : ℕ) (ps : List (WPos × WPos)) : Prop :=
  c.nreg Cn = ps.length ∧ ps.length ≤ 2 ∧ (∀ p, ps[0]? = some p → c.pieceR N = p) ∧
    (∀ p, ps[1]? = some p → c.pieceR S = p)

/-- The output registers of the selection avoid the input registers. -/
def SelDisj (L hx hy z N S Cn : ℕ) : Prop :=
  ∀ e, ∀ o, (o = Cn ∨ (N ≤ o ∧ o < N + 4) ∨ (S ≤ o ∧ o < S + 4)) →
    (End.regs L hx hy z e).1 ≠ o ∧ (End.regs L hx hy z e).2 ≠ o

attribute [grind =] SelDisj

/-- **Writing a piece**: the ends read from `u`, `v` (not overwritten before they are read). -/
theorem putPiece_exec (c : Config) (hw : WordsBounded W c)
    {u v : ℕ × ℕ} (hu : u.2 ≠ d) (hv1 : v.1 ≠ d ∧ v.1 ≠ d + 1)
    (hv2 : v.2 ≠ d ∧ v.2 ≠ d + 1 ∧ v.2 ≠ d + 2) :
    runsEq P W (block (putPiece d u v)) c 4 c', c'.pieceR d = (c.posR u, c.posR v) ∧
      (agreesOn r c' c, ¬ (d ≤ r ∧ r < d + 4)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  obtain ⟨u1⟩ := u
  obtain ⟨v1⟩ := v
  exec_block
  grind [Config.posR, Config.pieceR]

set_option hygiene false

local macro "obtain_c₁_8" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, p₁, r₁, m₁, rr₁, rm₁, o₁⟩ := auto putPiece_exec (P := P) c hw (d := N)
      (u := End.regs L hx hy z u) (v := End.regs L hx hy z v)))

theorem selLeaf_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
 (hd : SelDisj L hx hy z N S Cn) (hNS : N + 4 ≤ S ∨ S + 4 ≤ N)
    (hC : Cn < N ∨ N + 4 ≤ Cn) (hC' : Cn < S ∨ S + 4 ≤ Cn) (tl : List (End × End))
    (htl : tl.length ≤ 2) :
    runs P W (selLeaf L hx hy z N S Cn tl) c 9 c',
      PiecesAt c' N S Cn (tl.map fun e => (c.posR (End.regs L hx hy z e.1),
        c.posR (End.regs L hx hy z e.2))) ∧
      (agreesOn r c' c, r ≠ Cn → ¬ (N ≤ r ∧ r < N + 4) → ¬ (S ≤ r ∧ r < S + 4)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  match tl, htl with
  | [], _ =>
    exec_block
    all_goals grind [PiecesAt]
  | [p], _ =>
    obtain ⟨u, v⟩ := p
    obtain_c₁_8
    have e₂ := auto Exec.constN (P := P) e₁.wb_right Cn 1
    refine ⟨_, _, e₁ ;; Exec.block_cons e₂ (Exec.block_nil e₂.wb_right), by omega,
      ⟨by simp, by simp, fun q hq => ?_, by simp⟩, by grind, m₁, rr₁, rm₁, o₁⟩
    all_goals grind [Config.posR, Config.pieceR]
  | [p, q], _ =>
    obtain ⟨u, v⟩ := p
    obtain ⟨u', v'⟩ := q
    obtain_c₁_8
    obtain ⟨c₂, k₂, e₂, hk₂, p₂, r₂, m₂, rr₂, rm₂, o₂⟩ := auto putPiece_exec (P := P) c₁ e₁.wb_right
      (d := S) (u := End.regs L hx hy z u') (v := End.regs L hx hy z v')
    have e₃ := auto Exec.constN (P := P) e₂.wb_right Cn 2
    refine ⟨_, _, e₁ ;; e₂ ;; Exec.block_cons e₃ (Exec.block_nil e₃.wb_right),
      by omega, ⟨by simp, by simp, fun q hq => ?_, fun q hq => ?_⟩, fun r h1 h2 h3 => ?_,
      m₂.trans m₁, rr₂.trans rr₁, rm₂.trans rm₁, o₂.trans o₁⟩
    · simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      rw [← p₁]
      simp only [Config.pieceR, Config.posR, Prod.mk.injEq, WPos.mk.injEq]
      have : Cn ≠ N ∧ Cn ≠ N + 1 ∧ Cn ≠ N + 2 ∧ Cn ≠ N + 3 := by omega
      grind
    · grind [Config.posR, Config.pieceR]
    · simp only [upd, h1, ↓reduceIte]
      rw [r₂ r h3, r₁ r h2]

/-- The pieces of the selection, as walk positions read in `c`. -/
def selPos (c : Config) (L hx hy z : ℕ) (tl : List (End × End)) : List (WPos × WPos) :=
  tl.map fun e => (c.posR (End.regs L hx hy z e.1), c.posR (End.regs L hx hy z e.2))

/-- **The selection tree** computes the pieces of `selT` at the bits of its registers. -/
theorem selB_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    {hpA hpB c1 c2 c3 c4 c5 c6 : ℕ} (hd : SelDisj L hx hy z N S Cn)
    (hNS : N + 4 ≤ S ∨ S + 4 ≤ N) (hC : Cn < N ∨ N + 4 ≤ Cn) (hC' : Cn < S ∨ S + 4 ≤ Cn)
    (hz : c.nreg z = 0) (b1 : c.nreg c1 ≤ 1) (b2 : c.nreg c2 ≤ 1) (b3 : c.nreg c3 ≤ 1)
    (b4 : c.nreg c4 ≤ 1) (b5 : c.nreg c5 ≤ 1) (b6 : c.nreg c6 ≤ 1) :
    runs P W (selB L hx hy z N S Cn hpA hpB c1 c2 c3 c4 c5 c6) c 24 c',
      PiecesAt c' N S Cn (selPos c L hx hy z (selT (decide (c.nreg hpA < c.nreg hpB))
        (decide (c.nreg c1 = 1)) (decide (c.nreg c2 = 1)) (decide (c.nreg c3 = 1))
        (decide (c.nreg c4 = 1)) (decide (c.nreg c5 = 1)) (decide (c.nreg c6 = 1)))) ∧
      (agreesOn r c' c, r ≠ Cn → ¬ (N ≤ r ∧ r < N + 4) → ¬ (S ≤ r ∧ r < S + 4)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  have leaf := fun (tl : List (End × End)) htl =>
    selLeaf_exec (P := P) c hw hW hd hNS hC hC' tl htl
  unfold selB
  simp only
  by_cases hp : c.nreg hpA < c.nreg hpB
  · rw [show decide (c.nreg hpA < c.nreg hpB) = true by grind]
    by_cases q1 : c.nreg c1 = 1
    · by_cases q2 : c.nreg c2 = 1
      · by_cases q3 : c.nreg c3 = 1
        · obtain ⟨c', k, ex, hk⟩ := leaf [(.Y, .X)] (by simp)
          refine ⟨c', _, .ifLtN_true hp (auto .ifLtN_true _ (auto .ifLtN_true _
            (auto .ifLtN_true))), by omega, ?_⟩
          grind [selT, selPos]
        · obtain ⟨c', k, ex, hk⟩ := leaf [(.Y, .B)] (by simp)
          refine ⟨c', _, .ifLtN_true hp (auto .ifLtN_true _ (auto .ifLtN_true _
            (auto .ifLtN_false))), by omega, ?_⟩
          grind [selT, selPos]
      · obtain ⟨c', k, ex, hk⟩ := leaf [] (by simp)
        refine ⟨c', _, .ifLtN_true hp (auto .ifLtN_true _
          (auto .ifLtN_false)), by omega, ?_⟩
        grind [selT, selPos]
    · have n1 : ¬ c.nreg z < c.nreg c1 := by omega
      by_cases q4 : c.nreg c4 = 1
      · by_cases q5 : c.nreg c5 = 1
        · obtain ⟨c', k, ex, hk⟩ := leaf [(.A, .X), (.Y, .B)] (by simp)
          refine ⟨c', _, .ifLtN_true hp (.ifLtN_false n1 (auto .ifLtN_true _
            (auto .ifLtN_true))), by omega, ?_⟩
          grind [selT, selPos]
        · obtain ⟨c', k, ex, hk⟩ := leaf [(.A, .X)] (by simp)
          refine ⟨c', _, .ifLtN_true hp (.ifLtN_false n1 (auto .ifLtN_true _
            (auto .ifLtN_false))), by omega, ?_⟩
          grind [selT, selPos]
      · by_cases q6 : c.nreg c6 = 1
        · by_cases q2 : c.nreg c2 = 1
          · obtain ⟨c', k, ex, hk⟩ := leaf [(.Y, .B)] (by simp)
            refine ⟨c', _, .ifLtN_true hp (.ifLtN_false n1 (auto .ifLtN_false _
              (auto .ifLtN_true _ (auto .ifLtN_true)))), by omega, ?_⟩
            grind [selT, selPos]
          · obtain ⟨c', k, ex, hk⟩ := leaf [] (by simp)
            refine ⟨c', _, .ifLtN_true hp (.ifLtN_false n1 (auto .ifLtN_false _
              (auto .ifLtN_true _ (auto .ifLtN_false)))),
              by omega, ?_⟩
            grind [selT, selPos]
        · obtain ⟨c', k, ex, hk⟩ := leaf [(.A, .B)] (by simp)
          refine ⟨c', _, .ifLtN_true hp (.ifLtN_false n1 (auto .ifLtN_false _
            (auto .ifLtN_false))), by omega, ?_⟩
          grind [selT, selPos]
  · rw [show decide (c.nreg hpA < c.nreg hpB) = false by grind]
    obtain ⟨c', k, ex, hk, h⟩ := leaf [(.A, .B)] (by simp)
    exact ⟨c', _, .ifLtN_false hp ex, by omega, h⟩

/-! ## A sequence of comparisons -/

/-- A comparison `(eu, hu, ev, hv, d)`: `d := [(eu, ibv hu) < (ev, ibv hv)]`. -/
abbrev Cmp := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The comparisons one after the other. -/
def kltSeq (z : ℕ) : List Cmp → Stmt
  | [] => .skip
  | (eu, hu, ev, hv, d) :: t => kltB eu hu ev hv d z ;; kltSeq z t

/-- The output registers of the comparisons. -/
def cmpOuts (ts : List Cmp) : List ℕ := ts.map fun t => t.2.2.2.2

/-- The inputs of the comparisons and the zero register avoid the outputs; the outputs are
distinct. -/
def CmpOK (z : ℕ) (ts : List Cmp) : Prop :=
  z ∉ cmpOuts ts ∧ (cmpOuts ts).Nodup ∧
    ∀ t ∈ ts, t.1 ∉ cmpOuts ts ∧ t.2.1 ∉ cmpOuts ts ∧ t.2.2.1 ∉ cmpOuts ts ∧
      t.2.2.2.1 ∉ cmpOuts ts

/-- The write set of a list of comparisons. -/
def Bouts (ts : List Cmp) (r : ℕ) : Bool := (cmpOuts ts).contains r

attribute [grind =] Bouts

theorem kltSeq_exec {P : Polygon} {W : ℕ} (hW : 1 ≤ W) (z : ℕ) :
    ∀ (ts : List Cmp) (c : Config), WordsBounded W c → c.nreg z = 0 → CmpOK z ts →
      runs P W (kltSeq z ts) c (9 * ts.length) c',
        (∀ t ∈ ts, BitIs c' t.2.2.2.2 (LexLt (c.nreg t.1) (ibv (c.nreg t.2.1))
          (c.nreg t.2.2.1) (ibv (c.nreg t.2.2.2.1)))) ∧ FrameB (Bouts ts) c c'
  | [], c, hw, _, _ => ⟨c, 0, .skip hw, by simp, by simp, FrameB.refl _ _⟩
  | (eu, hu, ev, hv, d) :: t, c, hw, hz, ⟨hzo, hnd, hin⟩ => by
    have hok : CmpOK z t := by
      grind [CmpOK, cmpOuts]
    obtain ⟨c₁, k₁, e₁, hk₁⟩ := kltB_exec (P := P) c hw hW eu hu ev hv d z hz
    have z₁ : c₁.nreg z = 0 := by
      grind [cmpOuts]
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := kltSeq_exec hW z t c₁ e₁.wb_right z₁ hok
    refine ⟨c₂, _, e₁ ;; e₂, by grind, fun u hu' => ?_, ?_⟩
    all_goals grind [cmpOuts, BitIs]
