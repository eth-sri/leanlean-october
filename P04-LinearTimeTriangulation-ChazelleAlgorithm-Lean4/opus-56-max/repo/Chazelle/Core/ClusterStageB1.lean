module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterInv
public import Chazelle.Core.ClusterFaces
public import Chazelle.Core.ClusterStarArr

/-!
# WP-I, part 46: stage B1 — the face arrays and the star arrays

After stage A: `FP` (slot `7`, the face permutation), `FPI` (slot `8`, its inverse), `ATT` (slot
`9`, the least dart of every face), `TE` (slot `10`, the tree-dart flags), and the arrays of the
star map indexed by `enc`: `SOPP` (slots `11 … 13`), `SROT` (`14 … 16`), `SFACE` (`17 … 19`),
`SFIRST` (`20`), `SDB` (`21 … 23`, the tree flags of the star tree).

Register `130811` holds `2 N` during the star arrays.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs Chazelle.Separator Chazelle.Separator.CombMap

@[expose] public section

variable {c : Config} {rOut rOff rIn rA o f i a N : ℕ} {g : GV} {m m' : ℕ → ℕ}

/-- The registers written by stage B. -/
def StBRG (r : ℕ) : Prop := (130100 ≤ r ∧ r ≤ 130130) ∨ (130150 ≤ r ∧ r ≤ 130154) ∨
  (130200 ≤ r ∧ r ≤ 130215) ∨ (130500 ≤ r ∧ r ≤ 130556) ∨ (130800 ≤ r ∧ r ≤ 130811)

/-- The registers of the array loops. -/
def ArrPRG (r : ℕ) : Prop := 130550 ≤ r ∧ r ≤ 130556

attribute [grind =] StBRG ArrPRG

/-- The face permutation. -/
def fpP : Stmt := block [.copyN 130520 130022, .copyN 130521 130021, .copyN 130522 130037,
  .copyN 130523 130014] ;; fpStmt

/-- Its inverse. -/
def fpiP : Stmt := block [.copyN 130800 130037, .copyN 130801 130038, .copyN 130802 130014] ;;
  invStmt

/-- The face representatives. -/
def attP : Stmt := block [.copyN 130530 130037, .copyN 130531 130039, .copyN 130532 130014] ;;
  attStmt

/-- The tree-dart flags. -/
def teP : Stmt := block [.copyN 130540 130034, .copyN 130541 130021, .copyN 130542 130040,
  .copyN 130543 130011, .copyN 130544 130014] ;; teStmt

/-- The parameters of an array loop: `OUT = rOut + rOff`, `IN = rIn`, `n = N`, `a = rA`. -/
def arrB (rOut rOff rIn rA : ℕ) : Stmt := block [.addN 130550 rOut rOff, .copyN 130551 rIn,
  .copyN 130552 130014, .copyN 130553 rA]

/-- `OUT[i] = a + i`. -/
def affP (rOut rOff rA : ℕ) : Stmt := arrB rOut rOff 130009 rA ;; affStmt
/-- `OUT[i] = a + IN[i]`. -/
def shP (rOut rOff rIn rA : ℕ) : Stmt := arrB rOut rOff rIn rA ;; shStmt
/-- `OUT[i] = [IN[i] = i]`. -/
def eqP (rOut rOff rIn : ℕ) : Stmt := arrB rOut rOff rIn 130009 ;; eqStmt

/-- **The star arrays.** -/
def starP : Stmt := .instr (.addN 130811 130014 130014) ;;
  shP 130041 130009 130021 130009 ;; affP 130041 130014 130811 ;;
  affP 130041 130811 130014 ;; shP 130044 130009 130037 130811 ;;
  affP 130044 130014 130009 ;; shP 130044 130811 130038 130014 ;;
  affP 130047 130009 130009 ;; affP 130047 130014 130009 ;;
  shP 130047 130811 130038 130009 ;; affP 130050 130009 130009 ;;
  shP 130051 130009 130040 130009 ;; eqP 130051 130014 130039 ;;
  eqP 130051 130811 130039

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

/-- The parameter block. -/
theorem arrB_exec
    (hO : c.nreg rOut = o) (hf : c.nreg rOff = f) (hi : c.nreg rIn = i) (ha : c.nreg rA = a)
    (hN : c.nreg 130014 = N) (hwo : o + f ≤ W)
    (h1 : ¬ (130550 ≤ rIn ∧ rIn ≤ 130552)) (h2 : ¬ (130550 ≤ rA ∧ rA ≤ 130552)) :
    runsEq P W (arrB rOut rOff rIn rA) c 4 c', WordsBounded W c' ∧
      c'.nmem = c.nmem ∧ c'.nreg 130550 = o + f ∧ c'.nreg 130551 = i ∧ c'.nreg 130552 = N ∧
      c'.nreg 130553 = a ∧ (agreesOn r c' c, ¬ (130550 ≤ r ∧ r ≤ 130553)) ∧
      sameRest c' c := by
  exec_block
  · omega
  · refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, by grind, rfl, rfl, rfl⟩
    all_goals grind

theorem affP_exec (hone : c.nreg 130001 = 1)
    (hzero : c.nreg 130009 = 0)
    (hO : c.nreg rOut = o) (hf : c.nreg rOff = f) (ha : c.nreg rA = a) (hN : c.nreg 130014 = N)
    (h2 : ¬ (130550 ≤ rA ∧ rA ≤ 130552)) (hwo : o + f + N ≤ W) (hwa : a + N ≤ W) :
    runs P W (affP rOut rOff rA) c (6 * N + 7) c', WordsBounded W c' ∧
      PFr ArrPRG (fun x => o + f ≤ x ∧ x < o + f + N) c c' ∧
      ∀ i, i < N → c'.nmem (o + f + i) = a + i := by
  unfold affP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3, hr1⟩ :=
    auto arrB_exec (P := P) hw hO hf hzero ha hN _ _ h2
  obtain ⟨c', k, e, hk, hw', hf', hv⟩ := auto affStmt_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', ?_, hv⟩
  grind [PFr]

theorem shP_exec (hone : c.nreg 130001 = 1)
    (hO : c.nreg rOut = o) (hf : c.nreg rOff = f) (hi : c.nreg rIn = i) (ha : c.nreg rA = a)
    (hN : c.nreg 130014 = N) (h1 : ¬ (130550 ≤ rIn ∧ rIn ≤ 130552))
    (h2 : ¬ (130550 ≤ rA ∧ rA ≤ 130552)) (hwo : o + f + N ≤ W) (hwi : i + N ≤ W)
    (hd : o + f + N ≤ i ∨ i + N ≤ o + f) (hwa : ∀ j, j < N → a + c.nmem (i + j) ≤ W) :
    runs P W (shP rOut rOff rIn rA) c (8 * N + 7) c', WordsBounded W c' ∧
      PFr ArrPRG (fun x => o + f ≤ x ∧ x < o + f + N) c c' ∧
      ∀ j, j < N → c'.nmem (o + f + j) = a + c.nmem (i + j) := by
  unfold shP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3, hr1⟩ :=
    auto arrB_exec (P := P) hw hO hf hi ha hN _ h1 h2
  obtain ⟨c', k, e, hk, hw', hf'⟩ := auto shStmt_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', ?_, by grind⟩
  grind [PFr]

theorem eqP_exec (hone : c.nreg 130001 = 1)
    (hzero : c.nreg 130009 = 0)
    (hO : c.nreg rOut = o) (hf : c.nreg rOff = f) (hi : c.nreg rIn = i)
    (hN : c.nreg 130014 = N) (h1 : ¬ (130550 ≤ rIn ∧ rIn ≤ 130552)) (hwo : o + f + N ≤ W)
    (hwi : i + N ≤ W) (hd : o + f + N ≤ i ∨ i + N ≤ o + f) :
    runs P W (eqP rOut rOff rIn) c (12 * N + 7) c', WordsBounded W c' ∧
      PFr ArrPRG (fun x => o + f ≤ x ∧ x < o + f + N) c c' ∧
      ∀ j, j < N → c'.nmem (o + f + j) = if c.nmem (i + j) = j then 1 else 0 := by
  unfold eqP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3⟩ :=
    auto arrB_exec (P := P) hw hO hf hi hzero hN _ h1
  obtain ⟨c', k, e, hk, hw', hf'⟩ := auto eqStmt_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', ?_, by grind⟩
  grind [PFr]

set_option maxHeartbeats 8000000 in
/-- **The star arrays.** -/
theorem starP_exec (hG : GR g c)
    (hFP : ∀ j, j < g.N → c.nmem (g.base 7 + j) < g.N)
    (hFPI : ∀ j, j < g.N → c.nmem (g.base 8 + j) < g.N)
    (hO : g.bO + g.N ≤ g.A0) (hW : g.END ≤ W) :
    runs P W starP c (110 * g.N + 100) c', WordsBounded W c' ∧
      PFr (fun r => ArrPRG r ∨ r = 130811) (fun a => g.base 11 ≤ a ∧ a < g.base 24) c c' ∧
      ∀ j, j < g.N →
        c'.nmem (g.base 11 + j) = c.nmem (g.bO + j) ∧
        c'.nmem (g.base 11 + g.N + j) = 2 * g.N + j ∧
        c'.nmem (g.base 11 + 2 * g.N + j) = g.N + j ∧
        c'.nmem (g.base 14 + j) = 2 * g.N + c.nmem (g.base 7 + j) ∧
        c'.nmem (g.base 14 + g.N + j) = j ∧
        c'.nmem (g.base 14 + 2 * g.N + j) = g.N + c.nmem (g.base 8 + j) ∧
        c'.nmem (g.base 17 + j) = j ∧
        c'.nmem (g.base 17 + g.N + j) = j ∧
        c'.nmem (g.base 17 + 2 * g.N + j) = c.nmem (g.base 8 + j) ∧
        c'.nmem (g.base 20 + j) = j ∧
        c'.nmem (g.base 21 + j) = c.nmem (g.base 10 + j) ∧
        c'.nmem (g.base 21 + g.N + j) = (if c.nmem (g.base 9 + j) = j then 1 else 0) ∧
        c'.nmem (g.base 21 + 2 * g.N + j) = (if c.nmem (g.base 9 + j) = j then 1 else 0) := by
  have_hU
  have b7 := g.base_eq 7; have b8 := g.base_eq 8; have b9 := g.base_eq 9; have b10 := g.base_eq 10
  have b11 := g.base_eq 11; have b14 := g.base_eq 14; have b17 := g.base_eq 17
  have b20 := g.base_eq 20; have b21 := g.base_eq 21; have b24 := g.base_eq 24
  unfold starP
  have e0 := Exec.addN (P := P) hw 130811 130014 130014 (by rw [hG.rN]; omega)
  set c0 := { c with nreg := upd c.nreg 130811 (c.nreg 130014 + c.nreg 130014) } with hc0
  have h811 : c0.nreg 130811 = 2 * g.N := by simp [c0, hG.rN]; ring
  have hG0 : GR g c0 := auto hG.frame
  have hm0 : c0.nmem = c.nmem := rfl
  -- step 1
  have hGs : GR g c0 := by omega
  have h811s : c0.nreg 130811 = 2 * g.N := by omega
  obtain ⟨c1, k1, x1, hk1, hw1, hf1, hv1⟩ := auto shP_exec (P := P) e0.wb_right hGs.one (hO := (auto hGs.rbase 11)) (hf := hGs.zero) (hi := hGs.rO) (ha := hGs.zero) hGs.rN _ _ _ _ _ fun j hj => by have := e0.wb_right.2 (g.bO + j); omega
  have fr1 : PFr ArrPRG (fun a => g.base 11 ≤ a ∧ a < g.base 24) c0 c1 := (PFr.refl c0).trans (auto hf1.mono)
  clear hGs h811s
  -- step 2
  have hGs := hG0.frame fun r hr => auto fr1.1 r
  have h811s := (auto fr1.1 130811).trans h811
  obtain ⟨c2, k2, x2, hk2, hw2, hf2, hv2⟩ := auto affP_exec (P := P) hw1 hGs.one hGs.zero (hO := (auto hGs.rbase 11)) (hf := hGs.rN) (ha := h811s) hGs.rN
  have fr2 := fr1.trans (auto hf2.mono)
  clear hGs h811s
  -- step 3
  have hGs := hG0.frame fun r hr => auto fr2.1 r
  have h811s := (auto fr2.1 130811).trans h811
  obtain ⟨c3, k3, x3, hk3, hw3, hf3, hv3⟩ := auto affP_exec (P := P) hw2 hGs.one hGs.zero (hO := (auto hGs.rbase 11)) (hf := h811s) (ha := hGs.rN) hGs.rN
  have fr3 := fr2.trans (auto hf3.mono)
  clear hGs h811s
  -- step 4
  have hGs := hG0.frame fun r hr => auto fr3.1 r
  have h811s := (auto fr3.1 130811).trans h811
  obtain ⟨c4, k4, x4, hk4, hw4, hf4, hv4⟩ := shP_exec (P := P) hw3 hGs.one (hO := (auto hGs.rbase 14)) (hf := hGs.zero) (hi := (auto hGs.rbase 7)) (ha := h811s) hGs.rN (by omega) (by omega) (by omega) (by omega) (by omega) fun j hj => by rw [auto fr3.2.2.2.2 (g.base 7 + j), hm0]; grind
  have fr4 := fr3.trans (auto hf4.mono)
  clear hGs h811s
  -- step 5
  have hGs := hG0.frame fun r hr => auto fr4.1 r
  have h811s := (auto fr4.1 130811).trans h811
  obtain ⟨c5, k5, x5, hk5, hw5, hf5, hv5⟩ := auto affP_exec (P := P) hw4 hGs.one hGs.zero (hO := (auto hGs.rbase 14)) (hf := hGs.rN) (ha := hGs.zero) hGs.rN
  have fr5 := fr4.trans (auto hf5.mono)
  clear hGs h811s
  -- step 6
  have hGs := hG0.frame fun r hr => auto fr5.1 r
  have h811s := (auto fr5.1 130811).trans h811
  obtain ⟨c6, k6, x6, hk6, hw6, hf6, hv6⟩ := auto shP_exec (P := P) hw5 hGs.one (hO := (auto hGs.rbase 14)) (hf := h811s) (hi := (auto hGs.rbase 8)) (ha := hGs.rN) hGs.rN _ _ _ _ _ fun j hj => by rw [auto fr5.2.2.2.2 (g.base 8 + j), hm0]; grind
  have fr6 := fr5.trans (auto hf6.mono)
  clear hGs h811s
  -- step 7
  have hGs := hG0.frame fun r hr => auto fr6.1 r
  have h811s := (auto fr6.1 130811).trans h811
  obtain ⟨c7, k7, x7, hk7, hw7, hf7, hv7⟩ := auto affP_exec (P := P) hw6 hGs.one hGs.zero (hO := (auto hGs.rbase 17)) (hf := hGs.zero) (ha := hGs.zero) hGs.rN
  have fr7 := fr6.trans (auto hf7.mono)
  clear hGs h811s
  -- step 8
  have hGs := hG0.frame fun r hr => auto fr7.1 r
  have h811s := (auto fr7.1 130811).trans h811
  obtain ⟨c8, k8, x8, hk8, hw8, hf8, hv8⟩ := auto affP_exec (P := P) hw7 hGs.one hGs.zero (hO := (auto hGs.rbase 17)) (hf := hGs.rN) (ha := hGs.zero) hGs.rN
  have fr8 := fr7.trans (auto hf8.mono)
  clear hGs h811s
  -- step 9
  have hGs := hG0.frame fun r hr => auto fr8.1 r
  have h811s := (auto fr8.1 130811).trans h811
  obtain ⟨c9, k9, x9, hk9, hw9, hf9, hv9⟩ := auto shP_exec (P := P) hw8 hGs.one (hO := (auto hGs.rbase 17)) (hf := h811s) (hi := (auto hGs.rbase 8)) (ha := hGs.zero) hGs.rN _ _ _ _ _ fun j hj => by have := hw8.2 (g.base 8 + j); omega
  have fr9 := fr8.trans (auto hf9.mono)
  clear hGs h811s
  -- step 10
  have hGs := hG0.frame fun r hr => auto fr9.1 r
  have h811s := (auto fr9.1 130811).trans h811
  obtain ⟨c10, k10, x10, hk10, hw10, hf10, hv10⟩ := auto affP_exec (P := P) hw9 hGs.one hGs.zero (hO := (auto hGs.rbase 20)) (hf := hGs.zero) (ha := hGs.zero) hGs.rN
  have fr10 := fr9.trans (auto hf10.mono)
  clear hGs h811s
  -- step 11
  have hGs := hG0.frame fun r hr => auto fr10.1 r
  have h811s := (auto fr10.1 130811).trans h811
  obtain ⟨c11, k11, x11, hk11, hw11, hf11, hv11⟩ := shP_exec (P := P) hw10 hGs.one (hO := (auto hGs.rbase 21)) (hf := hGs.zero) (hi := (auto hGs.rbase 10)) (ha := hGs.zero) hGs.rN (by omega) (by omega) (by omega) (by omega) (by omega) fun j hj => by have := hw10.2 (g.base 10 + j); omega
  have fr11 := fr10.trans (auto hf11.mono)
  clear hGs h811s
  -- step 12
  have hGs := hG0.frame fun r hr => auto fr11.1 r
  have h811s := (auto fr11.1 130811).trans h811
  obtain ⟨c12, k12, x12, hk12, hw12, hf12, hv12⟩ := auto eqP_exec (P := P) hw11 hGs.one hGs.zero (hO := (auto hGs.rbase 21)) (hf := hGs.rN) (hi := (auto hGs.rbase 9)) hGs.rN
  have fr12 := fr11.trans (auto hf12.mono)
  clear hGs h811s
  -- step 13
  have hGs := hG0.frame fun r hr => auto fr12.1 r
  have h811s := (auto fr12.1 130811).trans h811
  obtain ⟨c13, k13, x13, hk13, hw13, hf13, hv13⟩ := auto eqP_exec (P := P) hw12 hGs.one hGs.zero (hO := (auto hGs.rbase 21)) (hf := h811s) (hi := (auto hGs.rbase 9)) hGs.rN
  clear hGs h811s
  have kp1 : ∀ j, j < g.N → c13.nmem (g.base 11 + 0 + j) = c1.nmem (g.base 11 + 0 + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 11 + 0 + j), auto hf12.2.2.2.2 (g.base 11 + 0 + j), auto hf11.2.2.2.2 (g.base 11 + 0 + j), auto hf10.2.2.2.2 (g.base 11 + 0 + j), auto hf9.2.2.2.2 (g.base 11 + 0 + j), auto hf8.2.2.2.2 (g.base 11 + 0 + j), auto hf7.2.2.2.2 (g.base 11 + 0 + j), auto hf6.2.2.2.2 (g.base 11 + 0 + j), auto hf5.2.2.2.2 (g.base 11 + 0 + j), auto hf4.2.2.2.2 (g.base 11 + 0 + j), auto hf3.2.2.2.2 (g.base 11 + 0 + j), auto hf2.2.2.2.2 (g.base 11 + 0 + j)]
  have kp2 : ∀ j, j < g.N → c13.nmem (g.base 11 + g.N + j) = c2.nmem (g.base 11 + g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 11 + g.N + j), auto hf12.2.2.2.2 (g.base 11 + g.N + j), auto hf11.2.2.2.2 (g.base 11 + g.N + j), auto hf10.2.2.2.2 (g.base 11 + g.N + j), auto hf9.2.2.2.2 (g.base 11 + g.N + j), auto hf8.2.2.2.2 (g.base 11 + g.N + j), auto hf7.2.2.2.2 (g.base 11 + g.N + j), auto hf6.2.2.2.2 (g.base 11 + g.N + j), auto hf5.2.2.2.2 (g.base 11 + g.N + j), auto hf4.2.2.2.2 (g.base 11 + g.N + j), auto hf3.2.2.2.2 (g.base 11 + g.N + j)]
  have kp3 : ∀ j, j < g.N → c13.nmem (g.base 11 + 2 * g.N + j) = c3.nmem (g.base 11 + 2 * g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf12.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf11.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf10.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf9.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf8.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf7.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf6.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf5.2.2.2.2 (g.base 11 + 2 * g.N + j), auto hf4.2.2.2.2 (g.base 11 + 2 * g.N + j)]
  have kp4 : ∀ j, j < g.N → c13.nmem (g.base 14 + 0 + j) = c4.nmem (g.base 14 + 0 + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 14 + 0 + j), auto hf12.2.2.2.2 (g.base 14 + 0 + j), auto hf11.2.2.2.2 (g.base 14 + 0 + j), auto hf10.2.2.2.2 (g.base 14 + 0 + j), auto hf9.2.2.2.2 (g.base 14 + 0 + j), auto hf8.2.2.2.2 (g.base 14 + 0 + j), auto hf7.2.2.2.2 (g.base 14 + 0 + j), auto hf6.2.2.2.2 (g.base 14 + 0 + j), auto hf5.2.2.2.2 (g.base 14 + 0 + j)]
  have kp5 : ∀ j, j < g.N → c13.nmem (g.base 14 + g.N + j) = c5.nmem (g.base 14 + g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 14 + g.N + j), auto hf12.2.2.2.2 (g.base 14 + g.N + j), auto hf11.2.2.2.2 (g.base 14 + g.N + j), auto hf10.2.2.2.2 (g.base 14 + g.N + j), auto hf9.2.2.2.2 (g.base 14 + g.N + j), auto hf8.2.2.2.2 (g.base 14 + g.N + j), auto hf7.2.2.2.2 (g.base 14 + g.N + j), auto hf6.2.2.2.2 (g.base 14 + g.N + j)]
  have kp6 : ∀ j, j < g.N → c13.nmem (g.base 14 + 2 * g.N + j) = c6.nmem (g.base 14 + 2 * g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 14 + 2 * g.N + j), auto hf12.2.2.2.2 (g.base 14 + 2 * g.N + j), auto hf11.2.2.2.2 (g.base 14 + 2 * g.N + j), auto hf10.2.2.2.2 (g.base 14 + 2 * g.N + j), auto hf9.2.2.2.2 (g.base 14 + 2 * g.N + j), auto hf8.2.2.2.2 (g.base 14 + 2 * g.N + j), auto hf7.2.2.2.2 (g.base 14 + 2 * g.N + j)]
  have kp7 : ∀ j, j < g.N → c13.nmem (g.base 17 + 0 + j) = c7.nmem (g.base 17 + 0 + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 17 + 0 + j), auto hf12.2.2.2.2 (g.base 17 + 0 + j), auto hf11.2.2.2.2 (g.base 17 + 0 + j), auto hf10.2.2.2.2 (g.base 17 + 0 + j), auto hf9.2.2.2.2 (g.base 17 + 0 + j), auto hf8.2.2.2.2 (g.base 17 + 0 + j)]
  have kp8 : ∀ j, j < g.N → c13.nmem (g.base 17 + g.N + j) = c8.nmem (g.base 17 + g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 17 + g.N + j), auto hf12.2.2.2.2 (g.base 17 + g.N + j), auto hf11.2.2.2.2 (g.base 17 + g.N + j), auto hf10.2.2.2.2 (g.base 17 + g.N + j), auto hf9.2.2.2.2 (g.base 17 + g.N + j)]
  have kp9 : ∀ j, j < g.N → c13.nmem (g.base 17 + 2 * g.N + j) = c9.nmem (g.base 17 + 2 * g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 17 + 2 * g.N + j), auto hf12.2.2.2.2 (g.base 17 + 2 * g.N + j), auto hf11.2.2.2.2 (g.base 17 + 2 * g.N + j), auto hf10.2.2.2.2 (g.base 17 + 2 * g.N + j)]
  have kp10 : ∀ j, j < g.N → c13.nmem (g.base 20 + 0 + j) = c10.nmem (g.base 20 + 0 + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 20 + 0 + j), auto hf12.2.2.2.2 (g.base 20 + 0 + j), auto hf11.2.2.2.2 (g.base 20 + 0 + j)]
  have kp11 : ∀ j, j < g.N → c13.nmem (g.base 21 + 0 + j) = c11.nmem (g.base 21 + 0 + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 21 + 0 + j), auto hf12.2.2.2.2 (g.base 21 + 0 + j)]
  have kp12 : ∀ j, j < g.N → c13.nmem (g.base 21 + g.N + j) = c12.nmem (g.base 21 + g.N + j) := fun j hj => by rw [auto hf13.2.2.2.2 (g.base 21 + g.N + j)]
  refine ⟨c13, 1 + (k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + (k8 + (k9 + (k10 + (k11 + (k12 +
    k13)))))))))))), e0 ;; x1 ;; x2 ;; x3 ;; x4 ;; x5 ;; x6 ;; x7 ;;
    x8 ;; x9 ;; x10 ;; x11 ;; x12 ;; x13, by omega, hw13, ?_,
    fun j hj => ?_⟩
  · refine PFr.trans (c1 := c0) ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩
      (auto (fr12.trans (auto hf13.mono)).mono)
    grind
  have i0 : ∀ a, (a < g.base 11 ∨ g.base 24 ≤ a) → ∀ cs,
      PFr ArrPRG (fun a => g.base 11 ≤ a ∧ a < g.base 24) c0 cs → cs.nmem a = c.nmem a :=
    fun a ha cs hfs => auto (auto hfs.2.2.2.2 a).trans
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · grind
  · rwd [show g.base 14 + j = g.base 14 + 0 + j by omega, kp4 j hj, hv4 j hj,
      i0]
  · grind
  · rwd [kp6 j hj, hv6 j hj, i0]
  · grind
  · grind
  · rw [kp9 j hj, hv9 j hj, auto i0 _ _ c8]; omega
  · grind
  · rw [show g.base 21 + j = g.base 21 + 0 + j by omega, kp11 j hj, hv11 j hj,
      auto i0 _ _ c10]; omega
  · rwd [kp12 j hj, hv12 j hj, i0]
  · rwd [hv13 j hj, i0]

/-- A copy block of the stage B phases. -/
theorem copyBlockFP (hG : GR g c) :
    runsEq P W (block [.copyN 130520 130022, .copyN 130521 130021, .copyN 130522 130037,
      .copyN 130523 130014]) c 4 c', WordsBounded W c' ∧ c'.nmem = c.nmem ∧
      c'.nreg 130520 = g.bR ∧ c'.nreg 130521 = g.bO ∧ c'.nreg 130522 = g.base 7 ∧
      c'.nreg 130523 = g.N ∧ (agreesOn r c' c, ¬ (130520 ≤ r ∧ r ≤ 130523)) ∧
      sameRest c' c := by
  exec_block
  refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · exact hG.rR
  · exact hG.rO
  · exact auto hG.rbase 7
  · exact hG.rN
  · simp only; repeat (rw [auto Machine.upd_other])

theorem fpP_exec {F : Type} {M : CombMap (Fin g.μ) F (Fin g.N)}
 (hG : GR g c) (hmap : MapArrays c.nmem g.bO g.bR g.bV g.μ g.N M)
    (hO : g.bO + g.N ≤ g.A0) (hR : g.bR + g.N ≤ g.A0) (hW : g.END ≤ W) :
    runs P W fpP c (9 * g.N + 7) c', WordsBounded W c' ∧
      PFr StBRG (fun a => g.base 7 ≤ a ∧ a < g.base 7 + g.N) c c' ∧
      ∀ d : Fin g.N, c'.nmem (g.base 7 + d) = M.fperm d := by
  have hU := g.U_ge; have hE := g.END_eq; have b7 := g.base_eq 7
  unfold fpP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3, hr1, hrr1, hrm1, ho1⟩ := copyBlockFP (P := P) hw hG
  obtain ⟨c', k, e, hk, hw', hf', hv⟩ := auto fpStmt_exec (P := P) hw1 (by rwd [hr1]; exact hG.one) r0 r1 r2 r3 _
    _ _ fun d hd => by
      rw [hm1, hmap.opp hd]; omega
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', PFr.trans ⟨by grind, hrr1, hrm1, ho1, by grind⟩
    (auto hf'.mono),
    fun d => ?_⟩
  rwd [hv d d.2, hm1, hmap.opp d.2, hmap.rot]
  rfl

theorem fpiP_exec {F : Type} {M : CombMap (Fin g.μ) F (Fin g.N)}
 (hG : GR g c) (hfp : ∀ d : Fin g.N, c.nmem (g.base 7 + d) = M.fperm d)
    (hW : g.END ≤ W) :
    runs P W fpiP c (7 * g.N + 6) c', WordsBounded W c' ∧
      PFr StBRG (fun a => g.base 8 ≤ a ∧ a < g.base 8 + g.N) c c' ∧
      ∀ d : Fin g.N, c'.nmem (g.base 8 + d) = (M.fperm⁻¹ d) := by
  have hU := g.U_ge; have hE := g.END_eq; have b7 := g.base_eq 7; have b8 := g.base_eq 8
  unfold fpiP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, hone1, hr1⟩ : runsEq P W (block [.copyN 130800 130037, .copyN 130801 130038, .copyN 130802 130014]) c 3 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130800 = g.base 7 ∧
      c1.nreg 130801 = g.base 8 ∧ c1.nreg 130802 = g.N ∧ c1.nreg 130001 = 1 ∧
      PFr StBRG (fun a => g.base 8 ≤ a ∧ a < g.base 8 + g.N) c c1 := by
    exec_block
    refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩
    · exact auto hG.rbase 7
    · exact auto hG.rbase 8
    · exact hG.rN
    · exact hG.one
    · simp only; unfold StBRG at hr
      repeat (rw [auto Machine.upd_other])
  have hfp1 : ∀ i hi, c1.nmem (g.base 7 + i) = M.fperm ⟨i, hi⟩ := by grind
  obtain ⟨c', k, e, hk, hw', hf', hv⟩ := auto invStmt_exec (P := P) hw1 hone1 r0 r1 r2
    _
    fun i j hi hj h => by
      rw [hfp1 i hi, hfp1 j hj] at h
      exact congrArg Fin.val (M.fperm.injective (Fin.ext h))
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', hr1.trans (auto hf'.mono), fun d => ?_⟩
  have := hv (M.fperm⁻¹ d) (Fin.isLt _)
  rw [hfp1 _ (Fin.isLt _)] at this
  simpa using this

theorem attP_exec {F : Type} {M : CombMap (Fin g.μ) F (Fin g.N)}
 (hG : GR g c) (hfp : ∀ d : Fin g.N, c.nmem (g.base 7 + d) = M.fperm d)
    (hW : g.END ≤ W) :
    runs P W attP c (40 * g.N + 15) c', WordsBounded W c' ∧
      PFr StBRG (fun a => g.base 9 ≤ a ∧ a < g.base 9 + g.N) c c' ∧
      ∀ x, x < g.N → c'.nmem (g.base 9 + x) = minOrb (fun y => c.nmem (g.base 7 + y)) x := by
  have hU := g.U_ge; have hE := g.END_eq; have b7 := g.base_eq 7; have b9 := g.base_eq 9
  unfold attP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, hone1, hzero1, hr1⟩ : runsEq P W (block [.copyN 130530 130037, .copyN 130531 130039, .copyN 130532 130014]) c 3 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130530 = g.base 7 ∧
      c1.nreg 130531 = g.base 9 ∧ c1.nreg 130532 = g.N ∧ c1.nreg 130001 = 1 ∧
      c1.nreg 130009 = 0 ∧ PFr StBRG (fun a => g.base 9 ≤ a ∧ a < g.base 9 + g.N) c c1 := by
    exec_block_rfl
    · exact auto hG.rbase 7
    · exact auto hG.rbase 9
    · exact hG.rN
    · exact hG.one
    · exact hG.zero
    · simp only; unfold StBRG at hr
      repeat (rw [auto Machine.upd_other])
  have hinj : InjOn (fun y => c.nmem (g.base 7 + y)) g.N := auto fp_injOn
  obtain ⟨c', k, e, hk, hw', hf', hv⟩ := auto attStmt_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', hr1.trans (auto hf'.mono), hv⟩

end

/-- The tree darts from the parent darts in memory. -/
theorem teSet_iff {F : Type} {M : CombMap (Fin g.μ) F (Fin g.N)} {T : SpanTree M}
 (hA : AF g M T m) (d : Fin g.N) :
    TeSet m (g.base 4) g.bO g.μ d ↔ T.IsTreeDart d := by
  have hr : ∀ v : Fin g.μ, v ≠ T.root ↔ 1 ≤ (v : ℕ) := by
    intro v
    constructor
    · intro h; by_contra h0; exact h (Fin.ext (by rw [hA.root]; omega))
    · intro h e; have := congrArg Fin.val e; rw [hA.root] at this; omega
  have hopp : ∀ v : Fin g.μ, v ≠ T.root →
      (M.opp (T.par v)) = m (g.base 4 + v) := by
    intro v hv
    have h1 := hA.par_eq v hv
    have h2 := hA.map.opp (hA.par_lt v hv)
    rw [show T.par v = M.opp ⟨m (g.base 4 + v), hA.par_lt v hv⟩ from (by omega), M.opp_opp]
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨⟨v, h2⟩, by grind, ?_⟩
    rcases h3 with h3 | h3
    · grind
    · left; apply Fin.ext; rw [auto hA.par_eq]; omega
  · rintro ⟨v, hv, h3⟩
    refine ⟨v, by grind, v.2, ?_⟩
    rcases h3 with h3 | h3
    · right; rw [h3, hA.par_eq v hv]
    grind

theorem teP_exec {F : Type} {M : CombMap (Fin g.μ) F (Fin g.N)} {T : SpanTree M}
 (hw : WordsBounded W c) (hG : GR g c) (hA : AF g M T c.nmem) (hμ : 0 < g.μ)
    (hO : g.bO + g.N ≤ g.A0) (hW : g.END ≤ W) :
    runs P W teP c (5 * g.N + 11 * g.μ + 15) c', WordsBounded W c' ∧
      PFr StBRG (fun a => g.base 10 ≤ a ∧ a < g.base 10 + g.N) c c' ∧
      ∀ d : Fin g.N, (c'.nmem (g.base 10 + d) = 1 ∧ T.IsTreeDart d) ∨
        (c'.nmem (g.base 10 + d) = 0 ∧ ¬ T.IsTreeDart d) := by
  have hU := g.U_ge; have hE := g.END_eq; have b4 := g.base_eq 4; have b10 := g.base_eq 10
  unfold teP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3, r4, hone1, hzero1, hr1⟩ : runsEq P W (block [.copyN 130540 130034, .copyN 130541 130021, .copyN 130542 130040,
        .copyN 130543 130011, .copyN 130544 130014]) c 5 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130540 = g.base 4 ∧
      c1.nreg 130541 = g.bO ∧ c1.nreg 130542 = g.base 10 ∧ c1.nreg 130543 = g.μ ∧
      c1.nreg 130544 = g.N ∧ c1.nreg 130001 = 1 ∧
      c1.nreg 130009 = 0 ∧ PFr StBRG (fun a => g.base 10 ≤ a ∧ a < g.base 10 + g.N) c c1 := by
    exec_block
    refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl,
      by grind⟩⟩
    · exact auto hG.rbase 4
    · exact hG.rO
    · exact auto hG.rbase 10
    · exact hG.rμ
    · exact hG.rN
    · exact hG.one
    · exact hG.zero
    · simp only; unfold StBRG at hr
      repeat (rw [auto Machine.upd_other])
  obtain ⟨c', k, e, hk, hw', hf', hv⟩ := auto teStmt_exec (P := P) hw1 hone1 hzero1 r0 r1 r2 r3 r4 hμ
    _ _ _ _ _ fun v h1 h2 => by
      rw [hm1]
      have hp : c.nmem (g.base 4 + v) < g.N := hA.par_lt ⟨v, h2⟩ ((show ∀ v _ h2, (⟨v, h2⟩ : Fin g.μ) ≠ T.root by
          intro v h1 h2 e; have := congrArg Fin.val e; rw [hA.root] at this; grind) v h1 h2)
      refine ⟨hp, by omega, ?_⟩
      rw [hA.map.opp hp]; omega
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', hr1.trans (auto hf'.mono), fun d => ?_⟩
  grind [teSet_iff]

/-- **Stage B1.** -/
def stageB1 : Stmt := fpP ;; fpiP ;; attP ;; teP ;; starP

/-- **The facts of stage B1.** -/
structure B1F (g : GV) {F : Type} [Fintype F] [DecidableEq F] (M : CombMap (Fin g.μ) F (Fin g.N))
    (T : SpanTree M) (a : F → Fin g.N) (ha : ∀ f, M.face (a f) = f) (m : ℕ → ℕ) : Prop where
  fp : ∀ d : Fin g.N, m (g.base 7 + d) = M.fperm d
  fpi : ∀ d : Fin g.N, m (g.base 8 + d) = (M.fperm⁻¹ d : Fin g.N)
  att : ∀ d : Fin g.N, m (g.base 9 + d) = a (M.face d)
  so : ∀ d : Fin g.N, m (g.base 11 + d) = M.opp d ∧ m (g.base 11 + g.N + d) = 2 * g.N + d ∧
    m (g.base 11 + 2 * g.N + d) = g.N + d
  sr : ∀ d : Fin g.N, m (g.base 14 + d) = 2 * g.N + M.fperm d ∧ m (g.base 14 + g.N + d) = d ∧
    m (g.base 14 + 2 * g.N + d) = g.N + (M.fperm⁻¹ d : Fin g.N)
  sf : ∀ d : Fin g.N, m (g.base 17 + d) = d ∧ m (g.base 17 + g.N + d) = d ∧
    m (g.base 17 + 2 * g.N + d) = (M.fperm⁻¹ d : Fin g.N)
  sfirst : ∀ d : Fin g.N, m (g.base 20 + d) = d
  sdb : ∀ x, (m (g.base 21 + enc g.N x) = 1 ↔ (starTree T a ha).IsTreeDart x)

theorem B1F.congr {F : Type} [Fintype F] [DecidableEq F]
    {M : CombMap (Fin g.μ) F (Fin g.N)} {T : SpanTree M} {a : F → Fin g.N}
    {ha : ∀ f, M.face (a f) = f} (h : B1F g M T a ha m)
    (he : ∀ x, g.base 7 ≤ x → x < g.base 24 → m' x = m x) : B1F g M T a ha m' := by
  have hU := g.U_ge
  have b7 := g.base_eq 7; have b8 := g.base_eq 8; have b9 := g.base_eq 9; have b11 := g.base_eq 11
  have b14 := g.base_eq 14; have b17 := g.base_eq 17; have b20 := g.base_eq 20
  have b21 := g.base_eq 21; have b24 := g.base_eq 24
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_,
    fun d => ?_, fun x => ?_⟩
  · grind [fp]
  · grind [fpi]
  · grind [att]
  · grind [so]
  · rwd [he, auto he (g.base 14 + g.N + d),
      auto he (g.base 14 + 2 * g.N + d)]; exact h.sr d
  · grind [sf]
  · grind [sfirst]
  · have := enc_lt x; rwd [he]; exact h.sdb x

open Classical in
theorem stageB1_exec {F : Type} [Fintype F] [DecidableEq F]
    {M : CombMap (Fin g.μ) F (Fin g.N)} {T : SpanTree M} (hw : WordsBounded W c)
    (hG : GR g c) (hA : AF g M T c.nmem) (hμ : 0 < g.μ) (hO : g.bO + g.N ≤ g.A0)
    (hR : g.bR + g.N ≤ g.A0) (hV : g.bV + g.N ≤ g.A0) (hW : g.END ≤ W) :
    runs P W stageB1 c (172 * g.N + 11 * g.μ + 150) c', WordsBounded W c' ∧
      PFr StBRG (fun a => g.base 7 ≤ a ∧ a < g.base 24) c c' ∧
      ∃ a ha, B1F g M T a ha c'.nmem := by
  have_hU_2
  have b7 := g.base_eq 7; have b8 := g.base_eq 8; have b9 := g.base_eq 9; have b10 := g.base_eq 10
  have b11 := g.base_eq 11; have b24 := g.base_eq 24
  have b5 := g.base_eq 5; have hGR : ∀ {c1 : Config} {Am : ℕ → Prop}, PFr StBRG Am c c1 → GR g c1 := fun hf =>
    hG.frame fun r hr => auto hf.1 r
  have hmono : ∀ {c0 c1 : Config} {Am : ℕ → Prop}, PFr StBRG Am c0 c1 →
      (∀ a, Am a → g.base 7 ≤ a ∧ a < g.base 24) →
      PFr StBRG (fun a => g.base 7 ≤ a ∧ a < g.base 24) c0 c1 :=
    fun hf hAm => auto hf.mono
  -- FP
  obtain ⟨c1, k1, x1, hk1, hw1, hf1, hfp1⟩ := auto fpP_exec (P := P) hw hG hA.map
  have f1 := hmono hf1 fun a h => by omega
  -- FPI
  obtain ⟨c2, k2, x2, hk2, hw2, hf2, hfpi2⟩ := fpiP_exec (P := P) hw1 (hGR f1) hfp1 hW
  have f2 := f1.trans (hmono hf2 fun a h => by omega)
  have hfp2 : ∀ d : Fin g.N, c2.nmem (g.base 7 + d) = M.fperm d := fun d => by
    rwd [hf2.2.2.2.2]; grind
  -- ATT
  obtain ⟨c3, k3, x3, hk3, hw3, hf3, hatt3⟩ := attP_exec (P := P) hw2 (hGR f2) hfp2 hW
  have f3 := f2.trans (hmono hf3 fun a h => by omega)
  -- the representatives
  set fpf : ℕ → ℕ := fun y => c2.nmem (g.base 7 + y) with hfpf
  have hinj : InjOn fpf g.N := auto fp_injOn
  obtain ⟨a, ha, hatt⟩ := att_fun (M := M) (att := fun d => c3.nmem (g.base 9 + d))
    (fun d => by
      rw [hatt3 d d.2]; exact lt_of_le_of_lt (minOrb_le _) d.2)
    (fun d h => by
      have ho := minOrb_orb (f := fpf) d
      obtain ⟨i, hi⟩ := ho
      have hm : minOrb fpf d < g.N := by grind
      obtain ⟨j⟩ := exists_lt_per_of_iterate hinj hm i
      have := auto (auto face_orbit (fp := fpf) _ ⟨_, hm⟩ d).mpr
      grind)
    fun d e h => by
      rw [hatt3 d d.2, hatt3 e e.2]
      obtain ⟨i, -, hi⟩ := (auto face_orbit (fp := fpf) _ d e).mp h.symm
      exact (minOrb_eq hinj d.2 ⟨i, hi⟩).symm
  -- TE
  obtain ⟨c4, k4, x4, hk4, hw4, hf4, hte4⟩ := auto teP_exec (P := P) hw3 (hGR f3) (auto hA.congr _
      fun a ha' => f3.2.2.2.2 a (by unfold KeepA at ha'; omega))
  have f4 := f3.trans (hmono hf4 fun a h => by omega)
  have hfp4 : ∀ d : Fin g.N, c4.nmem (g.base 7 + d) = M.fperm d := fun d => by
    rwd [hf4.2.2.2.2, hf3.2.2.2.2]; grind
  have hfpi4 : ∀ d : Fin g.N, c4.nmem (g.base 8 + d) = (M.fperm⁻¹ d) := fun d => by
    rwd [hf4.2.2.2.2, hf3.2.2.2.2]; grind
  have hatt4 : ∀ d : Fin g.N, c4.nmem (g.base 9 + d) = a (M.face d) := fun d => by
    rwd [hf4.2.2.2.2]; grind
  -- the star arrays
  obtain ⟨c5, k5, x5, hk5, hw5, hf5, hst⟩ := starP_exec (P := P) hw4 (hGR f4)
    (fun j hj => by rw [hfp4 ⟨j, hj⟩]; omega)
    (fun j hj => by rw [hfpi4 ⟨j, hj⟩]; omega) hO hW
  refine ⟨c5, k1 + (k2 + (k3 + (k4 + k5))), x1 ;; x2 ;; x3 ;; x4 ;; x5,
    by omega, hw5, f4.trans (hf5.mono (fun r h => by grind) fun a h => by
        omega), a, ha, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_,
    fun d => ?_, fun d => ?_, fun x => ?_⟩⟩
  · rwd [hf5.2.2.2.2]; grind
  · rwd [hf5.2.2.2.2]; grind
  · rwd [hf5.2.2.2.2]; grind
  · obtain ⟨h1, h2, h3, -⟩ := hst d d.2
    refine ⟨?_, h2, h3⟩
    rw [h1, (fun a ha' => auto f4.2.2.2.2 a) _ (by omega)]; exact hA.map.opp d.2
  · grind
  · grind
  · grind
  · rcases_x
    · rw [show enc g.N (Sum.inl d) = d from rfl, (hst d d.2).2.2.2.2.2.2.2.2.2.2.1, starTree_isTreeDart_inl]
      rcases hte4 d with ⟨t1⟩ | ⟨t1⟩
      all_goals grind
    · rw [show enc g.N (Sum.inr (Sum.inl d)) = g.N + d from rfl,
        show g.base 21 + (g.N + d) = g.base 21 + g.N + d by omega, (hst d d.2).2.2.2.2.2.2.2.2.2.2.2.1, hatt4 d,
        starTree_isTreeDart_inl_inr]
      by_cases hd : ((a (M.face d) : Fin g.N) : ℕ) = d
      · grind
      · rw [ite_eq_right hd]
        omega
    · rw [show enc g.N (Sum.inr (Sum.inr d)) = 2 * g.N + d from rfl,
        show g.base 21 + (2 * g.N + d) = g.base 21 + 2 * g.N + d by omega, (hst d d.2).2.2.2.2.2.2.2.2.2.2.2.2, hatt4 d,
        starTree_isTreeDart_inr_inr]
      by_cases hd : ((a (M.face d) : Fin g.N) : ℕ) = d
      · grind
      · rw [ite_eq_right hd]
        omega
