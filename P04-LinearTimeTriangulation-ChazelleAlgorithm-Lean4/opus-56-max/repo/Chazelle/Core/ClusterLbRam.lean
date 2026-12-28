module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterSearch
public import Chazelle.Core.ClusterPhase

/-!
# WP-I, part 17: lower-bound search on the RAM

`lbStmt`: in a segment `[lo, hi)` of the item array `ACT` whose keys
`κ i = FPRE[FIRST[ACT[i]]]` are sorted, find the partition point of `κ i < key` by binary
lifting over the table `POW` of powers of two (`POW[j] = 2^j` for `j < LP`, `hi - lo < 2^LP`).
`lbStmt_exec`: at most `17 LP + 4` steps; the result `pos` has all keys before it below `key`
and none from it on (`LbInv.final`).

Registers: `130009` the constant `0`; `130300` `lo`, `130301` `hi`, `130310` `key`; output
`130311` `pos`; scratch `130312 … 130316`; bases `130320` (`ACT`), `130321` (`FIRST`),
`130322` (`FPRE`), `130323` (`POW`), `130324` `LP`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {c c' : Config}
  {lo hi key bACT bFIRST bFPRE bPOW LP pos j a b p1 p2 z bFSZ bUP L N x y : ℕ} {κ up : ℕ → ℕ}

/-- The probe at `pos + 2^j - 1`. -/
def lbProbe : Stmt := block [.addN 130314 130320 130316, .subN 130314 130314 130001,
    .loadN 130315 130314, .addN 130314 130321 130315, .loadN 130315 130314,
    .addN 130314 130322 130315, .loadN 130315 130314] ;;
  .ifLtN 130315 130310 (.instr (.copyN 130311 130316)) .skip

/-- One level of the search: `j := j - 1`, `p := 2^j`, probe if `pos + p ≤ hi`. -/
def lbBody : Stmt := block [.subN 130312 130312 130001, .addN 130314 130323 130312,
    .loadN 130313 130314, .addN 130316 130311 130313] ;;
  .ifLtN 130301 130316 .skip lbProbe

/-- **The lower-bound search.** -/
def lbStmt : Stmt := block [.copyN 130312 130324, .copyN 130311 130300] ;;
  .whileLtN 130009 130312 lbBody

/-- The registers written by the search. -/
def LbRG (r : ℕ) : Prop := 130311 ≤ r ∧ r ≤ 130316

attribute [grind =] LbRG

/-- The key of position `i`. -/
def keyOf (m : ℕ → ℕ) (bACT bFIRST bFPRE i : ℕ) : ℕ := m (bFPRE + m (bFIRST + m (bACT + i)))

section proofs

variable {P : Polygon} {W : ℕ}

/-- The registers read by the search. -/
structure LbRegs (c : Config) (lo hi key bACT bFIRST bFPRE bPOW LP : ℕ) : Prop where
  one : c.nreg 130001 = 1
  zero : c.nreg 130009 = 0
  rlo : c.nreg 130300 = lo
  rhi : c.nreg 130301 = hi
  rkey : c.nreg 130310 = key
  rACT : c.nreg 130320 = bACT
  rFIRST : c.nreg 130321 = bFIRST
  rFPRE : c.nreg 130322 = bFPRE
  rPOW : c.nreg 130323 = bPOW
  rLP : c.nreg 130324 = LP

theorem LbRegs.of_frame
    (h : LbRegs c lo hi key bACT bFIRST bFPRE bPOW LP)
    (hr : agreesOn r c' c, ¬ LbRG r) : LbRegs c' lo hi key bACT bFIRST bFPRE bPOW LP := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hr _ (by unfold LbRG; omega)]; assumption)

section
variable (hw : WordsBounded W c) (hR : LbRegs c lo hi key bACT bFIRST bFPRE bPOW LP)
  (hs : Sorted (keyOf c.nmem bACT bFIRST bFPRE) lo hi)
include hw hR hs

/-- **One level of the search.** -/
theorem lbBody_exec
    (hpos : c.nreg 130311 = pos) (hj : c.nreg 130312 = j + 1) (hjL : j < LP)
    (hpow : c.nmem (bPOW + j) = 2 ^ j) (hI : LbInv (keyOf c.nmem bACT bFIRST bFPRE) lo hi key pos (j + 1))
    (hwpow : bPOW + LP ≤ W) (hwact : bACT + hi ≤ W) (hw2 : hi + 2 ^ j ≤ W)
    (hwf : ∀ i, lo ≤ i → i < hi → bFIRST + c.nmem (bACT + i) ≤ W ∧
      bFPRE + c.nmem (bFIRST + c.nmem (bACT + i)) ≤ W) :
    runs P W lbBody c 15 c', c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ LbRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 130312 = j ∧
      ∃ pos', c'.nreg 130311 = pos' ∧ LbInv (keyOf c.nmem bACT bFIRST bFPRE) lo hi key pos' j := by
  have hle := hI.le_hi
  have hlo := hI.lo_le
  obtain ⟨hstep1⟩ := LbInv.step hs hI
  have hp1 := Nat.one_le_two_pow (n := j)
  -- load the power and form `pos + 2^j`
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, hj1, hpos1, ht1, hr1, hrr1, hrm1, ho1⟩ : runsEq P W (block [.subN 130312 130312 130001, .addN 130314 130323 130312,
        .loadN 130313 130314, .addN 130316 130311 130313]) c 4 c1,
    WordsBounded W c1 ∧
      c1.nmem = c.nmem ∧ c1.nreg 130312 = j ∧ c1.nreg 130311 = pos ∧
      c1.nreg 130316 = pos + 2 ^ j ∧ (agreesOn r c1 c, ¬ LbRG r) ∧
      sameRest c1 c := by
    exec_block
    all_goals grind [LbRegs.rPOW, LbRegs.one]
  have hR1 := hR.of_frame hr1
  by_cases hbig : hi < pos + 2 ^ j
  · -- out of range: skip
    subst hk1
    refine ⟨c1, 4 + (0 + 1), e1 ;; .ifLtN_true (by grind [LbRegs.rhi])
      (.skip hw1), by omega, hm1, hr1, hrr1, hrm1, ho1, hj1, pos, hpos1, ?_⟩
    grind
  · -- probe the key at `pos + 2^j - 1`
    have hin : lo ≤ pos + 2 ^ j - 1 ∧ pos + 2 ^ j - 1 < hi := ⟨by omega, by omega⟩
    obtain ⟨hwa, hwb⟩ := hwf _ hin.1 hin.2
    rw [← hm1] at hwa hwb
    obtain ⟨c2, k2, e2, hk2', hw2', hm2, hk2, hr2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.addN 130314 130320 130316, .subN 130314 130314 130001,
          .loadN 130315 130314, .addN 130314 130321 130315, .loadN 130315 130314,
          .addN 130314 130322 130315, .loadN 130315 130314]) c1 7 c2,
      WordsBounded W c2 ∧
        c2.nmem = c1.nmem ∧
        c2.nreg 130315 = keyOf c1.nmem bACT bFIRST bFPRE (pos + 2 ^ j - 1) ∧
        keeps c2 c1 [130314, 130315] ∧ sameRest c2 c1 := by
      exec_block
      · grind [LbRegs.rACT]
      · grind [LbRegs.rACT, LbRegs.rFIRST, LbRegs.one]
      · grind [LbRegs.rFPRE, LbRegs.rACT, LbRegs.rFIRST, LbRegs.one]
      · refine ⟨rfl, ‹_›, rfl, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl⟩
        · config_simp; rw [hR1.rFPRE, hR1.rFIRST, hR1.rACT, ht1, hR1.one,
            show bACT + (pos + 2 ^ j) - 1 = bACT + (pos + 2 ^ j - 1) by omega]; rfl
        · simp only [Machine.upd_apply, h1, h2, ite_false]
    subst hk1 hk2'
    have hkey2 : c2.nreg 130310 = key := by grind [LbRegs.rkey]
    have hkk : c2.nreg 130315 = keyOf c.nmem bACT bFIRST bFPRE (pos + 2 ^ j - 1) := by
      grind
    have hframe : ∀ c3 : Config, (agreesOn r c3 c2, ¬ LbRG r) →
        agreesOn r c3 c, ¬ LbRG r := by
      grind
    by_cases hlt : keyOf c.nmem bACT bFIRST bFPRE (pos + 2 ^ j - 1) < key
    · refine ⟨_, 4 + ((7 + (1 + 1)) + 2), e1 ;; .ifLtN_false (by grind [LbRegs.rhi])
        (e2 ;; auto .ifLtN_true _ (Exec.copyN hw2' 130311 130316)), by omega, ?_, ?_, ?_, ?_,
        ?_, ?_, pos + 2 ^ j, ?_, by grind⟩ <;> grind
    · refine ⟨c2, 4 + ((7 + (0 + 2)) + 2), e1 ;; .ifLtN_false (by grind [LbRegs.rhi])
        (e2 ;; auto .ifLtN_false _ (.skip hw2')), by omega,
        hm2.trans hm1, by grind, hrr2.trans hrr1, hrm2.trans hrm1,
        ho2.trans ho1, by grind, pos,
        by grind⟩

/-- **The lower-bound search.**  At the end `pos` (register `130311`) is the partition point of
the sorted keys of `[lo, hi)` for `key`; only the scratch registers change. -/
theorem lbStmt_exec
    (hlh : lo ≤ hi)
    (hpow : ∀ j, j < LP → c.nmem (bPOW + j) = 2 ^ j) (hLP : hi - lo < 2 ^ LP)
    (hwpow : bPOW + LP ≤ W) (hwact : bACT + hi ≤ W) (hw2 : hi + 2 ^ LP ≤ W)
    (hwf : ∀ i, lo ≤ i → i < hi → bFIRST + c.nmem (bACT + i) ≤ W ∧
      bFPRE + c.nmem (bFIRST + c.nmem (bACT + i)) ≤ W) :
    runs P W lbStmt c (17 * LP + 4) c', c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ LbRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ lo ≤ c'.nreg 130311 ∧ c'.nreg 130311 ≤ hi ∧
      (∀ i, lo ≤ i → i < c'.nreg 130311 → keyOf c.nmem bACT bFIRST bFPRE i < key) ∧
      (∀ i, c'.nreg 130311 ≤ i → i < hi → key ≤ keyOf c.nmem bACT bFIRST bFPRE i) := by
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, hj1, hpos1, hr1, hrr1, hrm1, ho1⟩ : runsEq P W (block [.copyN 130312 130324, .copyN 130311 130300]) c 2 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130312 = LP ∧ c1.nreg 130311 = lo ∧
      (agreesOn r c1 c, ¬ LbRG r) ∧ sameRest c1 c := by
    exec_block
    grind [LbRegs.rLP, LbRegs.rlo]
  obtain ⟨c', k, e, ⟨hw', hm', hr', hrr', hrm', ho', j, pos, hj, hpos, hjL, hI⟩, htest, hk⟩ :=
    auto Exec.whileLtN_potential (W := W) (b := 130312)
    (fun c' => WordsBounded W c' ∧ c'.nmem = c.nmem ∧ (agreesOn r c' c, ¬ LbRG r) ∧
      c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧ c'.output = c.output ∧
      ∃ j pos, c'.nreg 130312 = j ∧ c'.nreg 130311 = pos ∧ j ≤ LP ∧
        LbInv (keyOf c.nmem bACT bFIRST bFPRE) lo hi key pos j)
    (fun c' => 17 * c'.nreg 130312) _
    (fun c2 ⟨hw2', hm2, hr2, hrr2, hrm2, ho2, j, pos, hj, hpos, hjL, hI⟩ htest => by
      have hR2 := hR.of_frame hr2
      rw [hR2.zero, hj] at htest
      obtain_j
      have hp : 2 ^ j' ≤ 2 ^ LP := auto Nat.pow_le_pow_right
      obtain ⟨c3, k3, e3, hk3, hm3, hr3, hrr3, hrm3, ho3, hj3, pos', hpos3, hI3⟩ :=
        auto lbBody_exec (P := P)
      refine ⟨c3, k3, e3, ⟨e3.wb_right, hm3.trans hm2, by grind,
        hrr3.trans hrr2, hrm3.trans hrm2, ho3.trans ho2, j', pos', hj3, hpos3, by grind⟩, ?_⟩
      omega)
    ⟨hw1, hm1, hr1, hrr1, hrm1, ho1, LP, lo, hj1, hpos1, le_rfl, LbInv.init hlh hLP⟩
  rw [(hR.of_frame hr').zero, hj] at htest
  have_hj0_2
  obtain ⟨fin1⟩ := LbInv.final hs hI
  refine ⟨c', k1 + k, e1 ;; e, by omega, hm', hr', hrr', hrm', ho',
    by rw [hpos]; exact hI.lo_le, by rw [hpos]; exact hI.le_hi, by grind⟩

end


/-! ## The good test -/

/-- `key := FPRE[z]`. -/
def goodPre1 : Stmt := block [.addN 130333 130322 130330, .loadN 130310 130333]

/-- Save the first count, `key := FPRE[z] + FSZ[z]`. -/
def goodPre2 : Stmt := block [.copyN 130332 130311, .addN 130333 130325 130330,
  .loadN 130334 130333, .addN 130310 130310 130334]

/-- `2 cnt` and the comparison with `W`. -/
def goodFin : Stmt := block [.subN 130334 130311 130332, .addN 130334 130334 130334] ;;
  .ifLtN 130302 130334 (.instr (.constN 130331 1)) (.instr (.constN 130331 0))

/-- **The good test** of the face in `130330`: `130331 := 1` iff more than half of the segment
has its key in the preorder interval of the face. -/
def goodStmt : Stmt := goodPre1 ;; lbStmt ;; goodPre2 ;; lbStmt ;; goodFin

/-- The registers written by the good test. -/
def GoodRG (r : ℕ) : Prop := 130310 ≤ r ∧ r ≤ 130316 ∨ 130331 ≤ r ∧ r ≤ 130334

attribute [grind =] GoodRG

/-- The keys of `[lo, hi)` in the half-open interval `[a, b)`. -/
def cntIn (κ : ℕ → ℕ) (lo hi a b : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter fun i => a ≤ κ i ∧ κ i < b).card

/-- Counting a key interval with two partition points. -/
theorem cntIn_eq
    (h1 : lo ≤ p1 ∧ p1 ≤ hi) (h2 : lo ≤ p2 ∧ p2 ≤ hi)
    (b1 : ∀ i, lo ≤ i → i < p1 → κ i < a) (a1 : ∀ i, p1 ≤ i → i < hi → a ≤ κ i)
    (b2 : ∀ i, lo ≤ i → i < p2 → κ i < b) (a2 : ∀ i, p2 ≤ i → i < hi → b ≤ κ i) :
    cntIn κ lo hi a b = p2 - p1 := by
  unfold cntIn
  rw [show (Finset.Ico lo hi).filter (fun i => a ≤ κ i ∧ κ i < b) = Finset.Ico p1 p2 by
      grind, Nat.card_Ico]

/-- The registers read by the good test. -/
structure GoodRegs (c : Config) (lo hi z bACT bFIRST bFPRE bPOW LP bFSZ : ℕ) : Prop where
  one : c.nreg 130001 = 1
  zero : c.nreg 130009 = 0
  rlo : c.nreg 130300 = lo
  rhi : c.nreg 130301 = hi
  rACT : c.nreg 130320 = bACT
  rFIRST : c.nreg 130321 = bFIRST
  rFPRE : c.nreg 130322 = bFPRE
  rPOW : c.nreg 130323 = bPOW
  rLP : c.nreg 130324 = LP
  rW : c.nreg 130302 = hi - lo
  rz : c.nreg 130330 = z
  rFSZ : c.nreg 130325 = bFSZ

section
variable (h : GoodRegs c lo hi z bACT bFIRST bFPRE bPOW LP bFSZ)
include h

theorem GoodRegs.lb :
    LbRegs c lo hi (c.nreg 130310) bACT bFIRST bFPRE bPOW LP :=
  ⟨h.one, h.zero, h.rlo, h.rhi, rfl, h.rACT, h.rFIRST, h.rFPRE, h.rPOW, h.rLP⟩

theorem GoodRegs.of_frame
    (hr : agreesOn r c' c, ¬ GoodRG r) :
    GoodRegs c' lo hi z bACT bFIRST bFPRE bPOW LP bFSZ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hr _ (by unfold GoodRG; omega)]; assumption)

end

/-- **The good test.** -/
theorem goodStmt_exec (hw : WordsBounded W c)
    (hR : GoodRegs c lo hi z bACT bFIRST bFPRE bPOW LP bFSZ)
    (hs : Sorted (keyOf c.nmem bACT bFIRST bFPRE) lo hi) (hlh : lo ≤ hi)
    (hpow : ∀ j, j < LP → c.nmem (bPOW + j) = 2 ^ j) (hLP : hi - lo < 2 ^ LP)
    (hwpow : bPOW + LP ≤ W) (hwact : bACT + hi ≤ W) (hw2 : hi + 2 ^ LP ≤ W)
    (hwf : ∀ i, lo ≤ i → i < hi → bFIRST + c.nmem (bACT + i) ≤ W ∧
      bFPRE + c.nmem (bFIRST + c.nmem (bACT + i)) ≤ W)
    (hwz : bFPRE + z ≤ W ∧ bFSZ + z ≤ W ∧ c.nmem (bFPRE + z) + c.nmem (bFSZ + z) ≤ W)
    (hwh : 2 * hi ≤ W) :
    runs P W goodStmt c (34 * LP + 25) c', c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ GoodRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 130331 ≤ 1 ∧
      (c'.nreg 130331 = 1 ↔ hi - lo < 2 * cntIn (keyOf c.nmem bACT bFIRST bFPRE) lo hi
        (c.nmem (bFPRE + z)) (c.nmem (bFPRE + z) + c.nmem (bFSZ + z))) := by
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, hkey1, hr1⟩ : runsEq P W goodPre1 c 2 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧
      c1.nreg 130310 = c.nmem (bFPRE + z) ∧ keeps c1 c [130333, 130310] ∧
      sameRest c1 c := by
    exec_block
    all_goals grind [GoodRegs.rz, GoodRegs.rFPRE]
  have hR1 : GoodRegs c1 lo hi z bACT bFIRST bFPRE bPOW LP bFSZ :=
    by grind [GoodRegs.of_frame]
  have hL1 := hR1.lb
  rw [hkey1] at hL1
  obtain ⟨c2, k2, e2, hk2, hm2, hr2, hrr2, hrm2, ho2, hp1a, hp1b, hb1, ha1⟩ :=
    auto lbStmt_exec (P := P)
  rw [hm1] at hb1 ha1
  have hkey2 : c2.nreg 130310 = c.nmem (bFPRE + z) := by grind
  set p1 := c2.nreg 130311
  have hw2' := e2.wb_right
  -- save `p1`, key := FPRE[z] + FSZ[z]
  obtain ⟨c3, k3, e3, hk3, hw3, hm3, hs3, hkey3, hr3⟩ : runsEq P W goodPre2 c2 4 c3,
    WordsBounded W c3 ∧ c3.nmem = c.nmem ∧
      c3.nreg 130332 = p1 ∧ c3.nreg 130310 = c.nmem (bFPRE + z) + c.nmem (bFSZ + z) ∧
      keeps c3 c2 [130332, 130333, 130334, 130310] ∧
      sameRest c3 c2 := by
    exec_block
    all_goals grind [GoodRegs.rFSZ, GoodRegs.rz]
  have hL3 := (show GoodRegs c3 lo hi z bACT bFIRST bFPRE bPOW LP bFSZ by grind [GoodRegs.of_frame]).lb
  rw [hkey3] at hL3
  obtain ⟨c4, k4, e4, hk4, hm4, hr4, hrr4, hrm4, ho4, hp2a, hp2b, hb2, ha2⟩ :=
    auto lbStmt_exec (P := P)
  rw [hm3] at hb2 ha2
  have hs4 : c4.nreg 130332 = p1 := by grind
  set p2 := c4.nreg 130311
  have hw4 := e4.wb_right
  have hcnt :=
    cntIn_eq (by omega) (by omega) hb1 ha1 hb2 ha2
  -- the comparison
  obtain ⟨c5, k5, e5, hk5, hw5, hm5⟩ : runsEq P W (block [.subN 130334 130311 130332, .addN 130334 130334 130334]) c4 2 c5,
    WordsBounded W c5 ∧ c5.nmem = c4.nmem ∧ c5.nreg 130334 = 2 * (p2 - p1) ∧
      keeps c5 c4 [130334] ∧ sameRest c5 c4 := by
    exec_block
    all_goals grind
  have hW5 : c5.nreg 130302 = hi - lo := by
    grind [GoodRegs.rW]
  have hframe : ∀ c6 : Config, (keeps c6 c5 [130331]) →
      agreesOn r c6 c, ¬ GoodRG r := by
    grind
  subst hk1 hk3 hk5
  by_cases hgood : c5.nreg 130302 < c5.nreg 130334
  · refine ⟨_, 2 + (k2 + (4 + (k4 + (2 + (1 + 1))))), e1 ;; e2 ;; e3 ;; e4 ;;
      e5 ;; .ifLtN_true hgood (auto Exec.constN hw5 130331 1), by omega, ?_, by grind,
      by grind, by grind,
      by grind, by simp, ?_⟩
    all_goals grind
  · refine ⟨_, 2 + (k2 + (4 + (k4 + (2 + (1 + 2))))), e1 ;; e2 ;; e3 ;; e4 ;;
      e5 ;; .ifLtN_false hgood (auto Exec.constN hw5 130331 0), by omega, ?_, by grind,
      by grind, by grind,
      by grind, by simp, ?_⟩
    all_goals grind

/-! ## The climb -/

/-- One level of the climb: `j := j - 1`, `base := base - N`, `z := UP_j[x]`, move if bad. -/
def climbBody : Stmt := block [.subN 130342 130342 130001, .subN 130343 130343 130328,
    .addN 130333 130343 130341, .loadN 130330 130333] ;;
  goodStmt ;; .ifLtN 130331 130001 (.instr (.copyN 130341 130330)) .skip

/-- The climb loop and the final parent step `f := UP_0[x]`. -/
def climbLoop : Stmt := block [.copyN 130341 130340, .copyN 130342 130345,
    .copyN 130343 130327] ;;
  .whileLtN 130009 130342 climbBody ;; block [.addN 130333 130326 130341,
    .loadN 130344 130333]

/-- **The climb** from `y` (register `130340`) to the centroid `f` (register `130344`). -/
def climbStmt : Stmt := .instr (.copyN 130330 130340) ;;
  goodStmt ;; .ifLtN 130331 130001 climbLoop (.instr (.copyN 130344 130340))

/-- The registers written by the climb. -/
def ClimbRG (r : ℕ) : Prop := GoodRG r ∨ r = 130330 ∨ (130341 ≤ r ∧ r ≤ 130344)

attribute [grind =] ClimbRG

/-- The good predicate of the segment `[lo, hi)`. -/
def GdF (m : ℕ → ℕ) (bACT bFIRST bFPRE bFSZ lo hi z : ℕ) : Prop :=
  hi - lo < 2 * cntIn (keyOf m bACT bFIRST bFPRE) lo hi (m (bFPRE + z)) (m (bFPRE + z) + m (bFSZ + z))

/-- The static hypotheses of the good test and the climb (everything but the tested face). -/
structure ClimbCtx (c : Config) (lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N : ℕ) : Prop where
  one : c.nreg 130001 = 1
  zero : c.nreg 130009 = 0
  rlo : c.nreg 130300 = lo
  rhi : c.nreg 130301 = hi
  rACT : c.nreg 130320 = bACT
  rFIRST : c.nreg 130321 = bFIRST
  rFPRE : c.nreg 130322 = bFPRE
  rPOW : c.nreg 130323 = bPOW
  rLP : c.nreg 130324 = LP
  rW : c.nreg 130302 = hi - lo
  rFSZ : c.nreg 130325 = bFSZ
  rUP : c.nreg 130326 = bUP
  rUPE : c.nreg 130327 = bUP + L * N
  rN : c.nreg 130328 = N
  rL : c.nreg 130345 = L

section
variable (h : ClimbCtx c lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N)
include h

theorem ClimbCtx.of_frame
    (hr : agreesOn r c' c, ¬ ClimbRG r) :
    ClimbCtx c' lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N := by
  obtain_h1_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hr _ (by unfold ClimbRG GoodRG; omega)]; assumption)

theorem ClimbCtx.good
    (hz : c.nreg 130330 = z) :
    GoodRegs c lo hi z bACT bFIRST bFPRE bPOW LP bFSZ :=
  ⟨h.one, h.zero, h.rlo, h.rhi, h.rACT, h.rFIRST, h.rFPRE, h.rPOW, h.rLP, h.rW, hz, h.rFSZ⟩

end

/-- The static memory hypotheses of the climb. -/
structure ClimbMem (m : ℕ → ℕ) (W lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N : ℕ)
    (up : ℕ → ℕ) : Prop where
  sorted : Sorted (keyOf m bACT bFIRST bFPRE) lo hi
  lh : lo ≤ hi
  pow : ∀ j, j < LP → m (bPOW + j) = 2 ^ j
  hLP : hi - lo < 2 ^ LP
  wpow : bPOW + LP ≤ W
  wact : bACT + hi ≤ W
  w2 : hi + 2 ^ LP ≤ W
  wf : ∀ i, lo ≤ i → i < hi → bFIRST + m (bACT + i) ≤ W ∧
    bFPRE + m (bFIRST + m (bACT + i)) ≤ W
  wz : ∀ z, z < N → bFPRE + z ≤ W ∧ bFSZ + z ≤ W ∧ m (bFPRE + z) + m (bFSZ + z) ≤ W
  wh : 2 * hi ≤ W
  up_lt : ∀ g, g < N → up g < N
  tab : ∀ j, j < L → ∀ g, g < N → m (bUP + j * N + g) = up^[2 ^ j] g
  wup : bUP + L * N ≤ W

section
variable (hw : WordsBounded W c) (hC : ClimbCtx c lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N)
  (hM : ClimbMem c.nmem W lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N up)
include hw hC hM

/-- The good test in the climb context. -/
theorem good_in_ctx
    (hz : c.nreg 130330 = z) (hzN : z < N) :
    runs P W goodStmt c (34 * LP + 25) c', c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ GoodRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 130331 ≤ 1 ∧
      (c'.nreg 130331 = 1 ↔ GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi z) :=
  goodStmt_exec hw (hC.good hz) hM.sorted hM.lh hM.pow hM.hLP hM.wpow hM.wact hM.w2 hM.wf
    (hM.wz z hzN) hM.wh

/-- **One level of the climb.** -/
theorem climbBody_exec
    (hx : c.nreg 130341 = x) (hj : c.nreg 130342 = j + 1) (hjL : j < L)
    (hb : c.nreg 130343 = bUP + (j + 1) * N) (hxN : x < N)
    (hI : ClimbInv up (GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi) x (j + 1))
    (hanc : ∃ n, up^[n] y = x) :
    runs P W climbBody c (34 * LP + 32) c', c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ ClimbRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 130342 = j ∧ c'.nreg 130343 = bUP + j * N ∧
      ∃ x', c'.nreg 130341 = x' ∧ x' < N ∧
        ClimbInv up (GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi) x' j ∧ ∃ n, up^[n] y = x' := by
  obtain ⟨hs1, hs2⟩ := hI.step
  have hzN : up^[2 ^ j] x < N := by
    have : ∀ n g, g < N → up^[n] g < N := by
      intro n; induction n with
      | zero => intro g hg; exact hg
      | succ n ih => intro g hg; rw [Function.iterate_succ_apply]; grind [ClimbMem.up_lt]
    grind
  have htab := hM.tab j hjL x hxN
  have hjN : bUP + j * N + x ≤ W := by
    have : j * N + x < L * N := by
      calc j * N + x < j * N + N := by omega
        _ = (j + 1) * N := by ring
        _ ≤ L * N := Nat.mul_le_mul_right _ hjL
    have := hM.wup; omega
  -- load `z := UP_j[x]`
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, hj1, hb1, hz1, hr1⟩ : runsEq P W (block [.subN 130342 130342 130001, .subN 130343 130343 130328,
        .addN 130333 130343 130341, .loadN 130330 130333]) c 4 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ c1.nreg 130342 = j ∧
      c1.nreg 130343 = bUP + j * N ∧ c1.nreg 130330 = up^[2 ^ j] x ∧
      keeps c1 c [130342, 130343, 130333, 130330] ∧
      sameRest c1 c := by
    have hbj : bUP + (j + 1) * N - N = bUP + j * N := by
      grind
    exec_block
    all_goals grind [ClimbCtx.rN, ClimbCtx.one]
  obtain ⟨c2, k2, e2, hk2⟩ :=
    good_in_ctx (P := P) hw1 (by grind [ClimbCtx.of_frame]) (show ClimbMem c1.nmem W lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N up by
      grind) hz1 hzN
  have hz2 : c2.nreg 130330 = up^[2 ^ j] x := by
    grind
  have hframe : ∀ c3 : Config, (keeps c3 c2 [130341]) →
      agreesOn r c3 c, ¬ ClimbRG r := by
    grind
  obtain ⟨n, hn⟩ := hanc
  subst hk1
  by_cases hbad : c2.nreg 130331 < c2.nreg 130001
  · -- not good: move
    refine ⟨_, 4 + (k2 + (1 + 1)), e1 ;; e2 ;; .ifLtN_true hbad (Exec.copyN e2.wb_right 130341 130330), by omega,
      by grind, by grind, by grind,
      by grind, by grind, by grind, by grind,
      up^[2 ^ j] x, by grind, hzN, hs1 (by grind [ClimbCtx.one]), 2 ^ j + n, ?_⟩
    rw [Function.iterate_add_apply, hn]
  · refine ⟨c2, 4 + (k2 + (0 + 2)), e1 ;; e2 ;; .ifLtN_false hbad (.skip e2.wb_right),
      by omega, by grind, by grind, by grind,
      by grind, by grind, by grind, by grind, x, by
        grind, hxN, hs2 (by grind [ClimbCtx.one]), n, hn⟩

/-- **The climb**: from `y < N` (register `130340`), the face `f` in register `130344` is `y` if
`y` is good, and otherwise the parent of an ancestor `x` of `y` that is not good while its parent
is.  Needs the `2^L`-th ancestor of `y` to be good. -/
theorem climbStmt_exec
    (hy : c.nreg 130340 = y) (hyN : y < N) (hL : 0 < L)
    (hroot : GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi (up^[2 ^ L] y)) :
    runs P W climbStmt c ((34 * LP + 34) * (L + 2) + 10) c', c'.nmem = c.nmem ∧
      (agreesOn r c' c, ¬ ClimbRG r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧ c'.nreg 130344 < N ∧
      ((GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi y ∧ c'.nreg 130344 = y) ∨
        ∃ x n, up^[n] y = x ∧ ¬ GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi x ∧
          GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi (up x) ∧ c'.nreg 130344 = up x) := by
  have e0 := Exec.copyN (P := P) hw 130330 130340
  set c0 := { c with nreg := upd c.nreg 130330 (c.nreg 130340) }
  have hC0 : ClimbCtx c0 lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N :=
    by grind [ClimbCtx.of_frame]
  obtain ⟨c1, k1, e1, hk1, hm1, hr1, hrr1, hrm1, ho1, hle1, hg1⟩ :=
    auto good_in_ctx (P := P) e0.wb_right
  have hm1' : c1.nmem = c.nmem := hm1
  rw [show c0.nmem = c.nmem from rfl] at hg1
  have hC1 : ClimbCtx c1 lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N :=
    auto hC0.of_frame
  have hy1 : c1.nreg 130340 = y := by
    grind
  have hframe1 : agreesOn r c1 c, ¬ ClimbRG r := by
    grind
  have hone1 := hC1.one
  by_cases hbad : c1.nreg 130331 < c1.nreg 130001
  · -- `y` is not good: the loop
    obtain ⟨c2, k2, e2, hk2, hw2, hm2, hx2, hj2, hb2, hr2⟩ : runsEq P W (block [.copyN 130341 130340, .copyN 130342 130345, .copyN 130343 130327]) c1 3 c2,
      WordsBounded W c2 ∧ c2.nmem = c1.nmem ∧ c2.nreg 130341 = y ∧
        c2.nreg 130342 = L ∧ c2.nreg 130343 = bUP + L * N ∧
        keeps c2 c1 [130341, 130342, 130343] ∧
        sameRest c2 c1 := by
      have := e1.wb_right
      exec_block
      grind [ClimbCtx.rUPE, ClimbCtx.rL]
    have hC2 : ClimbCtx c2 lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N :=
      by grind [ClimbCtx.of_frame]
    obtain ⟨c3, k3, e3, ⟨hw3, hm3, hr3, hrr3, hrm3, ho3, x, j, hx3, hj3, hb3, hxN, hjL, hI3,
        hanc3⟩, htest, hk3⟩ :=
      auto Exec.whileLtN_potential (W := W) (b := 130342)
      (fun c' => WordsBounded W c' ∧ c'.nmem = c.nmem ∧
        (agreesOn r c' c2, ¬ ClimbRG r) ∧ c'.rreg = c2.rreg ∧ c'.rmem = c2.rmem ∧
        c'.output = c2.output ∧ ∃ x j, c'.nreg 130341 = x ∧ c'.nreg 130342 = j ∧
          c'.nreg 130343 = bUP + j * N ∧ x < N ∧ j ≤ L ∧
          ClimbInv up (GdF c.nmem bACT bFIRST bFPRE bFSZ lo hi) x j ∧ ∃ n, up^[n] y = x)
      (fun c' => (34 * LP + 34) * c'.nreg 130342) _
      (fun c4 ⟨hw4, hm4, hr4, hrr4, hrm4, ho4, x, j, hx4, hj4, hb4, hxN4, hjL4, hI4, hanc4⟩
          htest => by
        have hC4 := hC2.of_frame hr4
        rw [hC4.zero, hj4] at htest
        obtain_j
        have hM4 : ClimbMem c4.nmem W lo hi bACT bFIRST bFPRE bPOW LP bFSZ bUP L N up := by
          grind
        rw [← hm4] at hI4
        obtain ⟨c5, k5, e5, hk5, hm5, hr5, hrr5, hrm5, ho5, hj5, hb5, x', hx5, hxN5, hI5, hanc5⟩ :=
          auto climbBody_exec (P := P)
        rw [hm4] at hI5
        refine ⟨c5, k5, e5, ⟨e5.wb_right, hm5.trans hm4, by grind,
          hrr5.trans hrr4, hrm5.trans hrm4, ho5.trans ho4, x', j', hx5, hj5, hb5, hxN5, by omega,
          hI5, hanc5⟩, ?_⟩
        rw [hj5, hj4]
        grind)
      ⟨e2.wb_right, hm2.trans hm1', by omega, rfl, rfl, rfl, y, L, hx2, hj2, hb2, hyN,
        le_rfl, ⟨by
        grind, hroot⟩, 0, rfl⟩
    rw [(hC2.of_frame hr3).zero, hj3] at htest
    have_hj0_2
    obtain ⟨hfb⟩ := hI3.final
    -- `f := UP_0[x]`
    have htab := hM.tab 0 hL x hxN
    simp only [Nat.zero_mul, add_zero, pow_zero, Function.iterate_one] at htab
    have hwx : bUP + x ≤ W := by
      have := hM.wup
      have : x < L * N := lt_of_lt_of_le hxN (by nlinarith)
      omega
    obtain ⟨c4, k4, e4, hk4, hw4, hm4, hf4⟩ : runsEq P W (block [.addN 130333 130326 130341, .loadN 130344 130333]) c3 2 c4,
      WordsBounded W c4 ∧ c4.nmem = c3.nmem ∧ c4.nreg 130344 = up x ∧
        keeps c4 c3 [130333, 130344] ∧ sameRest c4 c3 := by
      exec_block
      all_goals grind [ClimbCtx.rUP]
    subst hk2 hk4
    refine ⟨c4, _, e0 ;; e1 ;; .ifLtN_true hbad
      (e2 ;; e3 ;; e4), ?_, hm4.trans hm3, by grind, ?_, ?_, ?_, ?_, ?_⟩
    · have : (34 * LP + 34) * (L + 2) = (34 * LP + 34) * L + 2 * (34 * LP + 34) := by ring
      grind
    all_goals grind [ClimbMem.up_lt]
  · -- `y` is good
    refine ⟨_, 1 + (k1 + (1 + 2)), e0 ;; e1 ;; .ifLtN_false hbad (Exec.copyN e1.wb_right 130344 130340), by grind, hm1', ?_, ?_, ?_,
      ?_, ?_, by grind⟩
    all_goals grind
