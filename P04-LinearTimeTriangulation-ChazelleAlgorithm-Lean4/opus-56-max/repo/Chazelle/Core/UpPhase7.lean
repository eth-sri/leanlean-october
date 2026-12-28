module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase6
public import Chazelle.Core.UpPhaseArith

/-!
# WP-J up phase, part 7: the length and the descriptor of a chain

* `lenS`: `len = min (2^g, n - 1 - s)` in `170017` (`lenS_exec`);
* `descU`: the descriptor of chain `(g, i)` in `170030`: grade `0` by `desc0S`, grade `g ≥ 1` by
  the union of the children `2i`, `2i + 1` of grade `g - 1` (their row at `170014`, the entry
  offset `6i` in `170035`, `2i + 1` in `170036`, the child count in `170012`), or the child `2i`
  itself (`descU_exec`).
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41 WalkKey

@[expose] public section

variable {c : Config} {n1 s pg TD hp i g R cnt : ℕ}

/-- `len := min (2^g, n - 1 - s)`. -/
def lenS : Stmt := block [.subN 170033 170028 170016] ;;
  .ifLtN 170033 170010 (block [.copyN 170017 170033]) (block [.copyN 170017 170010])

/-- The descriptor of a chain of grade `g ≥ 1`. -/
def descGS : Stmt := block [.addN 170034 170014 170035, .loadN 160035 170034] ;;
  .ifLtN 170036 170012
    (block [.addN 170034 170034 170022, .loadN 160036 170034] ;;
      unionS ;; block [.copyN 170030 160037])
    (block [.copyN 170030 160035])

/-- **The descriptor of chain `(g, i)`.** -/
def descU : Stmt := .ifLtN 170007 170020 (desc0S ;; block [.copyN 170030 170060]) descGS

section proofs

variable {P : Polygon} {W : ℕ}

theorem lenS_exec (hw : WordsBounded W c)
    (h28 : c.nreg 170028 = n1) (h16 : c.nreg 170016 = s) (h10 : c.nreg 170010 = pg) :
    runs P W lenS c 4 c', WordsBounded W c' ∧
      c'.nreg 170017 = min pg (n1 - s) ∧
      keeps c' c [170017, 170033] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  obtain ⟨c1, k1, e1, hk1, hw1, i33, fr1, hm1, hrr1, hrm1, ho1⟩ : runsEq P W (block [.subN 170033 170028 170016]) c 1 c1,
    WordsBounded W c1 ∧
      c1.nreg 170033 = n1 - s ∧ keeps c1 c [170033] ∧
      c1.nmem = c.nmem ∧ sameRest c1 c := by
    exec_block
    grind
  by_cases h : c1.nreg 170033 < c1.nreg 170010
  · obtain ⟨c2, k2, e2, hk2, hw2, i17, fr2, hm2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.copyN 170017 170033]) c1 1 c2,
    WordsBounded W c2 ∧
        c2.nreg 170017 = c1.nreg 170033 ∧ keeps c2 c1 [170017] ∧
        c2.nmem = c1.nmem ∧ sameRest c2 c1 := by
      exec_block
      grind
    refine ⟨c2, k1 + (k2 + 1), e1 ;; .ifLtN_true h e2, by omega, hw2, ?_,
      by grind⟩
    grind
  · obtain ⟨c2, k2, e2, hk2, hw2, i17, fr2, hm2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.copyN 170017 170010]) c1 1 c2,
    WordsBounded W c2 ∧
        c2.nreg 170017 = c1.nreg 170010 ∧ keeps c2 c1 [170017] ∧
        c2.nmem = c1.nmem ∧ sameRest c2 c1 := by
      exec_block
      grind
    refine ⟨c2, k1 + (k2 + 2), e1 ;; .ifLtN_false h e2, by omega, hw2, ?_,
      by grind⟩
    grind

section
variable (hG : P.GoodEnv) (hWn : P.n + 3 ≤ W) (hw : WordsBounded W c)
include hG hWn hw

/-- **The descriptor of a grade-0 chain** (the edge `v_i v_{i+1}`). -/
theorem descU_exec0
    (h07 : c.nreg 170007 = 0) (h20 : c.nreg 170020 = 1) (hA : c.nreg ALLOC = TD)
    (h04 : c.nreg 170004 = hp) (h16 : c.nreg 170016 = i) (h01 : c.nreg 170001 = P.n)
    (h23 : c.nreg 170023 = 5) (hi : i + 2 ≤ P.n) (hH : HostAt c.nmem hp (Host.whole P.n))
    (hhp : hp + 7 ≤ TD) (hW : TD + 5 ≤ W) (hW8 : 8 ≤ W) :
    runs P W descU c 1902 c', WordsBounded W c' ∧
      c'.nreg ALLOC = TD + 5 ∧ c'.nreg 170030 = TD ∧ c'.nmem TD = hp ∧
      (∀ C : Chain, C.P = P.sheared → C.s = gradeStart 0 i → C.m = gradeLen P.n 0 i →
        ChainDescAt c'.nmem TD P.sheared (Host.whole P.n) C) ∧
      (∀ a, (a < TD ∨ TD + 5 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ D0RG r → r ≠ 170030 → bandOf r ≠ bBrute → Bk r = false → r ≠ ALLOC) ∧
      (∀ r, Bk r = false → bandOf r ≠ bUp → bandOf r ≠ bBrute → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  have_hAl
  obtain ⟨c1, k1, e1, hk1, hw1, h1A, h160, w0, hdesc, hm1, fr1, frr1, hrm1, ho1⟩ :=
    auto desc0S_exec
  obtain ⟨c2, k2, e2, hk2, hw2, o30, fr2, hm2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.copyN 170030 170060]) c1 1 c2,
    WordsBounded W c2 ∧
      c2.nreg 170030 = c1.nreg 170060 ∧ keeps c2 c1 [170030] ∧
      c2.nmem = c1.nmem ∧ sameRest c2 c1 := by
    exec_block
    grind
  have hH1 : HostAt c1.nmem hp (Host.whole P.n) :=
    auto hostAt_agree (A := TD) hH rfl
  refine ⟨c2, k1 + k2 + 1, auto .ifLtN_true _ (e1 ;; e2), by omega, hw2,
    by grind⟩

set_option maxHeartbeats 16000000 in
/-- **The descriptor of a chain of grade `g ≥ 1`** from its children. -/
theorem descU_execG
    (h07 : c.nreg 170007 = g) (hg : 1 ≤ g) (h20 : c.nreg 170020 = 1)
    (hA : c.nreg ALLOC = TD) (h14 : c.nreg 170014 = R) (h35 : c.nreg 170035 = 6 * i)
    (h36 : c.nreg 170036 = 2 * i + 1) (h12 : c.nreg 170012 = cnt) (h22 : c.nreg 170022 = 3)
    (h23 : c.nreg 170023 = 5) (hcnt : cnt = gradeCount P.n (g - 1))
    (hi : i < gradeCount P.n g) (hn : 2 ≤ P.n)
    (hL : ∀ C : Chain, C.P = P.sheared → C.s = gradeStart (g - 1) (2 * i) →
      C.m = gradeLen P.n (g - 1) (2 * i) →
      ChainDescAt c.nmem (c.nmem (R + 6 * i)) P.sheared (Host.whole P.n) C)
    (hLh : c.nmem (c.nmem (R + 6 * i)) = hp) (hL5 : c.nmem (R + 6 * i) + 5 ≤ TD)
    (hR : 2 * i + 1 < cnt → ∀ C : Chain, C.P = P.sheared → C.s = gradeStart (g - 1) (2 * i + 1) →
      C.m = gradeLen P.n (g - 1) (2 * i + 1) →
      ChainDescAt c.nmem (c.nmem (R + 6 * i + 3)) P.sheared (Host.whole P.n) C)
    (hRh : 2 * i + 1 < cnt → c.nmem (c.nmem (R + 6 * i + 3)) = hp)
    (hR5 : 2 * i + 1 < cnt → c.nmem (R + 6 * i + 3) + 5 ≤ TD)
    (hhp : hp + 7 ≤ TD) (hW : TD + 5 ≤ W) (hWR : R + 6 * i + 3 ≤ W) :
    runs P W descU c 320 c', WordsBounded W c' ∧
      TD ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ TD + 5 ∧ c'.nreg 170030 + 5 ≤ c'.nreg ALLOC ∧
      c'.nmem (c'.nreg 170030) = hp ∧
      (∀ C : Chain, C.P = P.sheared → C.s = gradeStart g i → C.m = gradeLen P.n g i →
        ChainDescAt c'.nmem (c'.nreg 170030) P.sheared (Host.whole P.n) C) ∧
      sameBelow TD c'.nmem c.nmem ∧
      (agreesOn r c' c, ¬ DescRG r → Bk r = false → r ≠ 160035 → r ≠ 160036 → r ≠ 160037 → r ≠ 160024 →
        r ≠ 170030 → r ≠ 170034 → r ≠ ALLOC) ∧
      (∀ r, Bk r = false → r ≠ 160049 → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  have hgg : g - 1 + 1 = g := by omega
  have_hQn
  obtain ⟨c1, k1, e1, hk1, hw1, l34, l35, fr1, hm1, hrr1, hrm1, ho1⟩ : runsEq P W (block [.addN 170034 170014 170035, .loadN 160035 170034]) c 2 c1,
    WordsBounded W c1 ∧ c1.nreg 170034 = R + 6 * i ∧ c1.nreg 160035 = c.nmem (R + 6 * i) ∧
      keeps c1 c [170034, 160035] ∧ c1.nmem = c.nmem ∧
      sameRest c1 c := by
    exec_block
    all_goals grind
  set BL := c.nmem (R + 6 * i) with hBL
  have hs0 : gradeStart g i = gradeStart (g - 1) (2 * i) := by
    grind
  by_cases hr : 2 * i + 1 < cnt
  · -- two children
    obtain ⟨c2, k2, e2, hk2, hw2, l34', l36, fr2, hm2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.addN 170034 170034 170022, .loadN 160036 170034]) c1 2 c2,
      WordsBounded W c2 ∧ c2.nreg 170034 = R + 6 * i + 3 ∧
        c2.nreg 160036 = c.nmem (R + 6 * i + 3) ∧
        keeps c2 c1 [170034, 160036] ∧ c2.nmem = c1.nmem ∧
        sameRest c2 c1 := by
      exec_block
      all_goals grind
    set BR := c.nmem (R + 6 * i + 3) with hBR
    obtain ⟨hl2, hsum, hsR⟩ := auto gradeLen_succ_two (g := g - 1) (i := i)
    rw [hgg] at hsum
    obtain ⟨CL, hCLP, hCLs, hCLm⟩ : ∃ C : Chain, C.P = P.sheared ∧
        C.s = gradeStart (g - 1) (2 * i) ∧ C.m = gradeLen P.n (g - 1) (2 * i) := by
      exact ⟨⟨P.sheared, _, _, by grind, by omega⟩, rfl, rfl, rfl⟩
    obtain ⟨CR, hCRP, hCRs, hCRm⟩ : ∃ C : Chain, C.P = P.sheared ∧
        C.s = gradeStart (g - 1) (2 * i + 1) ∧ C.m = gradeLen P.n (g - 1) (2 * i + 1) := by
      have hfit := auto gradeLen_fit
      exact ⟨⟨P.sheared, _, _, auto gradeLen_pos, by omega⟩, rfl, rfl, rfl⟩
    have g2 : keeps c2 c [170034, 160035, 160036] :=
      by grind
    obtain ⟨c3, k3, e3, hk3, hw3, u3A, u37, u3h, udesc, hm3, fr3, frr3, hrm3, ho3⟩ :=
      auto unionS_exec hG hWn hw2
        _
        _ l36
        _
        (by exact by grind)
        (by exact by grind)
        _ _ hhp hCLP hCRP
        _ _ hL5 (hR5 hr)
    obtain ⟨c4, k4, e4, hk4, hw4, o30, fr4, hm4, hrr4, hrm4, ho4⟩ : runsEq P W (block [.copyN 170030 160037]) c3 1 c4,
      WordsBounded W c4 ∧
        c4.nreg 170030 = c3.nreg 160037 ∧ keeps c4 c3 [170030] ∧
        c4.nmem = c3.nmem ∧ sameRest c4 c3 := by
      exec_block
      grind
    refine ⟨c4, k1 + (k2 + (k3 + k4) + 1) + 2,
      auto .ifLtN_false _ (e1 ;; auto .ifLtN_true _ (e2 ;; e3 ;; e4)), by omega, hw4,
      by grind⟩
  · -- one child
    obtain ⟨c2, k2, e2, hk2, hw2, o30⟩ : runsEq P W (block [.copyN 170030 160035]) c1 1 c2,
      WordsBounded W c2 ∧
        c2.nreg 170030 = c1.nreg 160035 ∧ keeps c2 c1 [170030] ∧
        c2.nmem = c1.nmem ∧ sameRest c2 c1 := by
      exec_block
      grind
    have hlen1 := auto gradeLen_succ_one (g := g - 1) (i := i)
    rw [hgg] at hlen1
    refine ⟨c2, k1 + (k2 + 2) + 2, auto .ifLtN_false _ (e1 ;; auto .ifLtN_false),
      by omega, hw2, by grind⟩
