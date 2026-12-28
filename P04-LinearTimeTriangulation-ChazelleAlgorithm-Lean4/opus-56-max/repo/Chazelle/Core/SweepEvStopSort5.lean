module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopSort4

/-!
# The sweep (WP-D), stage 2: sorting the raw stop records, part 5 (task S)

The program `ssSrt`:
1. `ssIdx`: the indices `0 … S - 1` in fresh memory (at the entry allocator `A`, saved in `srA0`);
2. `SortR.sortStmt ssCmp` on them (`SortR.sort_meets`): a sorted permutation `L` at `srSB`;
3. `ssAllocL`: the two output arrays `sB` (stop records) and `aB = sB + 5 S` (auxiliary records),
   ten words per raw record;
4. `ssDedup`: the dedupe pass (`ssDedup_exec`).

**`sortTask : SortTask`** (constant `κ = 40000`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam SortR
@[expose] public section

/-! ## The program -/

variable {W : ℕ}

def ssIdxHead : List Instr := [.copyN srA0 ALLOC, .copyN srIB ALLOC, .constN srI 0]

def ssIdxBody : List Instr := [.addN srA srIB srI, .storeN srA srI, .addN srI srI K1]

/-- The indices `0 … S - 1` at the allocator. -/
def ssIdx : Stmt :=
  block ssIdxHead ;; .whileLtN srI gRC (block ssIdxBody) ;; .instr (.addN ALLOC ALLOC gRC)

/-- The inputs of the sort. -/
def ssSortIn : List Instr := [.copyN 30003 srIB, .copyN 30004 gRC]

/-- The output arrays. -/
def ssAllocL : List Instr :=
  [.copyN srSB 30005, .copyN sB ALLOC, .addN srT gRC gRC, .addN srT srT srT, .addN srT srT gRC,
    .addN aB sB srT, .addN ALLOC ALLOC srT, .addN ALLOC ALLOC srT, .constN sC 0, .constN srJ 0]

/-- **The sort task.** -/
def ssSrt : Stmt :=
  ssIdx ;; block ssSortIn ;; sortStmt ssCmp ;; block ssAllocL ;; ssDedup

/-! ## The indices -/

set_option maxRecDepth 20000 in
theorem ssIdx_exec {P : Polygon} {c : Config} (hw : WordsBounded W c)
    (hK1 : c.nreg K1 = 1) (hroom : c.nreg ALLOC + c.nreg gRC + 1 ≤ W) :
    runsEq P W ssIdx c (5 * c.nreg gRC + 6) c',
      c'.nreg ALLOC = c.nreg ALLOC + c.nreg gRC ∧ c'.nreg srA0 = c.nreg ALLOC ∧
      c'.nreg srIB = c.nreg ALLOC ∧ (∀ i, i < c.nreg gRC → c'.nmem (c.nreg ALLOC + i) = i) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      keeps c' c [ALLOC, srA0, srIB, srI, srA] ∧
      sameRest c' c := by
  set A := c.nreg ALLOC with hA
  set S := c.nreg gRC with hS
  have e₀ := exec_regB (P := P) ssIdxHead hw (by simp only [ssIdxHead, okW, okWI]; grind)
  set c₁ := { c with nreg := regB c.nmem ssIdxHead c.nreg } with hc₁
  have v1 : keeps c₁ c [srA0, srIB, srI] := fun r a b d => by
    simp only [hc₁, ssIdxHead, regB, regI]
    grind
  have vI : c₁.nreg srI = 0 := by simp only [hc₁, ssIdxHead, regB, regI, upd_same]
  have vB : c₁.nreg srIB = A := by
    simp only [hc₁, ssIdxHead, regB, regI]
    grind
  have v0 : c₁.nreg srA0 = A := by
    simp only [hc₁, ssIdxHead, regB, regI]
    grind
  have vA : c₁.nreg ALLOC = A := by grind
  have vS : c₁.nreg gRC = S := by grind
  let I : ℕ → Config → Prop := fun i d => WordsBounded W d ∧ d.nreg srI = i ∧
    (∀ t, t < i → d.nmem (A + t) = t) ∧ sameBelow A d.nmem c.nmem ∧
    keeps d c₁ [srI, srA] ∧ d.rreg = c.rreg ∧ d.rmem = c.rmem ∧
    d.output = c.output
  obtain ⟨c₂, e₁, w₂, hI2, ht2, hm2, hr2, rr2, rm2, o2⟩ :=
    auto while_exact (W := W) (a := srI) (b := gRC) (body := block ssIdxBody) I S 3
      _
      _
      (fun i d ⟨hwd, hi, ht, hm, hr, rr, rm, o⟩ hlt => by
        have dB : d.nreg srIB = A := by grind
        have dK : d.nreg K1 = 1 := by grind
        have x₁ := auto Exec.addN (P := P) hwd srA srIB srI
        have x₂ := Exec.storeN (P := P) x₁.wb_right srA srI
        have x₃ := auto Exec.addN (P := P) x₂.wb_right srI srI K1
        refine ⟨_, Exec.block_cons x₁ (Exec.block_cons x₂ (Exec.block_cons x₃
          (Exec.block_nil x₃.wb_right))), x₃.wb_right, ?_, by grind, by grind,
          by grind, rr, rm, o⟩
        all_goals grind)
      0 c₁ (by grind [WordsBounded]) (Nat.zero_le _)
  have gA : c₂.nreg ALLOC = A := by grind
  have gS : c₂.nreg gRC = S := by grind
  refine ⟨_, _, e₀ ;; e₁ ;; auto Exec.addN w₂ ALLOC ALLOC gRC, by grind [ssIdxHead], ?_, ?_, ?_, ?_, ?_,
    by grind, rr2, rm2, o2⟩
  all_goals grind

section
variable (m f : ℕ → ℕ)

set_option maxRecDepth 20000 in
theorem ssAllocL_val :
    regB m ssAllocL f srSB = f 30005 ∧ regB m ssAllocL f sB = f ALLOC ∧
    regB m ssAllocL f aB = f ALLOC + (f gRC + f gRC + (f gRC + f gRC) + f gRC) ∧
    regB m ssAllocL f ALLOC = f ALLOC + (f gRC + f gRC + (f gRC + f gRC) + f gRC) +
      (f gRC + f gRC + (f gRC + f gRC) + f gRC) ∧
    regB m ssAllocL f sC = 0 ∧ regB m ssAllocL f srJ = 0 ∧
    ∀ r, r ≠ srSB → r ≠ sB → r ≠ srT → r ≠ aB → r ≠ ALLOC → r ≠ sC → r ≠ srJ →
      regB m ssAllocL f r = f r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r a b d e g h i => ?_⟩
  all_goals simp only [ssAllocL, regB, regI, srSB, sB, srT, aB, ALLOC, sC, srJ, gRC, sw,
    Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true]
  simp only [upd_apply]
  grind

set_option maxRecDepth 20000 in
theorem ssAllocL_ok
    (h : f ALLOC + 10 * f gRC ≤ W) : okW W m ssAllocL f := by
  simp only [ssAllocL, okW, okWI, regI, srSB, sB, srT, aB, ALLOC, sC, srJ, gRC, sw,
    Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true, true_and,
    and_true]
  grind
