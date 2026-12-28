module

public import Chazelle.Auto
public import Chazelle.Core.ClusterClassRam
public import Chazelle.Core.ClusterBfsRam

/-!
# WP-I, part 29: one partition pass on the RAM

`passStmt`: for `i = lo, …, hi - 1`, the item `v = TMP[i]` is *selected* if it is not marked
(`DF[v] ≠ 1`) and its key `FPRE[FIRST[v]]` passes the class test `ClassTest mode a b`; a
selected item is appended: `ACT[ptr] := v`, `POS[v] := ptr`, `ptr := ptr + 1`.

`passMem`: the memory and pointer after `j` steps, by recursion; `passStmt_exec`: the loop
computes it.

Registers: `130300` `lo`, `130301` `hi`, `130637 … 130639` the class parameters, static `130650`
(`TMP`), `130651` (`ACT`), `130652` (`POS`), `130653` (`DF`), `130654` (`FIRST`), `130655`
(`FPRE`); the pointer `130656`; the counter `130657`; scratch `130658 … 130661`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {c c' : Config} {lo hi mode a b bTMP bACT bPOS bDF bFIRST bFPRE j j' e μ x v p κ N : ℕ}

instance (mode a b κ : ℕ) : Decidable (ClassTest mode a b κ) := by
  unfold ClassTest; infer_instance

/-- Append `v` (register `130658`). -/
def appendB : Stmt := block [.addN 130661 130651 130656, .storeN 130661 130658,
  .addN 130661 130652 130658, .storeN 130661 130656, .addN 130656 130656 130001]

/-- The test on the key (register `130659`) and the append. -/
def ctestB : Stmt := .ifLtN 130659 130638 (.instr (.constN 130660 0))
    (.ifLtN 130659 130639 (.instr (.constN 130660 1)) (.instr (.constN 130660 0))) ;;
  .ifLtN 130637 130001 .skip (.ifLtN 130001 130637
    (.ifLtN 130660 130001 appendB .skip) (.ifLtN 130009 130660 appendB .skip))

/-- One item of the pass. -/
def passBody : Stmt := block [.addN 130661 130650 130657, .loadN 130658 130661,
    .addN 130661 130653 130658, .loadN 130660 130661] ;;
  ifNe1 130660 (block [.addN 130661 130654 130658, .loadN 130661 130661,
      .addN 130661 130655 130661, .loadN 130659 130661] ;; ctestB) ;;
    .instr (.addN 130657 130657 130001)

/-- **A partition pass** over `[lo, hi)`. -/
def passStmt : Stmt := .instr (.copyN 130657 130300) ;; .whileLtN 130657 130301 passBody

/-- The registers written by a pass. -/
def PassRG (r : ℕ) : Prop := 130656 ≤ r ∧ r ≤ 130661

attribute [grind =] PassRG

/-- The selection predicate of position `i`. -/
def SelP (m : ℕ → ℕ) (bTMP bDF bFIRST bFPRE mode a b i : ℕ) : Prop :=
  m (bDF + m (bTMP + i)) ≠ 1 ∧ ClassTest mode a b (m (bFPRE + m (bFIRST + m (bTMP + i))))

open Classical in
/-- The memory and the pointer after `j` steps of the pass from position `lo` and pointer `e`. -/
noncomputable def passMem (m0 : ℕ → ℕ) (sel : ℕ → Prop) (bACT bPOS bTMP lo e : ℕ) :
    ℕ → (ℕ → ℕ) × ℕ
  | 0 => (m0, e)
  | j + 1 =>
    let q := passMem m0 sel bACT bPOS bTMP lo e j
    if sel (lo + j) then
      (upd (upd q.1 (bACT + q.2) (m0 (bTMP + (lo + j)))) (bPOS + m0 (bTMP + (lo + j))) q.2,
        q.2 + 1)
    else q

/-- The static registers of a pass. -/
structure PassCtx (c : Config) (lo hi mode a b bTMP bACT bPOS bDF bFIRST bFPRE : ℕ) : Prop where
  one : c.nreg 130001 = 1
  zero : c.nreg 130009 = 0
  rlo : c.nreg 130300 = lo
  rhi : c.nreg 130301 = hi
  rmode : c.nreg 130637 = mode
  ra : c.nreg 130638 = a
  rb : c.nreg 130639 = b
  rTMP : c.nreg 130650 = bTMP
  rACT : c.nreg 130651 = bACT
  rPOS : c.nreg 130652 = bPOS
  rDF : c.nreg 130653 = bDF
  rFIRST : c.nreg 130654 = bFIRST
  rFPRE : c.nreg 130655 = bFPRE

theorem PassCtx.of_frame
    (h : PassCtx c lo hi mode a b bTMP bACT bPOS bDF bFIRST bFPRE)
    (hr : agreesOn r c' c, ¬ PassRG r) :
    PassCtx c' lo hi mode a b bTMP bACT bPOS bDF bFIRST bFPRE := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hr _ (by unfold PassRG; omega)]; assumption)

/-- The static memory of a pass: the read arrays are disjoint from the written ones. -/
structure PassMem (m : ℕ → ℕ) (W lo hi bTMP bACT bPOS bDF bFIRST bFPRE μ N : ℕ) : Prop where
  lh : lo ≤ hi
  item_lt : ∀ i, lo ≤ i → i < hi → m (bTMP + i) < μ
  first_lt : ∀ v, v < μ → m (bFIRST + v) < N
  wTMP : bTMP + hi ≤ W
  wACT : bACT + hi ≤ W
  wPOS : bPOS + μ ≤ W
  wDF : bDF + μ ≤ W
  wFIRST : bFIRST + μ ≤ W
  wFPRE : bFPRE + N ≤ W
  hiW : hi + 1 ≤ W
  -- the written ranges `ACT[lo, hi)` and `POS[0, μ)` avoid the read arrays
  dTA : bTMP + hi ≤ bACT + lo ∨ bACT + hi ≤ bTMP + lo
  dTP : bTMP + hi ≤ bPOS ∨ bPOS + μ ≤ bTMP + lo
  dDA : bDF + μ ≤ bACT + lo ∨ bACT + hi ≤ bDF
  dDP : bDF + μ ≤ bPOS ∨ bPOS + μ ≤ bDF
  dFA : bFIRST + μ ≤ bACT + lo ∨ bACT + hi ≤ bFIRST
  dFP : bFIRST + μ ≤ bPOS ∨ bPOS + μ ≤ bFIRST
  dRA : bFPRE + N ≤ bACT + lo ∨ bACT + hi ≤ bFPRE
  dRP : bFPRE + N ≤ bPOS ∨ bPOS + μ ≤ bFPRE
  dAP : bACT + hi ≤ bPOS ∨ bPOS + μ ≤ bACT + lo

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (m0 : ℕ → ℕ) (sel : ℕ → Prop)

/-- The pointer of a pass stays within `[e, e + j]`. -/
theorem passMem_ptr (bACT bPOS bTMP lo e : ℕ) (j : ℕ) :
    e ≤ (passMem m0 sel bACT bPOS bTMP lo e j).2 ∧
      (passMem m0 sel bACT bPOS bTMP lo e j).2 ≤ e + j := by
  classical
  induction j with
  | zero => simp [passMem]
  | succ j ih =>
    grind [passMem]

/-- The pointer of a pass grows. -/
theorem passMem_ptr_mono (bACT bPOS bTMP lo e : ℕ)
    (h : j ≤ j') :
    (passMem m0 sel bACT bPOS bTMP lo e j).2 ≤ (passMem m0 sel bACT bPOS bTMP lo e j').2 := by
  classical
  induction j' with
  | zero => grind
  | succ j' ih =>
    grind [passMem]

/-- A pass changes only `ACT` below the pointer and `POS[0, μ)` (for items below `μ`). -/
theorem passMem_other (j : ℕ)
    (hit : ∀ i, lo ≤ i → i < lo + j → m0 (bTMP + i) < μ)
    (hx : ¬ (bACT + e ≤ x ∧ x < bACT + (passMem m0 sel bACT bPOS bTMP lo e j).2) ∧
      ¬ (bPOS ≤ x ∧ x < bPOS + μ)) :
    (passMem m0 sel bACT bPOS bTMP lo e j).1 x = m0 x := by
  classical
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp := passMem_ptr m0 sel bACT bPOS bTMP lo e j
    have hmono := passMem_ptr_mono m0 sel bACT bPOS bTMP lo e (Nat.le_succ j)
    by_cases hs : sel (lo + j)
    · rw [show passMem m0 sel bACT bPOS bTMP lo e (j + 1) =
          (upd (upd (passMem m0 sel bACT bPOS bTMP lo e j).1
            (bACT + (passMem m0 sel bACT bPOS bTMP lo e j).2) (m0 (bTMP + (lo + j))))
            (bPOS + m0 (bTMP + (lo + j))) (passMem m0 sel bACT bPOS bTMP lo e j).2,
          (passMem m0 sel bACT bPOS bTMP lo e j).2 + 1) by
          grind [passMem]] at hx ⊢
      simp only at hx ⊢
      have := auto hit (lo + j)
      grind
    grind [passMem]

end

section
variable (hw : WordsBounded W c)
include hw

/-- **Append.** -/
theorem appendB_exec
    (hone : c.nreg 130001 = 1) (hA : c.nreg 130651 = bACT) (hP : c.nreg 130652 = bPOS)
    (hv : c.nreg 130658 = v) (hp : c.nreg 130656 = p) (hwA : bACT + p ≤ W) (hwP : bPOS + v ≤ W)
    (hpW : p + 1 ≤ W) :
    runsEq P W appendB c 5 c', WordsBounded W c' ∧
      c'.nmem = upd (upd c.nmem (bACT + p) v) (bPOS + v) p ∧ c'.nreg 130656 = p + 1 ∧
      keeps c' c [130656, 130660, 130661] ∧ sameRest c' c := by
  exec_block
  all_goals grind

/-- **The class test and the append.** -/
theorem ctestB_exec
    (hone : c.nreg 130001 = 1) (hzero : c.nreg 130009 = 0) (hA : c.nreg 130651 = bACT)
    (hP : c.nreg 130652 = bPOS) (hv : c.nreg 130658 = v) (hp : c.nreg 130656 = p)
    (hm : c.nreg 130637 = mode) (ha : c.nreg 130638 = a) (hb : c.nreg 130639 = b)
    (hk : c.nreg 130659 = κ)
    (hwA : bACT + p ≤ W) (hwP : bPOS + v ≤ W) (hpW : p + 1 ≤ W) :
    runs P W ctestB c 15 c', WordsBounded W c' ∧
      (c'.nmem = if ClassTest mode a b κ then upd (upd c.nmem (bACT + p) v) (bPOS + v) p
        else c.nmem) ∧
      c'.nreg 130656 = (if ClassTest mode a b κ then p + 1 else p) ∧
      keeps c' c [130656, 130660, 130661] ∧ sameRest c' c := by
  classical
  -- the interval test
  obtain ⟨c1, k1, e1, hk1, hw1, h1i, h1r, hrr1, hrm1, ho1, hm1⟩ : runs P W (.ifLtN 130659 130638 (.instr (.constN 130660 0))
        (.ifLtN 130659 130639 (.instr (.constN 130660 1)) (.instr (.constN 130660 0)))) c 5 c1,
    WordsBounded W c1 ∧ (c1.nreg 130660 = if a ≤ κ ∧ κ < b then 1 else 0) ∧
      keeps c1 c [130660] ∧ c1.rreg = c.rreg ∧ c1.rmem = c.rmem ∧
      c1.output = c.output ∧ c1.nmem = c.nmem := by
    by_cases h1 : c.nreg 130659 < c.nreg 130638
    · have e := auto Exec.constN (P := P) hw 130660 0
      refine ⟨_, _, .ifLtN_true h1 e, by omega, e.wb_right, ?_, by grind, rfl, rfl, rfl,
        rfl⟩
      all_goals grind
    · by_cases h2 : c.nreg 130659 < c.nreg 130639
      · have e := auto Exec.constN (P := P) hw 130660 1
        refine ⟨_, _, .ifLtN_false h1 (.ifLtN_true h2 e), by omega, e.wb_right, ?_,
          fun r hr => ?_, rfl, rfl, rfl, rfl⟩
        all_goals grind
      · have e := auto Exec.constN (P := P) hw 130660 0
        refine ⟨_, _, .ifLtN_false h1 (.ifLtN_false h2 e), by omega, e.wb_right, ?_,
          by grind, rfl, rfl, rfl, rfl⟩
        all_goals grind
  have r1 := h1r
  have hone1 := (auto r1 130001).trans hone
  have hm1' := (auto r1 130637).trans hm
  have happ := auto appendB_exec (P := P) hw1 hone1 ((auto r1 130651).trans hA) ((auto r1 130652).trans hP) ((auto r1 130658).trans hv) ((auto r1 130656).trans hp)
  obtain ⟨cA, kA, eA, hkA, hwA', hmA, hpA, hrA, hrrA, hrmA, hoA⟩ := happ
  have fin : ∀ c2 k2, Exec P W (.ifLtN 130637 130001 .skip (.ifLtN 130001 130637
      (.ifLtN 130660 130001 appendB .skip) (.ifLtN 130009 130660 appendB .skip))) c1 c2 k2 →
      k2 ≤ 10 → WordsBounded W c2 →
      (c2.nmem = if ClassTest mode a b κ then upd (upd c.nmem (bACT + p) v) (bPOS + v) p
        else c.nmem) →
      c2.nreg 130656 = (if ClassTest mode a b κ then p + 1 else p) →
      (keeps c2 c1 [130656, 130660, 130661]) →
      c2.rreg = c1.rreg → c2.rmem = c1.rmem →
      c2.output = c1.output → runs P W ctestB c 15 c', WordsBounded W c' ∧
      (c'.nmem = if ClassTest mode a b κ then upd (upd c.nmem (bACT + p) v) (bPOS + v) p
        else c.nmem) ∧
      c'.nreg 130656 = (if ClassTest mode a b κ then p + 1 else p) ∧
      keeps c' c [130656, 130660, 130661] ∧ sameRest c' c := by
    intro c2 k2 e2 hk2 hw2 hm2 hp2 hr2 hrr2 hrm2 ho2
    refine ⟨c2, k1 + k2, e1 ;; e2, by omega, hw2, hm2, hp2, fun r h1 h2 h3 => ?_,
      hrr2.trans hrr1, hrm2.trans hrm1, ho2.trans ho1⟩
    rw [auto hr2 r, r1 r h2]
  have hA0 : cA.nmem = upd (upd c.nmem (bACT + p) v) (bPOS + v) p := by grind
  by_cases hm0 : c1.nreg 130637 < c1.nreg 130001
  · -- mode 0: never
    rw [hm1', hone1] at hm0
    exact auto fin c1 _ (auto .ifLtN_true _ (.skip hw1)) _ hw1
      _ _ _ rfl rfl rfl
  · by_cases hm2 : c1.nreg 130001 < c1.nreg 130637
    · -- mode 2: outside the interval
      rw [hm1', hone1] at hm2
      by_cases hin : c1.nreg 130660 < c1.nreg 130001
      · exact auto fin cA _ (auto .ifLtN_false _
          (auto .ifLtN_true _ (.ifLtN_true hin eA)))
      · exact auto fin c1 _ (auto .ifLtN_false _
          (auto .ifLtN_true _ (.ifLtN_false hin (.skip hw1)))) _
          hw1 _ _ _ rfl rfl rfl
    · -- mode 1: inside the interval
      rw [hm1', hone1] at hm0 hm2
      by_cases hin : c1.nreg 130009 < c1.nreg 130660
      · exact auto fin cA _ (auto .ifLtN_false _
          (auto .ifLtN_false _ (.ifLtN_true hin eA)))
      · exact auto fin c1 _ (auto .ifLtN_false _
          (auto .ifLtN_false _ (.ifLtN_false hin (.skip hw1)))) _
          hw1 _ _ _ rfl rfl rfl

/-- **One item of the pass.** -/
theorem passBody_exec {m0 : ℕ → ℕ}
    (hC : PassCtx c lo hi mode a b bTMP bACT bPOS bDF bFIRST bFPRE)
    (hM : PassMem m0 W lo hi bTMP bACT bPOS bDF bFIRST bFPRE μ N)
    (hlo : lo ≤ e)
    (hfin : (passMem m0 (SelP m0 bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP lo e
      (hi - lo)).2 ≤ hi)
    (hj : lo + j < hi)
    (hmem : c.nmem = (passMem m0 (SelP m0 bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP lo e
      j).1)
    (hptr : c.nreg 130656 = (passMem m0 (SelP m0 bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP
      lo e j).2)
    (hi' : c.nreg 130657 = lo + j) :
    runs P W passBody c 30 c', WordsBounded W c' ∧
      c'.nmem = (passMem m0 (SelP m0 bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP lo e
        (j + 1)).1 ∧
      c'.nreg 130656 = (passMem m0 (SelP m0 bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP lo e
        (j + 1)).2 ∧
      c'.nreg 130657 = lo + j + 1 ∧
      (agreesOn r c' c, ¬ PassRG r) ∧ sameRest c' c := by
  classical
  set sel := SelP m0 bTMP bDF bFIRST bFPRE mode a b
  set q := passMem m0 sel bACT bPOS bTMP lo e j
  have hit := hM.item_lt
  have hq := passMem_ptr_mono m0 sel bACT bPOS bTMP lo e (show j ≤ hi - lo by omega)
  have hq0 := passMem_ptr m0 sel bACT bPOS bTMP lo e j
  have hread : ∀ x, ¬ (bACT + lo ≤ x ∧ x < bACT + hi) → ¬ (bPOS ≤ x ∧ x < bPOS + μ) →
      c.nmem x = m0 x := by
    intro x h1 h2
    rw [hmem]
    grind [passMem_other]
  set i := lo + j
  have hvμ := auto hit i
  set v := m0 (bTMP + i)
  have rv : c.nmem (bTMP + i) = v := hread _ (by have := hM.dTA; omega) (by have := hM.dTP; omega)
  have hfv := hM.first_lt v hvμ
  have rfi : c.nmem (bFIRST + v) = m0 (bFIRST + v) :=
    hread _ (by have := hM.dFA; omega) (by have := hM.dFP; omega)
  have rpr : c.nmem (bFPRE + m0 (bFIRST + v)) = m0 (bFPRE + m0 (bFIRST + v)) :=
    hread _ (by have := hM.dRA; omega) (by have := hM.dRP; omega)
  have := hM.wTMP; have := hM.wDF; have := hM.wFIRST; have := hM.wFPRE; have := hM.wACT
  have := hM.wPOS; have := hM.hiW
  -- the loads of `v` and `DF[v]`
  obtain ⟨c1, k1, e1, hk1, hw1, h1v, h1f, h1r, hrr1, hrm1, ho1, hm1⟩ : runsEq P W (block [.addN 130661 130650 130657, .loadN 130658 130661, .addN 130661 130653 130658,
        .loadN 130660 130661]) c 4 c1,
    WordsBounded W c1 ∧ c1.nreg 130658 = v ∧
      c1.nreg 130660 = m0 (bDF + v) ∧
      keeps c1 c [130658, 130660, 130661] ∧
      c1.rreg = c.rreg ∧ c1.rmem = c.rmem ∧ c1.output = c.output ∧ c1.nmem = c.nmem := by
    exec_block
    all_goals first | omega | (config_simp; simp only [hC.rTMP, hC.rDF, hi', rv]; omega) | skip
    refine ⟨rfl, ‹_›, by grind [PassCtx.rTMP], by
      config_simp; simp only [hC.rTMP, hC.rDF, hi', rv, show c.nmem (bDF + v) = m0 (bDF + v) from hread _ (by have := hM.dDA; omega) (by have := hM.dDP; omega)], fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [Machine.upd_apply]; split_ifs <;> first | omega
  have hC1 := hC.of_frame fun r hr => h1r r (by unfold PassRG at hr; omega)
    (by unfold PassRG at hr; omega) (by unfold PassRG at hr; omega)
  have hsel_def : passMem m0 sel bACT bPOS bTMP lo e (j + 1) =
      if sel i then (upd (upd q.1 (bACT + q.2) v) (bPOS + v) q.2, q.2 + 1) else q := by
    grind [passMem]
  -- the conditional part
  obtain ⟨c2, k2, e2, hk2, hw2, h2m, h2p, h2i, h2r, hrr2, hrm2, ho2⟩ : runs P W (ifNe1 130660 (block [.addN 130661 130654 130658, .loadN 130661 130661,
        .addN 130661 130655 130661, .loadN 130659 130661] ;; ctestB)) c1 23 c2,
    WordsBounded W c2 ∧ c2.nmem = (passMem m0 sel bACT bPOS bTMP lo e (j + 1)).1 ∧
      c2.nreg 130656 = (passMem m0 sel bACT bPOS bTMP lo e (j + 1)).2 ∧ c2.nreg 130657 = i ∧
      (agreesOn r c2 c1, ¬ PassRG r) ∧ sameRest c2 c1 := by
    refine weakenX (ifNe1_exec (K := 19) hw1 hC1.one 130660 (fun hne => ?_)
      fun heq => ?_) (by omega) fun c' h => h
    · obtain ⟨c3, k3, e3, hk3, hw3, h3k, h3r, hrr3, hrm3, ho3, hm3⟩ : runsEq P W (block [.addN 130661 130654 130658, .loadN 130661 130661, .addN 130661 130655 130661,
            .loadN 130659 130661]) c1 4 c3,
      WordsBounded W c3 ∧
          c3.nreg 130659 = m0 (bFPRE + m0 (bFIRST + v)) ∧
          keeps c3 c1 [130659, 130661] ∧ c3.rreg = c1.rreg ∧
          c3.rmem = c1.rmem ∧ c3.output = c1.output ∧ c3.nmem = c1.nmem := by
        exec_block
        all_goals first | omega |
          (config_simp; simp only [hC1.rFIRST, hC1.rFPRE, h1v, hm1, rfi]; omega) | skip
        refine ⟨rfl, ‹_›, by grind [PassCtx.rFIRST, PassCtx.rFPRE],
          fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
        simp only [Machine.upd_apply]; split_ifs <;> first | omega
      have r3 := h3r
      obtain ⟨c4, k4, e4, hk4, hw4, h4m, h4p, h4r, hrr4, hrm4, ho4⟩ := auto ctestB_exec (P := P)
        (v := v) (p := q.2) hw3
        ((r3 _ (by omega) (by omega)).trans hC1.one) ((r3 _ (by omega) (by omega)).trans hC1.zero)
        ((r3 _ (by omega) (by omega)).trans hC1.rACT) ((r3 _ (by omega) (by omega)).trans hC1.rPOS)
        _ _
        ((r3 _ (by omega) (by omega)).trans hC1.rmode) ((r3 _ (by omega) (by omega)).trans hC1.ra)
        ((r3 _ (by omega) (by omega)).trans hC1.rb)
      have hselc : sel i ↔ ClassTest mode a b (m0 (bFPRE + m0 (bFIRST + v))) := by
        show (m0 (bDF + m0 (bTMP + i)) ≠ 1 ∧ _) ↔ _
        grind
      refine ⟨c4, k3 + k4, e3 ;; e4, by omega, hw4, ?_, ?_, ?_, fun r hr => ?_,
        hrr4.trans hrr3, hrm4.trans hrm3, ho4.trans ho3⟩
      all_goals grind
    · rw [h1f] at heq
      have hs : ¬ sel i := fun h => h.1 heq
      grind
  have hC2 := hC1.of_frame h2r
  have e3 := Exec.addN (P := P) hw2 130657 130657 130001 (by grind [PassCtx.one])
  refine ⟨_, k1 + (k2 + 1), e1 ;; e2 ;; e3, by omega, e3.wb_right, h2m, ?_, ?_,
    by grind, hrr2.trans hrr1, hrm2.trans hrm1, ho2.trans ho1⟩
  all_goals grind [PassCtx.one]

/-- **A partition pass**: starting with the pointer `e` (register `130656`), the memory and the
pointer become `passMem … (hi - lo)`. -/
theorem passStmt_exec
    (hC : PassCtx c lo hi mode a b bTMP bACT bPOS bDF bFIRST bFPRE)
    (hM : PassMem c.nmem W lo hi bTMP bACT bPOS bDF bFIRST bFPRE μ N)
    (hlo : lo ≤ e) (hptr : c.nreg 130656 = e)
    (hfin : (passMem c.nmem (SelP c.nmem bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP lo e
      (hi - lo)).2 ≤ hi) :
    runs P W passStmt c (32 * (hi - lo) + 3) c', WordsBounded W c' ∧
      c'.nmem = (passMem c.nmem (SelP c.nmem bTMP bDF bFIRST bFPRE mode a b) bACT bPOS bTMP lo e
        (hi - lo)).1 ∧
      c'.nreg 130656 = (passMem c.nmem (SelP c.nmem bTMP bDF bFIRST bFPRE mode a b) bACT bPOS
        bTMP lo e (hi - lo)).2 ∧
      (agreesOn r c' c, ¬ PassRG r) ∧ sameRest c' c := by
  set m0 := c.nmem
  set sel := SelP m0 bTMP bDF bFIRST bFPRE mode a b
  have e0 := Exec.copyN (P := P) hw 130657 130300
  obtain ⟨c', k, e, hk, hw', hi', hn', hm', hp', hr', hrr', hrm', ho'⟩ := auto forN (P := P) (W := W)
    (ri := 130657) (rn := 130301) (body := passBody)
    (fun i c2 => WordsBounded W c2 ∧ c2.nreg 130657 = i ∧ c2.nreg 130301 = hi ∧
      c2.nmem = (passMem m0 sel bACT bPOS bTMP lo e (i - lo)).1 ∧
      c2.nreg 130656 = (passMem m0 sel bACT bPOS bTMP lo e (i - lo)).2 ∧
      (agreesOn r c2 c, ¬ PassRG r) ∧ c2.rreg = c.rreg ∧ c2.rmem = c.rmem ∧
      c2.output = c.output ∧ lo ≤ i)
    hi 30 _
    (fun i c2 hih ⟨hw2, hi2, hn2, hm2, hp2, hr2, hrr2, hrm2, ho2, hlo2⟩ => by
      obtain ⟨c3⟩ :=
        auto passBody_exec (P := P) hw2 (hC.of_frame hr2) hM hlo hfin _ hm2 hp2
      grind) ⟨e0.wb_right, by simp [hC.rlo], by
      simp only [Machine.upd_apply]; exact hC.rhi, by simp [m0, passMem],
      by simp only [Machine.upd_apply, Nat.sub_self]; exact hptr,
      fun r hr => by
        simp only [Machine.upd_apply]; rw [auto ite_eq_right],
      rfl, rfl, rfl, le_rfl⟩ hM.lh
  exact ⟨c', 1 + k, e0 ;; e, by omega, hw', hm', hp', hr', hrr', hrm', ho'.1⟩
