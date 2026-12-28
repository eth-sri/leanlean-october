module

public import Chazelle.Auto
public import Chazelle.Core.ClusterPassMath

/-!
# WP-I, part 31: releasing the separator and pushing the classes

* `sepStmt`: for `i ∈ [lo, hi)`, if `DF[TMP[i]] = 1` then `POS[TMP[i]] := μ` (the separator
  vertices leave the positions); `sepMem` describes the memory, `sepStmt_exec`;
* `pushOne t`: push the class `(E[t], E[t+1])` if it has more than `s` items; `pushOne_exec`.

Registers: `sepStmt` `130300` `lo`, `130301` `hi`, `130650` (`TMP`), `130652` (`POS`), `130653`
(`DF`), `130675` (`μ`), counter `130676`, scratch `130677 … 130679`; `pushOne t` reads
`130670 + t`, `130671 + t` (the class ends), `130674` (`s`), `130700` (`STK`), updates `130701`
(the stack top, twice the number of entries), scratch `130702`, `130703`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Releasing the separator -/

variable {c : Config} {lo hi bTMP bPOS bDF μ a b s bS tp : ℕ}

/-- One position: if `DF[v] = 1` for `v = TMP[i]` then `POS[v] := μ`. -/
def sepBody : Stmt := block [.addN 130677 130650 130676, .loadN 130678 130677,
    .addN 130677 130653 130678, .loadN 130679 130677] ;;
  .ifLtN 130679 130001 .skip (.ifLtN 130001 130679 .skip
    (block [.addN 130677 130652 130678, .storeN 130677 130675])) ;;
    .instr (.addN 130676 130676 130001)

/-- **Release the separator.** -/
def sepStmt : Stmt := .instr (.copyN 130676 130300) ;; .whileLtN 130676 130301 sepBody

/-- The registers written by `sepStmt`. -/
def SepRG (r : ℕ) : Prop := 130676 ≤ r ∧ r ≤ 130679

attribute [grind =] SepRG

open Classical in
/-- The memory after the first `j` positions. -/
noncomputable def sepMem (m0 : ℕ → ℕ) (bTMP bPOS bDF μ lo : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => m0
  | j + 1 => if m0 (bDF + m0 (bTMP + (lo + j))) = 1 then
      upd (sepMem m0 bTMP bPOS bDF μ lo j) (bPOS + m0 (bTMP + (lo + j))) μ
    else sepMem m0 bTMP bPOS bDF μ lo j

open Classical in
theorem sepMem_apply (m0 : ℕ → ℕ) (bTMP bPOS bDF μ lo j x : ℕ) :
    sepMem m0 bTMP bPOS bDF μ lo j x =
      if ∃ i, lo ≤ i ∧ i < lo + j ∧ m0 (bDF + m0 (bTMP + i)) = 1 ∧ x = bPOS + m0 (bTMP + i)
      then μ else m0 x := by
  classical
  induction j with
  | zero => simp only [sepMem]; grind
  | succ j ih =>
    have hstep : (∃ i, lo ≤ i ∧ i < lo + (j + 1) ∧ m0 (bDF + m0 (bTMP + i)) = 1 ∧
        x = bPOS + m0 (bTMP + i)) ↔ (∃ i, lo ≤ i ∧ i < lo + j ∧ m0 (bDF + m0 (bTMP + i)) = 1 ∧
        x = bPOS + m0 (bTMP + i)) ∨ (m0 (bDF + m0 (bTMP + (lo + j))) = 1 ∧
        x = bPOS + m0 (bTMP + (lo + j))) := by
      constructor
      · grind
      · rintro (⟨i, a, b, c, d⟩ | ⟨c, d⟩)
        · grind
        · exact ⟨lo + j, by omega, by omega, c, d⟩
    simp only [sepMem]
    grind

section proofs

variable {P : Polygon} {W : ℕ}

/-- **Release the separator**: afterwards `POS[v] = μ` for the flagged items of `[lo, hi)`. -/
theorem sepStmt_exec (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
 (hlo : c.nreg 130300 = lo) (hhi : c.nreg 130301 = hi)
    (hT : c.nreg 130650 = bTMP) (hP : c.nreg 130652 = bPOS) (hD : c.nreg 130653 = bDF)
    (hμ : c.nreg 130675 = μ) (hlh : lo ≤ hi)
    (hit : ∀ i, lo ≤ i → i < hi → c.nmem (bTMP + i) < μ) (hwT : bTMP + hi ≤ W)
    (hwP : bPOS + μ ≤ W) (hwD : bDF + μ ≤ W) (hhiW : hi + 1 ≤ W)
    (hdT : bTMP + hi ≤ bPOS ∨ bPOS + μ ≤ bTMP + lo) (hdD : bDF + μ ≤ bPOS ∨ bPOS + μ ≤ bDF) :
    runs P W sepStmt c (15 * (hi - lo) + 3) c', WordsBounded W c' ∧
      c'.nmem = sepMem c.nmem bTMP bPOS bDF μ lo (hi - lo) ∧
      (agreesOn r c' c, ¬ SepRG r) ∧ sameRest c' c := by
  classical
  set m0 := c.nmem
  have e0 := Exec.copyN (P := P) hw 130676 130300
  obtain ⟨c', k, e, hk, hw', hi', hn', hm', hr', hrr', hrm', ho', -⟩ := forN (P := P) (W := W)
    (ri := 130676) (rn := 130301) (body := sepBody)
    (fun i c2 => WordsBounded W c2 ∧ c2.nreg 130676 = i ∧ c2.nreg 130301 = hi ∧
      c2.nmem = sepMem m0 bTMP bPOS bDF μ lo (i - lo) ∧
      (agreesOn r c2 c, ¬ SepRG r) ∧ c2.rreg = c.rreg ∧ c2.rmem = c.rmem ∧
      c2.output = c.output ∧ lo ≤ i)
    hi 13 (by grind)
    (fun i c2 hih ⟨hw2, hi2, hn2, hm2, hr2, hrr2, hrm2, ho2, hlo2⟩ => by
      have r := hr2
      have rT := (r 130650 (by unfold SepRG; omega)).trans hT
      have rP := (r 130652 (by unfold SepRG; omega)).trans hP
      have rD := (r 130653 (by unfold SepRG; omega)).trans hD
      have rμ := (r 130675 (by unfold SepRG; omega)).trans hμ
      have r1 := (r 130001 (by unfold SepRG; omega)).trans hone
      have hv := hit i hlo2 hih
      set v := m0 (bTMP + i)
      -- reads: `TMP` and `DF` are not written
      have hread : ∀ x, ¬ (bPOS ≤ x ∧ x < bPOS + μ) → c2.nmem x = m0 x := by
        intro x hx
        rw [hm2, sepMem_apply, ite_eq_right]
        grind
      have mT : c2.nmem (bTMP + i) = v := by grind
      have mD : c2.nmem (bDF + v) = m0 (bDF + v) := by grind
      obtain ⟨c3, k3, e3, hk3, hw3, h3v⟩ : runsEq P W (block [.addN 130677 130650 130676, .loadN 130678 130677, .addN 130677 130653 130678,
            .loadN 130679 130677]) c2 4 c3,
        WordsBounded W c3 ∧ c3.nreg 130678 = v ∧
          c3.nreg 130679 = m0 (bDF + v) ∧
          keeps c3 c2 [130677, 130678, 130679] ∧
          c3.rreg = c2.rreg ∧ c3.rmem = c2.rmem ∧ c3.output = c2.output ∧ c3.nmem = c2.nmem := by
        exec_block
        all_goals grind
      have h3i : c3.nreg 130676 = i := by grind
      have h31 : c3.nreg 130001 = 1 := by grind
      have h3P : c3.nreg 130652 = bPOS := by grind
      have h3μ : c3.nreg 130675 = μ := by grind
      -- the conditional release
      have hnext1 : m0 (bDF + v) = 1 → sepMem m0 bTMP bPOS bDF μ lo (i + 1 - lo) =
          upd (sepMem m0 bTMP bPOS bDF μ lo (i - lo)) (bPOS + v) μ := by
        intro h
        rw [show i + 1 - lo = i - lo + 1 by omega]
        simp only [sepMem, show lo + (i - lo) = i by omega]
        grind
      have hnext0 : m0 (bDF + v) ≠ 1 → sepMem m0 bTMP bPOS bDF μ lo (i + 1 - lo) =
          sepMem m0 bTMP bPOS bDF μ lo (i - lo) := by
        intro h
        rw [show i + 1 - lo = i - lo + 1 by omega]
        grind [sepMem]
      obtain ⟨c4, k4, e4, hk4, hw4, h4m, h4r⟩ : runs P W (.ifLtN 130679 130001 .skip (.ifLtN 130001 130679 .skip
            (block [.addN 130677 130652 130678, .storeN 130677 130675]))) c3 6 c4,
        WordsBounded W c4 ∧ c4.nmem = sepMem m0 bTMP bPOS bDF μ lo (i + 1 - lo) ∧
          keeps c4 c3 [130677] ∧ sameRest c4 c3 := by
        by_cases h1 : c3.nreg 130679 < c3.nreg 130001
        · refine ⟨c3, _, .ifLtN_true h1 (.skip hw3), by omega, hw3, ?_, by omega, rfl, rfl,
            rfl⟩
          grind
        · by_cases h2 : c3.nreg 130001 < c3.nreg 130679
          · refine ⟨c3, _, .ifLtN_false h1 (.ifLtN_true h2 (.skip hw3)), by omega, hw3, ?_,
              by omega, rfl, rfl, rfl⟩
            grind
          · obtain ⟨c5, k5, e5, hk5, hw5, h5m, h5r, hrr5, hrm5, ho5⟩ : runsEq P W (block [.addN 130677 130652 130678, .storeN 130677 130675]) c3 2 c5,
            WordsBounded W c5 ∧ c5.nmem = upd c3.nmem (bPOS + v) μ ∧
                keeps c5 c3 [130677] ∧ sameRest c5 c3 := by
              exec_block
              all_goals grind
            refine ⟨c5, _, .ifLtN_false h1 (.ifLtN_false h2 e5), by omega, hw5, ?_, h5r, hrr5,
              hrm5, ho5⟩
            grind
      have h4i : c4.nreg 130676 = i := by grind
      have h41 : c4.nreg 130001 = 1 := by grind
      have e6 := auto Exec.addN (P := P) hw4 130676 130676 130001
      refine ⟨_, k3 + (k4 + 1), e3 ;; e4 ;; e6, by omega, e6.wb_right, by grind,
        ?_, h4m, by grind⟩
      all_goals grind)
    (j₀ := lo) ⟨e0.wb_right, by simp [hlo], by
      simp only [Machine.upd_apply]; exact hhi,
      by simp [m0, sepMem], fun r hr => by
        simp only [Machine.upd_apply]; rw [auto ite_eq_right],
      rfl, rfl, rfl, le_rfl⟩ hlh
  exact ⟨c', 1 + k, e0 ;; e, by omega, hw', hm', hr', hrr', hrm', ho'⟩

end proofs

/-! ## Pushing a class -/

/-- Push the class `(E[t], E[t+1])` if it has more than `s` items. -/
def pushOne (t : ℕ) : Stmt := .instr (.subN 130702 (130671 + t) (130670 + t)) ;;
  .ifLtN 130674 130702 (block [.addN 130703 130700 130701, .storeN 130703 (130670 + t),
    .addN 130703 130703 130001, .storeN 130703 (130671 + t), .addN 130701 130701 130001,
    .addN 130701 130701 130001]) .skip

section push

variable {P : Polygon} {W : ℕ}

/-- **Push a class.** -/
theorem pushOne_exec (hw : WordsBounded W c) (t : ℕ) (ht : t < 3)
    (hone : c.nreg 130001 = 1) (ha : c.nreg (130670 + t) = a)
    (hb : c.nreg (130671 + t) = b) (hs : c.nreg 130674 = s) (hS : c.nreg 130700 = bS)
    (htp : c.nreg 130701 = tp) (hwS : bS + tp + 2 ≤ W) :
    runs P W (pushOne t) c 9 c', WordsBounded W c' ∧
      (c'.nmem = if s < b - a then upd (upd c.nmem (bS + tp) a) (bS + tp + 1) b else c.nmem) ∧
      c'.nreg 130701 = (if s < b - a then tp + 2 else tp) ∧
      keeps c' c [130701, 130702, 130703] ∧
      sameRest c' c := by
  obtain ⟨c1, e0, hw1, r1, h1d, hm1, hrr1, hrm1, ho1⟩ : ∃ c1,
      Exec P W (.instr (.subN 130702 (130671 + t) (130670 + t))) c c1 1 ∧ WordsBounded W c1 ∧
      keeps c1 c [130702] ∧ c1.nreg 130702 = b - a ∧ c1.nmem = c.nmem ∧
      sameRest c1 c := by
    have e0 := Exec.subN (P := P) hw 130702 (130671 + t) (130670 + t)
    refine ⟨_, e0, e0.wb_right, fun r hr => ?_, by simp [ha, hb], rfl, rfl, rfl, rfl⟩
    simp only [Machine.upd_apply, hr, ite_false]
  by_cases hbig : c1.nreg 130674 < c1.nreg 130702
  · rwd [r1, hs, h1d] at hbig
    obtain ⟨c2, k2, e2, hk2, hw2, h2m, h2t, h2r, hrr2⟩ : runsEq P W (block [.addN 130703 130700 130701, .storeN 130703 (130670 + t),
          .addN 130703 130703 130001, .storeN 130703 (130671 + t), .addN 130701 130701 130001,
          .addN 130701 130701 130001]) c1 6 c2,
      WordsBounded W c2 ∧
        c2.nmem = upd (upd c.nmem (bS + tp) a) (bS + tp + 1) b ∧ c2.nreg 130701 = tp + 2 ∧
        keeps c2 c [130701, 130702, 130703] ∧
        sameRest c2 c1 := by
      exec_block
      all_goals grind
    refine ⟨c2, 1 + (k2 + 1), e0 ;; auto .ifLtN_true, by omega, hw2, by grind, by grind, h2r,
      by grind⟩
  · refine ⟨c1, 1 + (0 + 2), e0 ;; auto .ifLtN_false _
      (.skip hw1), by omega, hw1, by grind,
      by grind, by grind, hrr1, hrm1, ho1⟩
