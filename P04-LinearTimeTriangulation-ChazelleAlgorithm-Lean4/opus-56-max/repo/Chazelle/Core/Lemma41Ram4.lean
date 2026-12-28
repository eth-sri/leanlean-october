module

public import Chazelle.Auto
public import Chazelle.Core.Lemma41Ram3
public import Chazelle.Core.Lemma41Junc
public import Chazelle.Core.SweepPrimKer

/-!
# WP-J, part 10: the descriptor of a merged chain on the RAM

`descS`: from the records at `pl` (register `160035`) and `pr` (`160036`) of two consecutive
chains, write at `TD` (`160037`) the descriptor of their union: host, start, length, and the top
index and bit of the part whose top is higher (one sign test, `kbit … 1`, in `160049`).
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs SweepPrim WalkKey

@[expose] public section

variable {c : Config} {pl pr TD sl ml mr f tl bl tr br : ℕ} {C C₁ C₂ : Chain}

/-- The loads and the three symbolic points. -/
def descLoadB : Stmt := block [
  .addN 160038 160035 160024, .loadN 160050 160038,
  .addN 160038 160038 160024, .loadN 160051 160038,
  .addN 160038 160038 160024, .loadN 160052 160038,
  .addN 160038 160038 160024, .loadN 160053 160038,
  .addN 160038 160036 160024, .addN 160038 160038 160024, .loadN 160054 160038,
  .addN 160038 160038 160024, .loadN 160055 160038,
  .addN 160038 160038 160024, .loadN 160056 160038,
  .constN 160040 0, .addN 160041 160050 160052,
  .constN 160043 0, .addN 160044 160050 160051, .addN 160044 160044 160055,
  .constN 160046 0, .constN 160047 0]

/-- The first three descriptor words. -/
def descHeadB : Stmt := block [.loadN 160038 160035, .storeN 160037 160038,
  .addN 160038 160037 160024, .storeN 160038 160050,
  .addN 160039 160051 160054, .addN 160038 160038 160024, .storeN 160038 160039]

/-- The top word and the bit: of the left part (flag `0`) or of the right part. -/
def descTopS : Stmt := .ifLtN 160049 160024
  (block [.addN 160038 160038 160024, .storeN 160038 160052,
    .addN 160038 160038 160024, .storeN 160038 160053])
  (block [.addN 160039 160051 160055, .addN 160038 160038 160024, .storeN 160038 160039,
    .addN 160038 160038 160024, .storeN 160038 160056])

/-- **The descriptor of the union.** -/
def descS : Stmt := descLoadB ;; kbit 160040 160043 160046 1 160049 ;;
  descHeadB ;; descTopS

/-- The registers written by `descS` in band `bL41`. -/
def DescRG (r : ℕ) : Prop := (160038 ≤ r ∧ r ≤ 160056)

attribute [grind =] DescRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c) (h35 : c.nreg 160035 = pl)
include hw h35

theorem descLoadB_exec
    (h36 : c.nreg 160036 = pr) (h24 : c.nreg 160024 = 1)
    (hW1 : pl + 4 ≤ W) (hW2 : pr + 4 ≤ W)
    (hW3 : c.nmem (pl + 1) + c.nmem (pl + 3) ≤ W)
    (hW4 : c.nmem (pl + 1) + c.nmem (pl + 2) + c.nmem (pr + 3) ≤ W) :
    runsEq P W descLoadB c 22 c', WordsBounded W c' ∧
      c'.nreg 160050 = c.nmem (pl + 1) ∧ c'.nreg 160051 = c.nmem (pl + 2) ∧
      c'.nreg 160052 = c.nmem (pl + 3) ∧ c'.nreg 160053 = c.nmem (pl + 4) ∧
      c'.nreg 160054 = c.nmem (pr + 2) ∧ c'.nreg 160055 = c.nmem (pr + 3) ∧
      c'.nreg 160056 = c.nmem (pr + 4) ∧
      c'.nreg 160040 = 0 ∧ c'.nreg 160041 = c.nmem (pl + 1) + c.nmem (pl + 3) ∧
      c'.nreg 160043 = 0 ∧ c'.nreg 160044 = c.nmem (pl + 1) + c.nmem (pl + 2) + c.nmem (pr + 3) ∧
      c'.nreg 160046 = 0 ∧ c'.nreg 160047 = 0 ∧
      (agreesOn r c' c, ¬ DescRG r) ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try (config_simp; simp only [h35, h36, h24, Nat.add_assoc, Nat.reduceAdd]; omega)
  all_goals try omega
  refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => by
      unfold DescRG at hr
      simp only
      repeat (rw [auto Machine.upd_other]),
    rfl, rfl, rfl, rfl⟩
  all_goals (config_simp; try simp only [h35, h36, h24, Nat.add_assoc, Nat.reduceAdd])

theorem descHeadB_exec
    (h37 : c.nreg 160037 = TD) (h24 : c.nreg 160024 = 1)
    (h50 : c.nreg 160050 = sl) (h51 : c.nreg 160051 = ml) (h54 : c.nreg 160054 = mr)
    (hW : TD + 5 ≤ W) (hWm : ml + mr ≤ W) :
    runsEq P W descHeadB c 7 c', WordsBounded W c' ∧
      c'.nmem TD = c.nmem pl ∧ c'.nmem (TD + 1) = sl ∧ c'.nmem (TD + 2) = ml + mr ∧
      (∀ a, a ≠ TD → a ≠ TD + 1 → a ≠ TD + 2 → c'.nmem a = c.nmem a) ∧
      c'.nreg 160038 = TD + 2 ∧
      keeps c' c [160038, 160039] ∧
      sameRest c' c := by
  exec_block
  all_goals grind

end

theorem descTopS_exec (hw : WordsBounded W c)
    (h38 : c.nreg 160038 = TD + 2) (h24 : c.nreg 160024 = 1) (h49 : c.nreg 160049 = f)
    (h52 : c.nreg 160052 = tl) (h53 : c.nreg 160053 = bl) (h51 : c.nreg 160051 = ml)
    (h55 : c.nreg 160055 = tr) (h56 : c.nreg 160056 = br) (hW : TD + 5 ≤ W)
    (hWm : ml + tr ≤ W) :
    runs P W descTopS c 7 c', WordsBounded W c' ∧
      c'.nmem (TD + 3) = (if f < 1 then tl else ml + tr) ∧
      c'.nmem (TD + 4) = (if f < 1 then bl else br) ∧
      (∀ a, a ≠ TD + 3 → a ≠ TD + 4 → c'.nmem a = c.nmem a) ∧
      keeps c' c [160038, 160039] ∧
      sameRest c' c := by
  unfold descTopS
  by_cases hf : c.nreg 160049 < c.nreg 160024
  · rw [h49, h24] at hf
    obtain ⟨c', k, e, hk, hw', r1, r2, r3, r4, r5, r6, r7⟩ : runsEq P W (block [.addN 160038 160038 160024, .storeN 160038 160052,
          .addN 160038 160038 160024, .storeN 160038 160053]) c 4 c',
      WordsBounded W c' ∧ c'.nmem (TD + 3) = tl ∧ c'.nmem (TD + 4) = bl ∧
        (∀ a, a ≠ TD + 3 → a ≠ TD + 4 → c'.nmem a = c.nmem a) ∧
        keeps c' c [160038, 160039] ∧
        sameRest c' c := by
      exec_block
      all_goals grind
    refine ⟨c', k + 1, auto .ifLtN_true, by omega, hw',
      by grind, by grind, r3, r4, r5, r6, r7⟩
  · rw [h49, h24] at hf
    obtain ⟨c', k, e, hk, hw', r1, r2, r3, r4, r5, r6, r7⟩ : runsEq P W (block [.addN 160039 160051 160055, .addN 160038 160038 160024, .storeN 160038 160039,
          .addN 160038 160038 160024, .storeN 160038 160056]) c 5 c',
      WordsBounded W c' ∧ c'.nmem (TD + 3) = ml + tr ∧ c'.nmem (TD + 4) = br ∧
        (∀ a, a ≠ TD + 3 → a ≠ TD + 4 → c'.nmem a = c.nmem a) ∧
        keeps c' c [160038, 160039] ∧
        sameRest c' c := by
      exec_block
      all_goals grind
    refine ⟨c', k + 2, auto .ifLtN_false, by omega, hw',
      by grind, by grind, r3, r4, r5, r6, r7⟩

theorem top_eq {P : Polygon} (hC : C.P = P.sheared) (hn : C.s + C.m < P.n) :
    C.top = P.sheared.vtx (C.s + C.topIdx) := by
  have := C.topIdx_le
  show C.vertex C.topIdx = _
  unfold Chain.vertex Chain.edgeIdx
  rwd [hC, show P.sheared.n = P.n from shear_n _ _, Nat.mod_eq_of_lt]

set_option maxHeartbeats 16000000 in
/-- **The descriptor of the union on the RAM.** -/
theorem descS_exec (hG : P.GoodEnv) (hWn : P.n + 3 ≤ W) (hw : WordsBounded W c)
 {H : Host}
    (h35 : c.nreg 160035 = pl) (h36 : c.nreg 160036 = pr) (h37 : c.nreg 160037 = TD)
    (h24 : c.nreg 160024 = 1)
    (hd1 : ChainDescAt c.nmem pl P.sheared H C₁) (hd2 : ChainDescAt c.nmem pr P.sheared H C₂)
    (hP1 : C₁.P = P.sheared) (hP2 : C₂.P = P.sheared) (hs : C₂.s = C₁.s + C₁.m)
    (hn : C₁.s + C₁.m + C₂.m + 1 ≤ P.n) (hlo : pl + 5 ≤ TD) (hlo' : pr + 5 ≤ TD)
    (hW : TD + 5 ≤ W) :
    runs P W descS c 300 c', WordsBounded W c' ∧
      (∀ _hj : C₁.m + C₂.m + 1 ≤ C₁.P.n, sameBelow TD c'.nmem c.nmem) ∧
      c'.nmem TD = c.nmem pl ∧ c'.nmem (TD + 1) = C₁.s ∧ c'.nmem (TD + 2) = C₁.m + C₂.m ∧
      c'.nmem (TD + 3) = (if (C₂.top).2 ≤ (C₁.top).2 then C₁.topIdx else C₁.m + C₂.topIdx) ∧
      c'.nmem (TD + 4) = (if (C₂.top).2 ≤ (C₁.top).2 then c.nmem (pl + 4) else c.nmem (pr + 4)) ∧
      (∀ a, (a < TD ∨ TD + 5 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ DescRG r → Bk r = false) ∧
      (∀ r, Bk r = false → r ≠ 160049 → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output := by
  obtain ⟨-, -, d1s, d1m, d1t, -⟩ := hd1
  obtain ⟨-, -, d2s, d2m, d2t, -⟩ := hd2
  have ht1 := C₁.topIdx_le; have ht2 := C₂.topIdx_le
  -- loads
  obtain ⟨c1, k1, e1, hk1, hw1, l50, l51, l52, l53, l54, l55, l56, l40, l41, l43, l44, l46, l47,
    fr1⟩ := auto descLoadB_exec (P := P)
  rw [d1s] at l50 l41 l44; rw [d1m] at l51 l44; rw [d1t] at l52 l41; rw [d2m] at l54
  rw [d2t] at l55 l44
  -- the sign test
  obtain ⟨c2, k2, e2, hk2, fb2, hf2⟩ := auto kbit_exec hG hWn c1 hw1 (op := 1) (dst := 160049) _ _
    _ _ _ (sa := .vtx (C₁.s + C₁.topIdx))
    (sb := .vtx (C₁.s + C₁.m + C₂.topIdx)) (sd := .vtx 0)
    (show C₁.s + C₁.topIdx < P.n by omega) (show C₁.s + C₁.m + C₂.topIdx < P.n by omega)
    (show 0 < P.n by omega) ⟨l40, l41⟩ ⟨l43, l44⟩ ⟨l46, l47⟩
  obtain ⟨fr2⟩ := fb2
  have k2r : agreesOn r c2 c1, Bk r = false → r ≠ 160049 := by grind
  have hflag : c2.nreg 160049 = 1 ↔ (C₁.top).2 < (C₂.top).2 := by
    grind [SignTest, SymPt.eval, top_eq]
  obtain ⟨c3, k3, e3, hk3, hw3, m0, m1', m2', mout3, h38, fr3⟩ :=
    auto descHeadB_exec (P := P) e2.wb_right (pl := pl) (sl := C₁.s) (ml := C₁.m) (mr := C₂.m)
    _
    _
    _
    _
    _
    _ hW
  -- the top word and the bit
  obtain ⟨c4, k4, e4, hk4, hw4, m3'⟩ :=
    auto descTopS_exec (P := P) hw3 (f := c2.nreg 160049) (tl := C₁.topIdx)
    (bl := c.nmem (pl + 4)) (ml := C₁.m) (tr := C₂.topIdx) (br := c.nmem (pr + 4))
  refine ⟨c4, k1 + (k2 + (k3 + k4)), e1 ;; e2 ;; e3 ;; e4, by omega, hw4,
    by grind, ?_, ?_, ?_, ?_, ?_, by grind, fun r h1 h2 => ?_, fun r hr hr' => ?_,
    by grind⟩ <;> grind
