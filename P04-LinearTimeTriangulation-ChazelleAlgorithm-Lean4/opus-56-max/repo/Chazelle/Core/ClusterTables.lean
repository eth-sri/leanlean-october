module

public import Chazelle.Auto
public import Chazelle.Core.ClusterPhase

/-!
# WP-I, part 21: map loops, parent arrays and binary-lifting tables

* `mapLoop`: a counted loop whose body stores the value `F j` at `bOut + j` (`F` a function
  fixed in advance, typically of the memory outside the written array) — the generic invariant,
  so that every array-producing loop needs only a lemma for its body;
* `parStmt`: the parent array `OUT[0] := 0`, `OUT[x] := VA[PA[x]]` for `1 ≤ x < n` (the parent
  vertex of a breadth-first tree from `0` whose parent darts are `PA` and tails `VA`);
* `upStmt`: the binary-lifting table `TAB[j n + x] = up^[2^j] x` (`j < L`, `x < n`) of
  `up x = PARENT[x]`.

Registers: `parStmt` `130500` (`VA`), `130501` (`PA`), `130502` (`OUT`), `130503` (`n`), scratch
`130504 … 130506`; `upStmt` `130510` (`PARENT`), `130511` (`TAB`), `130512` (`n`), `130513`
(`L`), scratch `130514 … 130519`.  Both read `130001 = 1`, `130009 = 0`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

section map

variable {ri rn bOut n j₀ B : ℕ}

variable {P : Polygon} {W : ℕ}

/-- **Map loop.**  If from every configuration of the frame with counter `j < n` the body stores
`F j` at `bOut + j`, advances the counter and changes only registers in `Rg`, the loop stores
`F j` for all `j ∈ [j₀, n)`. -/
theorem mapLoop {body : Stmt} {Rg : ℕ → Prop} (hrn : ¬ Rg rn)
 (F : ℕ → ℕ) {c0 : Config} (hw0 : WordsBounded W c0)
    (hi0 : c0.nreg ri = j₀) (hn0 : c0.nreg rn = n) (hj₀ : j₀ ≤ n)
    (hbody : ∀ j c, j₀ ≤ j → j < n → WordsBounded W c → c.nreg ri = j →
      PFr Rg (fun a => bOut + j₀ ≤ a ∧ a < bOut + n) c0 c →
      runs P W body c B c', c'.nreg ri = j + 1 ∧
        (agreesOn r c' c, ¬ Rg r) ∧ c'.rreg = c.rreg ∧ c'.rmem = c.rmem ∧
        c'.output = c.output ∧ c'.nmem = upd c.nmem (bOut + j) (F j)) :
    runs P W (.whileLtN ri rn body) c0 ((B + 2) * (n - j₀) + 2) c',
      WordsBounded W c' ∧ c'.nreg ri = n ∧
      PFr Rg (fun a => bOut + j₀ ≤ a ∧ a < bOut + n) c0 c' ∧
      ∀ j, j₀ ≤ j → j < n → c'.nmem (bOut + j) = F j := by
  obtain ⟨c'⟩ := auto forN (W := W) (ri := ri) (rn := rn)
    (fun j c => WordsBounded W c ∧ c.nreg ri = j ∧ c.nreg rn = n ∧
      PFr Rg (fun a => bOut + j₀ ≤ a ∧ a < bOut + n) c0 c ∧ j₀ ≤ j ∧
      ∀ i, j₀ ≤ i → i < j → c.nmem (bOut + i) = F i)
    n B _
    (fun j c hj ⟨hw, hi, hn, hf, hjj, hm⟩ => by
      obtain ⟨c', k, e, hk, hi', hr', hrr', hrm', ho', hm'⟩ := auto hbody j c
      refine ⟨c', k, e, hk, e.wb_right, hi', by grind, ⟨fun r hr => ?_,
        hrr'.trans hf.2.1, hrm'.trans hf.2.2.1, ho'.trans hf.2.2.2.1, fun a ha => ?_⟩,
        by omega, fun i hi1 hi2 => ?_⟩
      · rw [hr' r hr]; exact hf.1 r hr
      · rw [hm', Machine.upd_other _ _ _ (show bOut + j ≠ a by omega).symm]
        exact hf.2.2.2.2 a ha
      · rw [hm', Machine.upd_apply]
        grind) ⟨hw0, hi0, hn0, PFr.refl c0, le_rfl, by omega⟩
  grind

end map

/-! ## Parent arrays -/

/-- One vertex: `OUT[x] := VA[PA[x]]`, `x := x + 1`. -/
def parBody : Stmt := block [.addN 130505 130501 130504, .loadN 130506 130505,
  .addN 130505 130500 130506, .loadN 130506 130505, .addN 130505 130502 130504,
  .storeN 130505 130506, .addN 130504 130504 130001]

/-- **The parent array**: `OUT[0] := 0`, then `OUT[x] := VA[PA[x]]` for `1 ≤ x < n`. -/
def parStmt : Stmt := block [.storeN 130502 130009, .copyN 130504 130001] ;;
  .whileLtN 130504 130503 parBody

/-- The scratch registers of `parStmt`. -/
def ParRG (r : ℕ) : Prop := 130504 ≤ r ∧ r ≤ 130506

attribute [grind =] ParRG

section par

variable {P : Polygon} {W : ℕ}

/-- **The parent array.** -/
theorem parStmt_exec {c : Config} (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
    (hzero : c.nreg 130009 = 0) {bVA bPA bOut n : ℕ} (hVA : c.nreg 130500 = bVA)
    (hPA : c.nreg 130501 = bPA) (hOut : c.nreg 130502 = bOut) (hn : c.nreg 130503 = n)
    (hn1 : 1 ≤ n) (hwP : bPA + n ≤ W) (hwO : bOut + n ≤ W)
    (hdP : bOut + n ≤ bPA ∨ bPA + n ≤ bOut)
    (hVAw : ∀ x, 1 ≤ x → x < n → bVA + c.nmem (bPA + x) ≤ W ∧
      (bVA + c.nmem (bPA + x) < bOut ∨ bOut + n ≤ bVA + c.nmem (bPA + x))) :
    runs P W parStmt c (9 * n + 4) c', WordsBounded W c' ∧
      PFr ParRG (fun a => bOut ≤ a ∧ a < bOut + n) c c' ∧ c'.nmem bOut = 0 ∧
      ∀ x, 1 ≤ x → x < n → c'.nmem (bOut + x) = c.nmem (bVA + c.nmem (bPA + x)) := by
  obtain ⟨c1, k1, e1, hk1, hw1, h1m, h1r, h1c, hrr1, hrm1, ho1⟩ : runsEq P W (block [.storeN 130502 130009, .copyN 130504 130001]) c 2 c1,
    WordsBounded W c1 ∧ c1.nmem = upd c.nmem bOut 0 ∧
      keeps c1 c [130504] ∧ c1.nreg 130504 = 1 ∧
      sameRest c1 c := by
    exec_block
    grind
  have hmem1 : ∀ a, a ≠ bOut → c1.nmem a = c.nmem a := by
    intro a ha; rw [h1m, auto Machine.upd_other]
  obtain ⟨c', k, e, hk, hw', -, hf', hI⟩ := auto mapLoop (P := P)
    (rn := 130503) (body := parBody) (Rg := ParRG)
    _ (B := 7)
    (fun x => c.nmem (bVA + c.nmem (bPA + x))) hw1 h1c
    _ hn1
    fun j c2 hj1 hjn hw2 hi2 hf2 => by
      have r0 : agreesOn r c2 c, ¬ ParRG r := fun r hr =>
        (hf2.1 r hr).trans (by grind)
      have rPA := (r0 130501 (by unfold ParRG; omega)).trans hPA
      have m0 : ∀ a, ¬ (bOut + 1 ≤ a ∧ a < bOut + n) → a ≠ bOut → c2.nmem a = c.nmem a :=
        fun a h1 h2 => (hf2.2.2.2.2 a h1).trans (hmem1 a h2)
      exec_block
      all_goals grind
  subst hk1
  refine ⟨c', 2 + k, e1 ;; e, by omega, hw', ⟨fun r hr => ?_, hf'.2.1.trans hrr1,
    hf'.2.2.1.trans hrm1, hf'.2.2.2.1.trans ho1, fun a ha => ?_⟩, ?_, fun x hx1 hxn => ?_⟩
  · rw [hf'.1 r hr]; grind
  · rwd [hf'.2.2.2.2]; grind
  · rwd [hf'.2.2.2.2, h1m, Machine.upd_same]
  · exact hI x hx1 hxn

end par

/-! ## Binary-lifting tables -/

/-- Row `0`, one cell: `TAB[x] := PARENT[x]`. -/
def row0Body : Stmt := block [.addN 130518 130510 130517, .loadN 130519 130518,
  .addN 130518 130511 130517, .storeN 130518 130519, .addN 130517 130517 130001]

/-- Row `j`, one cell: `TAB[j n + x] := TAB[(j-1) n + TAB[(j-1) n + x]]` (`130515` holds the base
of row `j - 1`, `130516` that of row `j`). -/
def cellBody : Stmt := block [.addN 130518 130515 130517, .loadN 130519 130518,
  .addN 130518 130515 130519, .loadN 130519 130518, .addN 130518 130516 130517,
  .storeN 130518 130519, .addN 130517 130517 130001]

/-- One row. -/
def rowBody : Stmt := .instr (.constN 130517 0) ;; .whileLtN 130517 130512 cellBody ;;
  block [.copyN 130515 130516, .addN 130516 130516 130512, .addN 130514 130514 130001]

/-- **The binary-lifting table** of the parent array `PARENT`. -/
def upStmt : Stmt := .instr (.constN 130517 0) ;; .whileLtN 130517 130512 row0Body ;;
  block [.copyN 130515 130511, .addN 130516 130511 130512, .copyN 130514 130001] ;;
    .whileLtN 130514 130513 rowBody

/-- The scratch registers of `upStmt`. -/
def UpRG (r : ℕ) : Prop := 130514 ≤ r ∧ r ≤ 130519

attribute [grind =] UpRG

section up

variable {P : Polygon} {W : ℕ}

/-- The registers of the cell loops. -/
def CellRG (r : ℕ) : Prop := 130517 ≤ r ∧ r ≤ 130519

attribute [grind =] CellRG

/-- **One row of the table.** -/
theorem rowBody_exec {c0 c4 : Config} (hw4 : WordsBounded W c4) {bT n L j : ℕ}
    (up : ℕ → ℕ) (hupl : ∀ m x, x < n → up^[m] x < n)
    (hone : c4.nreg 130001 = 1) (hn : c4.nreg 130512 = n) (hj4 : c4.nreg 130514 = j)
    (h4a : c4.nreg 130515 = bT + (j - 1) * n) (h4b : c4.nreg 130516 = bT + j * n)
    (hj1 : 1 ≤ j) (hjL : j < L) (hwT : bT + L * n ≤ W) (hLW : L + 1 ≤ W) (hn1 : 1 ≤ n)
    (hf4 : PFr UpRG (fun a => bT ≤ a ∧ a < bT + L * n) c0 c4)
    (hI4 : ∀ i, i < j → ∀ x, x < n → c4.nmem (bT + i * n + x) = up^[2 ^ i] x) :
    runs P W rowBody c4 (12 * n + 5) c5, WordsBounded W c5 ∧
      c5.nreg 130514 = j + 1 ∧ c5.nreg 130515 = bT + (j + 1 - 1) * n ∧
      c5.nreg 130516 = bT + (j + 1) * n ∧
      PFr UpRG (fun a => bT ≤ a ∧ a < bT + L * n) c0 c5 ∧
      ∀ i, i < j + 1 → ∀ x, x < n → c5.nmem (bT + i * n + x) = up^[2 ^ i] x := by
  have hjn : (j - 1) * n + n = j * n := by
    rw [← Nat.succ_mul]; grind
  have hjLn : j * n + n ≤ L * n := by
    have := Nat.mul_le_mul_right n (show j + 1 ≤ L by omega)
    rwa [Nat.succ_mul] at this
  have e0 := auto Exec.constN (P := P) hw4 130517 0
  set c5 := { c4 with nreg := upd c4.nreg 130517 0 }
  obtain ⟨c6, k6, e6, hk6, hw6, hi6, hf6, hI6⟩ := mapLoop (P := P) (W := W) (ri := 130517)
    (rn := 130512) (body := cellBody) (Rg := CellRG)
    (by grind) (bOut := bT + j * n) (n := n) (j₀ := 0) (B := 7)
    (fun x => up^[2 ^ j] x) e0.wb_right (by grind) (by grind) (Nat.zero_le _)
    fun x c7 _ hxn hw7 hi7 hf7 => by
      have hf57 := (PFr.nreg (PFr.refl c4) (by grind)).trans hf7
      have ra := (hf57.1 130515 (by unfold CellRG; omega)).trans h4a
      have rb := (hf57.1 130516 (by unfold CellRG; omega)).trans h4b
      have r1 := (hf57.1 130001 (by unfold CellRG; omega)).trans hone
      have hx1 : c7.nmem (bT + (j - 1) * n + x) = up^[2 ^ (j - 1)] x := by
        rwd [hf57.2.2.2.2]; grind
      set y := up^[2 ^ (j - 1)] x
      have hyn : y < n := hupl _ x hxn
      have hx2 : c7.nmem (bT + (j - 1) * n + y) = up^[2 ^ (j - 1)] y := by
        rwd [hf57.2.2.2.2]; grind
      have hval : up^[2 ^ (j - 1)] y = up^[2 ^ j] x := by
        rw [← Function.iterate_add_apply]
        congr 1
        rw [← two_mul, ← pow_succ']
        grind
      unfold cellBody
      exec_block <;> grind
  have hf46 := (PFr.nreg (PFr.refl c4) (by grind)).trans hf6
  have r6 := hf46.1
  have rn6 := (r6 130512 (by unfold CellRG; omega)).trans hn
  have rj6 := (r6 130514 (by unfold CellRG; omega)).trans hj4
  have rb6 := (r6 130516 (by unfold CellRG; omega)).trans h4b
  obtain ⟨c7, k7, e7, hk7, hw7, h7a, h7b, h7j, h7r, hrr7, hrm7, ho7, hm7⟩ : runsEq P W (block [.copyN 130515 130516, .addN 130516 130516 130512, .addN 130514 130514 130001]) c6 3 c7,
    WordsBounded W c7 ∧ c7.nreg 130515 = bT + j * n ∧
      c7.nreg 130516 = bT + (j + 1) * n ∧ c7.nreg 130514 = j + 1 ∧
      keeps c7 c6 [130514, 130515, 130516] ∧
      c7.rreg = c6.rreg ∧ c7.rmem = c6.rmem ∧ c7.output = c6.output ∧ c7.nmem = c6.nmem := by
    exec_block
    all_goals grind
  subst hk7
  refine ⟨c7, 1 + (k6 + 3), e0 ;; e6 ;; e7, by omega, hw7, h7j,
    by grind, h7b, ⟨fun r hr => ?_, ?_, ?_, ?_, fun a ha => ?_⟩, fun i hi x hx => ?_⟩
  · rw [auto h7r r, auto r6 r]
    exact hf4.1 r hr
  · rw [hrr7, hf46.2.1, hf4.2.1]
  · rw [hrm7, hf46.2.2.1, hf4.2.2.1]
  · rw [ho7, hf46.2.2.2.1, hf4.2.2.2.1]
  · rwd [hm7, hf46.2.2.2.2]; exact hf4.2.2.2.2 a ha
  · rw [hm7]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hle : i * n + n ≤ j * n := by
        have := Nat.mul_le_mul_right n (show i + 1 ≤ j by omega)
        rwa [Nat.succ_mul] at this
      rwd [hf46.2.2.2.2]
      exact hI4 i hi x hx
    grind

/-- **The binary-lifting table**: `TAB[j n + x] = up^[2^j] x` for `j < L`, `x < n`, where
`up x = PARENT[x]` maps `[0, n)` into itself; cost `≤ 12 n L + 7 L + 12`. -/
theorem upStmt_exec {c : Config} (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
    {bPa bT n L : ℕ} (hPa : c.nreg 130510 = bPa) (hT : c.nreg 130511 = bT)
    (hn : c.nreg 130512 = n) (hL : c.nreg 130513 = L) (hL1 : 1 ≤ L)
    (hup : ∀ x, x < n → c.nmem (bPa + x) < n) (hwPa : bPa + n ≤ W) (hwT : bT + L * n ≤ W)
    (hd : bPa + n ≤ bT ∨ bT + L * n ≤ bPa) (hLW : L + 1 ≤ W) (hn1 : 1 ≤ n) :
    runs P W upStmt c (12 * n * L + 7 * L + 12) c', WordsBounded W c' ∧
      PFr UpRG (fun a => bT ≤ a ∧ a < bT + L * n) c c' ∧
      ∀ j, j < L → ∀ x, x < n →
        c'.nmem (bT + j * n + x) = (fun y => c.nmem (bPa + y))^[2 ^ j] x := by
  set up : ℕ → ℕ := fun y => c.nmem (bPa + y) with hupdef
  have hLn : n ≤ L * n := auto Nat.le_mul_of_pos_left n
  -- row 0
  have e0 := auto Exec.constN (P := P) hw 130517 0
  set c1 := { c with nreg := upd c.nreg 130517 0 }
  have hf1 : PFr UpRG (fun a => bT ≤ a ∧ a < bT + L * n) c c1 :=
    auto PFr.nreg (PFr.refl c)
  obtain ⟨c2, k2, e2, hk2, hw2, -, hf2, hI2⟩ := auto mapLoop (P := P) (ri := 130517)
    (rn := 130512) (body := row0Body) (Rg := UpRG)
    _ (bOut := bT) (n := n) (B := 5) up e0.wb_right
    _
    _ (Nat.zero_le _)
    fun j c3 _ hjn hw3 hi3 hf3 => by
      have r0 : agreesOn r c3 c, ¬ UpRG r := fun r hr =>
        (hf3.1 r hr).trans (hf1.1 r hr)
      have rPa := (r0 130510 (by unfold UpRG; omega)).trans hPa
      have rT := (r0 130511 (by unfold UpRG; omega)).trans hT
      have mP : c3.nmem (bPa + j) = c.nmem (bPa + j) :=
        auto (hf3.2.2.2.2 _ (by omega)).trans
      exec_block
      all_goals grind
  have hf12 :=
    hf1.trans (auto hf2.mono)
  -- the row setup
  have hr2 := hf12.1
  obtain ⟨c3, k3, e3, hk3, hw3, h3a, h3b, h3j, h3r, hrr3, hrm3, ho3, hm3⟩ : runsEq P W (block [.copyN 130515 130511, .addN 130516 130511 130512, .copyN 130514 130001]) c2 3 c3,
    WordsBounded W c3 ∧ c3.nreg 130515 = bT ∧ c3.nreg 130516 = bT + n ∧
      c3.nreg 130514 = 1 ∧ keeps c3 c2 [130514, 130515, 130516] ∧
      c3.rreg = c2.rreg ∧ c3.rmem = c2.rmem ∧ c3.output = c2.output ∧ c3.nmem = c2.nmem := by
    exec_block
    all_goals grind
  have hf3 : PFr UpRG (fun a => bT ≤ a ∧ a < bT + L * n) c c3 :=
    ⟨by grind, hrr3.trans hf12.2.1,
      hrm3.trans hf12.2.2.1, ho3.trans hf12.2.2.2.1, fun a ha => by rw [hm3]; exact hf12.2.2.2.2 a ha⟩
  -- the rows
  obtain ⟨c', k, e, hk, hw', -, -, -, -, hf', -, hrows⟩ := auto forN (P := P) (W := W)
    (ri := 130514) (rn := 130513) (body := rowBody)
    (fun j c4 => WordsBounded W c4 ∧ c4.nreg 130514 = j ∧ c4.nreg 130513 = L ∧
      c4.nreg 130515 = bT + (j - 1) * n ∧ c4.nreg 130516 = bT + j * n ∧
      PFr UpRG (fun a => bT ≤ a ∧ a < bT + L * n) c c4 ∧ 1 ≤ j ∧
      ∀ i, i < j → ∀ x, x < n → c4.nmem (bT + i * n + x) = up^[2 ^ i] x)
    L (12 * n + 5) _
    (fun j c4 hjL ⟨hw4, hj4, hL4, h4a, h4b, hf4, hj1, hI4⟩ => by
      obtain ⟨c5⟩ := auto rowBody_exec (P := P) hw4 up (by
          intro m; induction m with
          | zero => intro x hx; exact hx
          | succ m ih => intro x hx; rw [Function.iterate_succ_apply]; grind)
        ((hf4.1 130001 (by unfold UpRG; omega)).trans hone) ((hf4.1 130512 (by unfold UpRG; omega)).trans hn)
      grind [PFr]) ⟨hw3, h3j, by grind,
      by omega, by omega, hf3, le_rfl, fun i hi x hx => by
        have : i = 0 := by omega
        subst this
        rw [hm3, Nat.zero_mul, add_zero, hI2 x (Nat.zero_le _) hx]
        simp⟩
  subst hk3
  refine ⟨c', 1 + (k2 + (3 + k)), e0 ;; e2 ;; e3 ;; e, ?_, hw', hf', hrows⟩
  have hLm : (12 * n + 5 + 2) * (L - 1) + (12 * n + 7) = 12 * n * L + 7 * L := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    grind
  omega
