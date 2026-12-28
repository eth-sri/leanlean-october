module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleAtFacts

/-!
# Lemma 3.6 (WP-H), RAM part 17: loading the constants of the query

`qLoad` reads the structure at `O` (register `120000`), its chain descriptor and normal form,
the query origin (`120001 … 120003`) and the direction (`120004`) into the constant registers
`120010 … 120049` of the query (`QConst`).  Main result: `qLoad_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
@[expose] public section

variable {P : Polygon} {W O E k : ℕ} {m : ℕ → ℕ} {V : QV} {H : Host} {C : Chain} {N : NF}
  {B : OracleBook.BookData} {o : QOrigin}

/-- The small constants, and the words at `O`, `O + 1`, `O + 4 … O + 17`. -/
def qLoadA : Stmt :=
  block [.inputSize 120010, .constN 120011 1, .constN 120012 0, .constN 120048 2,
    .constN 120028 6, .copyN 120190 120000, .loadN 120013 120190, .addN 120190 120190 120011,
    .loadN 120014 120190, .addN 120190 120190 120011, .addN 120190 120190 120011,
    .addN 120190 120190 120011, .loadN 120030 120190, .addN 120190 120190 120011,
    .loadN 120031 120190, .addN 120190 120190 120011, .loadN 120032 120190,
    .addN 120190 120190 120011, .loadN 120033 120190, .addN 120190 120190 120011,
    .loadN 120034 120190, .addN 120190 120190 120011, .loadN 120035 120190,
    .addN 120190 120190 120011, .loadN 120036 120190, .addN 120190 120190 120011,
    .loadN 120037 120190, .addN 120190 120190 120011, .loadN 120038 120190,
    .addN 120190 120190 120011, .loadN 120039 120190, .addN 120190 120190 120011,
    .loadN 120040 120190, .addN 120190 120190 120011, .loadN 120041 120190,
    .addN 120190 120190 120011, .loadN 120042 120190, .addN 120190 120190 120011,
    .loadN 120049 120190]

/-- The chain descriptor and the areas of the normal form. -/
def qLoadB : Stmt :=
  block [.copyN 120190 120013, .addN 120190 120190 120011, .loadN 120015 120190,
    .addN 120190 120190 120011, .loadN 120016 120190, .addN 120190 120190 120011,
    .loadN 120017 120190, .addN 120190 120190 120011, .loadN 120018 120190,
    .addN 120019 120016 120016, .constN 120191 7, .addN 120020 120019 120191,
    .constN 120191 6, .addN 120029 120019 120191, .constN 120191 3,
    .addN 120190 120014 120191, .loadN 120043 120190, .addN 120190 120190 120011,
    .loadN 120044 120190, .addN 120190 120190 120011, .loadN 120045 120190,
    .addN 120190 120190 120011, .loadN 120046 120190, .addN 120190 120190 120011,
    .loadN 120047 120190]

/-- The derived constants: `sideS`, the top vertex, the height vertex, the direction bit, the
origin. -/
def qLoadC : Stmt :=
  ifEq 120018 120011 (.instr (.copyN 120021 120017)) (.instr (.subN 120021 120019 120017)) ;;
    .instr (.addN 120022 120015 120017) ;;
      modSub 120022 120010 ;;
        ifEq 120001 120011 (.instr (.copyN 120023 120003)) (.instr (.copyN 120023 120002)) ;;
          ifEq 120004 120011 (.instr (.constN 120024 1)) (.instr (.constN 120024 0)) ;;
            block [.copyN 120025 120001, .copyN 120026 120002, .copyN 120027 120003]

/-- **Loading the constants of the query.** -/
def qLoad : Stmt := qLoadA ;; qLoadB ;; qLoadC

/-- The registers written by `qLoad`. -/
def BLd (r : ℕ) : Bool := decide (120010 ≤ r ∧ r ≤ 120049) || decide (120190 ≤ r ∧ r ≤ 120191)

attribute [grind =] BLd

theorem wr_qLoad : wr BLd qLoad = true := by decide

/-- The values loaded by `qLoadA`. -/
theorem qLoadA_exec
    (hA : QAt P m O E V H C N B k) (hEW : E ≤ W)
    (c : Config) (hw : WordsBounded W c) (hm : c.nmem = m) (hO : c.nreg 120000 = O)
    (hW : P.n + 8 ≤ W) :
    runsEq P W qLoadA c 39 c',
      c'.nreg 120010 = P.n ∧ c'.nreg 120011 = 1 ∧ c'.nreg 120012 = 0 ∧ c'.nreg 120048 = 2 ∧
      c'.nreg 120028 = 6 ∧ c'.nreg 120013 = V.D ∧ c'.nreg 120014 = V.NB ∧
      c'.nreg 120030 = V.A ∧ c'.nreg 120031 = V.POS ∧ c'.nreg 120032 = V.FL ∧
      c'.nreg 120033 = V.LAB ∧ c'.nreg 120034 = V.DL ∧ c'.nreg 120035 = V.nD ∧
      c'.nreg 120036 = V.ORD ∧ c'.nreg 120037 = V.RK ∧ c'.nreg 120038 = V.CH ∧
      c'.nreg 120039 = V.K ∧ c'.nreg 120040 = V.MD ∧ c'.nreg 120041 = V.TB ∧
      c'.nreg 120042 = V.L ∧ c'.nreg 120049 = V.μ := by
  have hOE := hA.O_le
  unfold qLoadA
  exec_block
  all_goals (config_simp; (try simp only [hO, hm, Nat.add_assoc] at *); (try norm_num); (try omega))
  exact ⟨hA.lD, hA.lNB, hA.lA, hA.lPOS, hA.lFL, hA.lLAB, hA.lDL, hA.lnD, hA.lORD, hA.lRK, hA.lCH,
    hA.lK, hA.lMD, hA.lTB, hA.lL, hA.lμ⟩

/-- The registers written by `qLoadB`. -/
def BLdB (r : ℕ) : Bool :=
  decide (120015 ≤ r ∧ r ≤ 120020) || decide (r = 120029) || decide (120043 ≤ r ∧ r ≤ 120047) ||
    decide (120190 ≤ r ∧ r ≤ 120191)

attribute [grind =] BLdB

theorem wr_qLoadB : wr BLdB qLoadB = true := by decide

/-- The values loaded by `qLoadB`. -/
theorem qLoadB_exec
    (hA : QAt P m O E V H C N B k) (hEW : E ≤ W)
    (c : Config) (hw : WordsBounded W c) (hm : c.nmem = m) (h11 : c.nreg 120011 = 1)
    (h13 : c.nreg 120013 = V.D) (h14 : c.nreg 120014 = V.NB) (hmW : 2 * V.m + 7 ≤ W) :
    runsEq P W qLoadB c 25 c',
      c'.nreg 120015 = V.s ∧ c'.nreg 120016 = V.m ∧ c'.nreg 120017 = V.tIdx ∧
      c'.nreg 120018 = V.β ∧ c'.nreg 120019 = 2 * V.m ∧ c'.nreg 120020 = 2 * V.m + 7 ∧
      c'.nreg 120029 = 2 * V.m + 6 ∧ c'.nreg 120043 = V.CB ∧ c'.nreg 120044 = V.AB ∧
      c'.nreg 120045 = V.RB ∧ c'.nreg 120046 = V.SB ∧ c'.nreg 120047 = V.LB := by
  have hD := hA.D_le
  have hNB := hA.NB_TB
  have hTB := hA.TB_le
  exec_block
  all_goals (config_simp; (try simp only [h11, h13, h14, hm, hA.dm, Nat.add_assoc] at *); (try norm_num); (try omega))
  exact ⟨hA.ds, hA.dt, hA.dβ, by ring, hA.nCB, hA.nAB, hA.nRB, hA.nSB, hA.nLB⟩

/-- The height vertex of a query origin. -/
def qhzOf : QOrigin → ℕ
  | .sym (.vtx i) => i
  | .sym (.onEdge _ h) => h
  | .box h => h

/-- The origin data of a query origin (`none`: a box origin). -/
noncomputable def qzoOf (Q : Polygon) : QOrigin → Option Point
  | .sym p => some (p.eval Q)
  | .box _ => none

/-- The direction bit of a direction word. -/
def σbOf (v : ℕ) : ℕ := if v = 1 then 1 else 0

/-- The registers written by `qLoadC`. -/
def BLdC (r : ℕ) : Bool := decide (120021 ≤ r ∧ r ≤ 120027)

attribute [grind =] σbOf BLdC

theorem wr_qLoadC : wr BLdC qLoadC = true := by decide

set_option hygiene false

local macro "obtain_o1" : tactic => `(tactic| (
    obtain ⟨o1, o2⟩ := ho
    obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (S := .instr (.copyN 120023 120003))
      (show c₃.nreg 120001 ≠ c₃.nreg 120011 by
        rw [g1, g _ (by norm_num) (by norm_num)];  omega) eB
    grind [qhzOf]))

local macro "rw_bandReg" : tactic => `(tactic| (
    rw [show bandReg bOQuery 1 = 120001 from rfl] at ho
    rcases o with (i | ⟨e, h⟩) | h <;> simp only [QOriginIn, Config.SymPtIn] at ho <;> norm_num at ho))

/-- The derived constants of `qLoadC`. -/
theorem qLoadC_exec (c : Config) (hw : WordsBounded W c) {n s m t β : ℕ}
    (hn : c.nreg 120010 = n) (h11 : c.nreg 120011 = 1) (hs : c.nreg 120015 = s)
    (ht : c.nreg 120017 = t) (hβ : c.nreg 120018 = β) (h19 : c.nreg 120019 = 2 * m)
    (hst : s + t < 2 * n) (hsW : s + t ≤ W) (hW : 1 ≤ W)
    (ho : QOriginIn c (bandReg bOQuery 1) o) :
    runs P W qLoadC c 30 c', FrameB BLdC c c' ∧
      c'.nreg 120021 = (if β = 1 then t else 2 * m - t) ∧ c'.nreg 120022 = (s + t) % n ∧
      c'.nreg 120023 = qhzOf o ∧ c'.nreg 120024 = σbOf (c.nreg 120004) ∧
      c'.nreg 120025 = c.nreg 120001 ∧ c'.nreg 120026 = c.nreg 120002 ∧
      c'.nreg 120027 = c.nreg 120003 := by
  -- 1. sideS
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runs P W (ifEq 120018 120011
      (.instr (.copyN 120021 120017)) (.instr (.subN 120021 120019 120017))) c 5 c₁,
    c₁.nreg 120021 = (if β = 1 then t else 2 * m - t) ∧
      keeps c₁ c [120021] := by
    by_cases hb : β = 1
    · obtain ⟨c₁, e₁, v₁, r₁⟩ := copy_exec (P := P) hw 120021 120017
      exact ⟨c₁, _, ifEq_eq_exec (by omega) e₁, by omega,
        by grind, r₁⟩
    · obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (S := .instr (.copyN 120021 120017))
        (show c.nreg 120018 ≠ c.nreg 120011 by rw [hβ, h11]; exact hb)
        (Exec.subN (P := P) hw 120021 120019 120017)
      grind
  have w₁ := e₁.wb_right
  -- 2. the top vertex
  obtain ⟨c₂, e₂, v₂, r₂, -⟩ := add_exec (P := P) w₁ 120022 120015 120017 (by grind)
  rw [r₁ _ (by decide), r₁ _ (by decide), hs, ht] at v₂
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃, -⟩ := modSub_exec (P := P) (r := 120022) (nr := 120010)
    (by decide) c₂ e₂.wb_right (by grind)
  rw [v₂, r₂ _ (by decide), r₁ _ (by decide), hn] at v₃
  have R₃ : keeps c₃ c [120021, 120022] := by grind
  have w₃ := e₃.wb_right
  -- 3. the height vertex
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, r₄⟩ : runs P W (ifEq 120001 120011
      (.instr (.copyN 120023 120003)) (.instr (.copyN 120023 120002))) c₃ 5 c₄,
    c₄.nreg 120023 = qhzOf o ∧ keeps c₄ c₃ [120023] := by
    obtain ⟨cA, eA, vA, rA⟩ := copy_exec (P := P) w₃ 120023 120003
    obtain ⟨cB, eB, vB, rB⟩ := copy_exec (P := P) w₃ 120023 120002
    have g1 : c₃.nreg 120011 = 1 := by grind
    have g : agreesOn r c₃ c, 120001 ≤ r → r ≤ 120003 := by grind
    rw_bandReg
    · obtain_o1
    · obtain ⟨o1, o2, o3⟩ := ho
      refine ⟨cA, _, ifEq_eq_exec (by grind) eA,
        by omega, ?_, rA⟩
      grind [qhzOf]
    · obtain_o1
  have w₄ := e₄.wb_right
  -- 4. the direction bit
  obtain ⟨c₅, k₅, e₅, hk₅, v₅, r₅⟩ : runs P W (ifEq 120004 120011
      (.instr (.constN 120024 1)) (.instr (.constN 120024 0))) c₄ 5 c₅,
    c₅.nreg 120024 = σbOf (c.nreg 120004) ∧ keeps c₅ c₄ [120024] := by
    have g1 : c₄.nreg 120011 = 1 := by grind
    have g4 : c₄.nreg 120004 = c.nreg 120004 := by
      grind
    by_cases hd : c.nreg 120004 = 1
    · obtain ⟨cA, eA, vA, rA⟩ := const_exec (P := P) w₄ 120024 1 hW
      exact ⟨cA, _, ifEq_eq_exec (by omega) eA, by omega,
        by grind, rA⟩
    · obtain ⟨cB, eB, vB, rB⟩ := const_exec (P := P) w₄ 120024 0 (by omega)
      obtain ⟨k', e', hk'⟩ := ifEq_ne_exec (S := .instr (.constN 120024 1))
        (show c₄.nreg 120004 ≠ c₄.nreg 120011 by rw [g1, g4]; exact hd) eB
      grind
  have w₅ := e₅.wb_right
  -- 5. the origin
  obtain ⟨c₆, k₆, e₆, hk₆, v₆⟩ : runsEq P W (block [.copyN 120025 120001, .copyN 120026 120002, .copyN 120027 120003]) c₅ 3 c₆,
    (c₆.nreg 120025 = c₅.nreg 120001 ∧ c₆.nreg 120026 = c₅.nreg 120002 ∧
        c₆.nreg 120027 = c₅.nreg 120003 ∧ agreesOn r c₆ c₅, r < 120025 ∨ 120027 < r) := by
    exec_block
    grind
  obtain ⟨v25, v26, v27, r₆⟩ := v₆
  have ex : Exec P W qLoadC c c₆ _ := e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆
  have G : agreesOn r c₅ c, 120001 ≤ r → r ≤ 120004 := by grind
  refine ⟨c₆, _, ex, by omega, exec_frameB ex wr_qLoadC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  all_goals grind

/-- The values of the query: the structure's, with the origin and the direction. -/
noncomputable def qV (V : QV) (P : Polygon) (o : QOrigin) (d : ℕ) : QV :=
  { V with hz := qhzOf o, σb := σbOf d, zo := qzoOf P.sheared o }

theorem wr_qLoadA : wr BLd qLoadA = true := by decide

section
variable (hA : QAt P m O E V H C N B k)
include hA

/-- **Loading the constants of the query.** -/
theorem qLoad_exec
    (hEW : E ≤ W)
    (c : Config) (hw : WordsBounded W c) (hm : c.nmem = m) (hO : c.nreg 120000 = O)
    (hW : 8 * P.n + 32 ≤ W) (ho : QOriginIn c (bandReg bOQuery 1) o)
    (hol : o.Lt P.n) :
    runs P W qLoad c 100 c', FrameB BLd c c' ∧
      QConst P (qV V P o (c.nreg 120004)) c' := by
  have_hQn
  obtain ⟨-, -, hd1, hd2, hd3, -⟩ := hA.desc
  have hVm : V.m = C.m := by rw [← hA.dm, hd2]
  have hVs : V.s = C.s := by rw [← hA.ds, hd1]
  have hVt : V.tIdx = C.topIdx := by rw [← hA.dt, hd3]
  have hmn : C.m < P.n := by have := C.m_lt; rw [hA.CQ, hQn] at this; omega
  have hsn : C.s < P.n := by have := hA.s_lt; rw [hA.CQ, hQn] at this; omega
  have htl := C.topIdx_le
  obtain ⟨c₁, k₁, e₁, hk₁, a10, a11, a12, a48, a28, a13, a14, a30, a31, a32, a33, a34, a35, a36,
    a37, a38, a39, a40, a41, a42, a49⟩ := auto qLoadA_exec hA hEW c
  have f₁ := exec_frameB e₁ wr_qLoadA
  obtain ⟨c₂, k₂, e₂, hk₂, b15, b16, b17, b18, b19, b20, b29, b43, b44, b45, b46, b47⟩ :=
    auto qLoadB_exec hA hEW c₁ e₁.wb_right
  have g₂ := (exec_frameB e₂ wr_qLoadB).1
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, v21, v22, v23, v24, v25, v26, v27⟩ := auto qLoadC_exec (P := P) c₂
    e₂.wb_right (n := P.n)
    _ _ b15 b17 b18 b19
    _ _ _ (show QOriginIn c₂ (bandReg bOQuery 1) o by
      have hr : agreesOn r c₂ c, 120001 ≤ r → r ≤ 120004 := by grind
      rcases o with (i | ⟨e, h⟩) | h <;> simp only [QOriginIn, Config.SymPtIn] at ho ⊢ <;>
        grind <;> grind <;> omega)
  have hd4 : c₂.nreg 120004 = c.nreg 120004 := by
    rwd [g₂, f₁.1]
  have hr0 : agreesOn r c₂ c, 120001 ≤ r → r ≤ 120003 := fun r a b => by
    rw [auto g₂ r, auto f₁.1 r]
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, exec_frameB (e₁ ;; e₂ ;; e₃) wr_qLoad, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [(show ∀ r, BLdC r = false → BLdB r = false → c₃.nreg r = c₁.nreg r by grind) _ (by decide) (by decide)]; assumption)
    | (rw [f₃.1 _ (by decide)]; assumption)
    | skip
  · rw [v21]; exact hA.sS.symm
  · rw [v22]; exact hA.tv.symm
  · exact v23
  · grind [qV]
  · rwd [hr0] at v25 v26 v27
    rw_bandReg
    · exact Or.inr ⟨by omega, .vtx i, hol,
        ⟨by omega, by grind⟩, rfl⟩
    · exact Or.inr ⟨by omega, .onEdge e h, hol,
        ⟨by omega, by grind, by grind⟩, rfl⟩
    · exact Or.inl ⟨by omega, rfl⟩

/-- The structure facts do not read the origin and direction of the values. -/
theorem QAt.withQ
    (o : QOrigin)
    (d : ℕ) : QAt P m O E (qV V P o d) H C N B k := { hA with }

/-- The value facts of the query. -/
theorem QAt.qvok
    (hol : o.Lt P.n) (d : ℕ) : QVOK P C (qV V P o d) := by
  obtain ⟨-, -, hd1, hd2, hd3, hd4⟩ := hA.desc
  have hsn : C.s < P.n := by have := hA.s_lt; rw [hA.CQ, show P.sheared.n = P.n from shear_n _ _] at this; omega
  refine ⟨hA.CQ, by show V.s = C.s; rw [← hA.ds, hd1], by show V.m = C.m; rw [← hA.dm, hd2],
    ?_, ?_, ?_, by show V.s < P.n; rw [← hA.ds, hd1]; omega⟩
  · show V.sS = C.sideS C.sideBeta
    rw [hA.sS, ← hA.dβ, ← hA.dt, hd3, ← hA.dm, hd2]
    grind [Chain.sideS]
  · show qhzOf o < P.n
    rcases o with (i | ⟨e, h⟩) | h
    · exact hol
    · exact hol.2
    · exact hol
  grind [qV]
