module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoAsm2
public import Chazelle.Core.NFBuildPassRam

/-!
# The sweep RAM (WP-D), the assembly (piece I), part 3: the program and the cost

`asmProg ev init loop`: save the side `sw 7` into `sw 99` and set `sw 7 := 0`; stage 0 (`initS`);
stages 2/3 (`ev`); the initialisation of the answers (`ansInit`); the side-0 initialisation
(`init`); `sw 11 := ALLOC`; the query loop (`loop`).  `asm_cost`: the sum of the costs of the parts
is at most `κ D (K₁ + K₂ + L + 1) (F γ + ⌈log₂ (K₁ + K₂ + L + 1)⌉ + 1)`.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam

@[expose] public section

variable {k a b κE κ0 κL f Λ l₁ n₁ nT K₁ K₂ Lq S Lg TLR A₁ k₂ k₃ k₄ k₅ k₇ : ℕ}

/-- Save the side and select side `0` for stages 0–3. -/
def preS : List Instr := [.copyN (sw 99) (sw 7), .constN (sw 7) 0]

/-- **The program of the sweep.** -/
def asmProg (ev init loop : Stmt) : Stmt :=
  block preS ;; initS ;; ev ;; ansInit ;; init ;;
    .instr (.copyN (sw 11) ALLOC) ;; loop

/-- The constant of the assembly. -/
def asmK (κE κ0 κL : ℕ → ℕ) (D : ℕ) : ℕ := κE D + 238 * κ0 D + 10 * κL D + 1000

variable {P : Polygon} {W : ℕ}

theorem preS_exec (c : Config) (hw : WordsBounded W c) :
    runsEq P W (block preS) c 2 c', c'.nreg (sw 99) = c.nreg (sw 7) ∧
      c'.nreg (sw 7) = 0 ∧ (agreesOn r c' c, r ≠ sw 99 → r ≠ sw 7) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold preS
  simp_sw
  all_goals grind

/-- Stage 0 keeps `sw 99`. -/
theorem initS_keep99 {c c' : Config} (h : Exec P W initS c c' k) :
    c'.nreg (sw 99) = c.nreg (sw 99) := auto (BuildRam.exec_frameM h (show BuildRam.wrM (fun r => decide (r ≠ 240099)) initS = true by decide)).1

/-! ## The cost -/

theorem clog_mono (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  Nat.clog_mono_right 2 h

/-- **The cost of the assembly.** -/
theorem asm_cost
    (hn₁ : n₁ = K₁ + K₂ + 1) (hnT : nT = n₁ + Lq) (hl : l₁ ≤ Λ) (hS : S ≤ 16 * n₁)
    (hLg : Lg ≤ 16 * n₁) (hT : TLR ≤ l₁ + 6) (hA₁ : A₁ ≤ 3 * K₁ + 1)
    (h₂ : k₂ ≤ 220) (h₃ : k₃ ≤ κE * n₁ * (f + l₁ + 1)) (h₄ : k₄ ≤ 100 + 6 * (l₁ + 6))
    (h₅ : k₅ ≤ κ0 * (S + Lg + 2 * K₂ + 1) * (TLR + 1))
    (h₇ : k₇ ≤ κL * (Lq + 1) * (f + TLR + 1) + κL * (A₁ + 1) * (f + 1)) :
    2 + (k₂ + (k₃ + (k₄ + (k₅ + (1 + k₇))))) ≤
      (κE + 238 * κ0 + 10 * κL + 1000) * nT * (f + Λ + 1) := by
  set X := nT * (f + Λ + 1) with hX
  have hX1 : Λ + 1 ≤ X := by
    have : 1 * (f + Λ + 1) ≤ nT * (f + Λ + 1) := auto Nat.mul_le_mul_right
    omega
  have e3 : k₃ ≤ κE * X := by
    calc k₃ ≤ κE * n₁ * (f + l₁ + 1) := h₃
      _ ≤ κE * nT * (f + Λ + 1) := by
        apply Nat.mul_le_mul (auto Nat.mul_le_mul_left) (by omega)
      _ = κE * X := by grind
  have e5 : k₅ ≤ 238 * κ0 * X := by
    calc k₅ ≤ κ0 * (S + Lg + 2 * K₂ + 1) * (TLR + 1) := h₅
      _ ≤ κ0 * (34 * nT) * (7 * (f + Λ + 1)) := by
        apply Nat.mul_le_mul (auto Nat.mul_le_mul_left) (by omega)
      _ = 238 * κ0 * X := by grind
  have e7 : k₇ ≤ 10 * κL * X := by
    have a : κL * (Lq + 1) * (f + TLR + 1) ≤ κL * nT * (7 * (f + Λ + 1)) :=
      auto Nat.mul_le_mul (auto Nat.mul_le_mul_left)
    have b : κL * (A₁ + 1) * (f + 1) ≤ κL * (3 * nT) * (f + Λ + 1) :=
      auto Nat.mul_le_mul (auto Nat.mul_le_mul_left)
    grind
  grind
