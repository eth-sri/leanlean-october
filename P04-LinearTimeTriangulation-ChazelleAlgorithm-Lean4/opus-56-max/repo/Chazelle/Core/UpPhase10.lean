module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase9

/-!
# WP-J up phase, part 10: the registers of a grade and the cell of a chain

* `URegs`: the registers fixed during a grade; `Kept`: the registers a chain step keeps (the
  core band but the allocator; the grade registers of band `bUp`);
* `cellB`: the cell `[desc, NF, oracle, prev]` at the allocator, and the counters of the next
  chain (`cellB_exec`).
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {r n hp h g cnt γ cntP R A d f o x i s pg q t : ℕ} {B : Finset ℕ} {c c' : Config}

/-- The bands outside the phase bands `1 … 24`. -/
def OutB (b : ℕ) : Prop := b = 0 ∨ 25 ≤ b

/-- The registers kept by the parts of a chain step (the chain counters `170015 … 170018`,
`170035`, `170036` included). -/
def Kept (r : ℕ) : Prop :=
  ((OutB (bandOf r) ∨ r = 230000) ∧ r ≠ ALLOC) ∨
    (bandOf r = bUp ∧ (r < 170030 ∨ (170035 ≤ r ∧ r ≤ 170037) ∨ 170080 ≤ r))

attribute [grind =] OutB Kept

/-- **The registers fixed during grade `g`.** -/
structure URegs (c : Config) (n hp h g cnt γ cntP R : ℕ) : Prop where
  r01 : c.nreg 170001 = n
  r04 : c.nreg 170004 = hp
  r05 : c.nreg 170005 = h
  r07 : c.nreg 170007 = g
  r08 : c.nreg 170008 = cnt
  r10 : c.nreg 170010 = 2 ^ g
  r11 : c.nreg 170011 = γ
  r12 : c.nreg 170012 = cntP
  r14 : c.nreg 170014 = R
  r19 : c.nreg 170019 = 2 ^ (g - 1)
  r20 : c.nreg 170020 = 1
  r21 : c.nreg 170021 = 2
  r22 : c.nreg 170022 = 3
  r23 : c.nreg 170023 = 5
  r25 : c.nreg 170025 = 4
  r26 : c.nreg 170026 = 6
  r28 : c.nreg 170028 = n - 1
  r29 : c.nreg 170029 = 0
  r37 : c.nreg 170037 = 7

/-- The cell of a chain and the counters of the next chain. -/
def cellB : Stmt := block [.copyN 170034 9999, .storeN 170034 170030,
  .addN 170034 170034 170020, .storeN 170034 170031,
  .addN 170034 170034 170020, .storeN 170034 170032,
  .addN 170034 170034 170020, .storeN 170034 170018,
  .copyN 170018 9999, .addN 9999 9999 170025,
  .addN 170015 170015 170020, .addN 170016 170016 170010,
  .addN 170035 170035 170026, .addN 170036 170036 170021]

section proofs

variable {P : Polygon} {W : ℕ}

theorem kept_of (h : bandOf r = bUp)
    (h' : r < 170030 ∨ (170035 ≤ r ∧ r ≤ 170037) ∨ 170080 ≤ r) : Kept r :=
  by grind

theorem Kept.ne_alloc (h : Kept r) : r ≠ ALLOC := by
  grind

/-- A kept register is outside a set of phase bands without `bCore` and `bUp`. -/
theorem Kept.not_mem (h : Kept r) (hsub : ∀ b ∈ B, 1 ≤ b ∧ b ≤ 24)
    (h23 : bCore ∉ B) (h17 : bUp ∉ B) : bandOf r ∉ B := by
  grind

/-- A register of an outside band is outside a set of phase bands. -/
theorem OutB.not_mem (h : OutB (bandOf r))
    (hsub : ∀ b ∈ B, 1 ≤ b ∧ b ≤ 24) : bandOf r ∉ B := by
  grind

/-- A kept register is in one of the listed ranges. -/
theorem Kept.range (h : Kept r) :
    r < 10000 ∨ r = 230000 ∨ 250000 ≤ r ∨ (170000 ≤ r ∧ r < 170030) ∨
      (170035 ≤ r ∧ r ≤ 170037) ∨ (170080 ≤ r ∧ r < 180000) := by
  grind

/-- The registers of `URegs`. -/
def URegR (r : ℕ) : Prop := (170000 ≤ r ∧ r < 170015) ∨ (170019 ≤ r ∧ r < 170030) ∨ r = 170037

attribute [grind =] URegR

theorem URegR.kept (h : URegR r) : Kept r :=
  by grind

section
variable (hu : URegs c n hp h g cnt γ cntP R)
include hu

theorem URegs.of_frame
    (hk : agreesOn r c' c, URegR r) :
    URegs c' n hp h g cnt γ cntP R := by
  have k : agreesOn r c' c, 170000 ≤ r → r < 170015 := by grind
  have k' : agreesOn r c' c, 170019 ≤ r → r < 170030 := by grind
  exact ⟨(k _ (by omega) (by omega)).trans hu.r01, (k _ (by omega) (by omega)).trans hu.r04,
    (k _ (by omega) (by omega)).trans hu.r05, (k _ (by omega) (by omega)).trans hu.r07,
    (k _ (by omega) (by omega)).trans hu.r08, (k _ (by omega) (by omega)).trans hu.r10,
    (k _ (by omega) (by omega)).trans hu.r11, (k _ (by omega) (by omega)).trans hu.r12,
    (k _ (by omega) (by omega)).trans hu.r14, (k' _ (by omega) (by omega)).trans hu.r19,
    (k' _ (by omega) (by omega)).trans hu.r20, (k' _ (by omega) (by omega)).trans hu.r21,
    (k' _ (by omega) (by omega)).trans hu.r22, (k' _ (by omega) (by omega)).trans hu.r23,
    (k' _ (by omega) (by omega)).trans hu.r25, (k' _ (by omega) (by omega)).trans hu.r26,
    (k' _ (by omega) (by omega)).trans hu.r28, (k' _ (by omega) (by omega)).trans hu.r29,
    (hk _ (by grind)).trans hu.r37⟩

theorem URegs.of_kept
    (hk : agreesOn r c' c, Kept r) :
    URegs c' n hp h g cnt γ cntP R :=
  auto hu.of_frame

end

/-- A chain is determined by its polygon, start and length. -/
theorem chain_eq {C C' : Chain} (h1 : C.P = C'.P) (h2 : C.s = C'.s) (h3 : C.m = C'.m) :
    C = C' := by
  cases C; cases C'; grind

/-- **The cell of a chain.** -/
theorem cellB_exec (hw : WordsBounded W c)
    (hA : c.nreg ALLOC = A) (h30 : c.nreg 170030 = d) (h31 : c.nreg 170031 = f)
    (h32 : c.nreg 170032 = o) (h18 : c.nreg 170018 = x) (h15 : c.nreg 170015 = i)
    (h16 : c.nreg 170016 = s) (h10 : c.nreg 170010 = pg) (h35 : c.nreg 170035 = q)
    (h36 : c.nreg 170036 = t) (h20 : c.nreg 170020 = 1) (h21 : c.nreg 170021 = 2)
    (h25 : c.nreg 170025 = 4) (h26 : c.nreg 170026 = 6)
    (hWA : A + 4 ≤ W) (hWi : i + 1 ≤ W) (hWs : s + pg ≤ W) (hWq : q + 6 ≤ W) (hWt : t + 2 ≤ W) :
    runsEq P W cellB c 14 c', WordsBounded W c' ∧
      c'.nreg ALLOC = A + 4 ∧ c'.nreg 170018 = A ∧ c'.nreg 170015 = i + 1 ∧
      c'.nreg 170016 = s + pg ∧ c'.nreg 170035 = q + 6 ∧ c'.nreg 170036 = t + 2 ∧
      c'.nmem A = d ∧ c'.nmem (A + 1) = f ∧ c'.nmem (A + 2) = o ∧ c'.nmem (A + 3) = x ∧
      (∀ a, (a < A ∨ A + 4 ≤ a) → c'.nmem a = c.nmem a) ∧
      keeps c' c [170034, 170018, 170015, 170016, 170035, 170036, ALLOC] ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [hA, h30, h31, h32, h18, h15, h16, h10, h35, h36,
    h20, h21, h25, h26]); omega)
  refine ⟨rfl, ‹_›, by grind, by grind, by grind, by grind, by grind, by grind, ?_, ?_, ?_, ?_, by grind,
    by grind, rfl, rfl, rfl⟩
  all_goals grind
