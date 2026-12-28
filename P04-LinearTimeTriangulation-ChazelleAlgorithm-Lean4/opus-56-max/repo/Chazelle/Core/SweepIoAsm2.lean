module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoAsm

/-!
# The sweep RAM (WP-D), the assembly (piece I), part 2: the initialisation of the answers

`ansInit` (after stages 2/3): the constants `K0 … K6`, the model descriptors of `C₁`, `C₂` again
(`mdBlk`, so that `AEnv.hmd₁`, `AEnv.hmd₂` hold), the side `sSide := sw 99` (saved on entry), and
the table of powers `2 ^ j` at `TBR := ALLOC` for `j < TLR`, the least `TLR` with
`64 (K₁ + K₂ + 1) ≤ 2 ^ TLR` (so `TLR ≤ ⌈log₂ (K₁ + K₂ + 1)⌉ + 6`).  `ansInit_exec`.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam

@[expose] public section

/-! ## Registers and program -/

variable {n t r : ℕ}

def tT : ℕ := sw 700
def tV : ℕ := sw 701
def tN : ℕ := sw 702
def tA : ℕ := sw 703
def tB : ℕ := sw 704

attribute [grind =] tT tV tN tA tB

/-- The constants `K0 … K6`. -/
def ksL : List Instr :=
  [.constN K0 0, .constN K1 1, .constN K6 6, .constN K4 4, .constN K5 5, .constN K2 2, .constN K3 3]

/-- The side, `64 (K₁ + K₂ + 1)`, the table base, the counters. -/
def tHead : List Instr :=
  [.copyN sSide (sw 99), .loadN tA (sw 3), .loadN tB (sw 4), .addN tN tA tB, .addN tN tN K1,
    .addN tN tN tN, .addN tN tN tN, .addN tN tN tN, .addN tN tN tN, .addN tN tN tN,
    .addN tN tN tN, .copyN TBR ALLOC, .constN tT 0, .constN tV 1]

/-- One entry of the table. -/
def tBody : List Instr :=
  [.storeN ALLOC tV, .addN ALLOC ALLOC K1, .addN tV tV tV, .addN tT tT K1]

/-- **The initialisation of the answers.** -/
def ansInit : Stmt :=
  block ksL ;; mdBlk ;; block tHead ;;
    .whileLtN tV tN (block tBody) ;; block [.copyN TLR tT]

variable {P : Polygon} {W : ℕ}

/-! ## The blocks -/

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem ksL_exec (hW : 6 ≤ W) :
    runsEq P W (block ksL) c 7 c', Consts c' ∧
      (agreesOn r c' c, (r < K0 ∨ K3 < r)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold ksL Consts K0 K1 K2 K3 K4 K5 K6
  simp_sw
  all_goals try omega
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, rfl, rfl, rfl, rfl⟩ <;> config_simp
  simp only [upd]
  rwd [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right,
    ite_eq_right, ite_eq_right, ite_eq_right]

theorem tHead_exec (hk1 : c.nreg K1 = 1)
    (hn : c.nmem (c.nreg (sw 3)) + c.nmem (c.nreg (sw 4)) + 1 = n) (hW : 64 * n ≤ W) :
    runsEq P W (block tHead) c 14 c', c'.nreg sSide = c.nreg (sw 99) ∧
      c'.nreg tN = 64 * n ∧ c'.nreg TBR = c.nreg ALLOC ∧ c'.nreg tT = 0 ∧ c'.nreg tV = 1 ∧
      keeps c' c [sSide, tA, tB, tN, TBR, tT, tV] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold tHead sSide tA tB tN TBR tT tV ALLOC K1 at *
  simp_sw
  all_goals try (config_simp; omega)
  grind

theorem tBody_exec (hk1 : c.nreg K1 = 1)
    (h1 : c.nreg ALLOC + 1 ≤ W) (h2 : c.nreg tV + c.nreg tV ≤ W) (h3 : c.nreg tT + 1 ≤ W) :
    runsEq P W (block tBody) c 4 c', c'.nreg ALLOC = c.nreg ALLOC + 1 ∧
      c'.nreg tV = c.nreg tV + c.nreg tV ∧ c'.nreg tT = c.nreg tT + 1 ∧
      keeps c' c [ALLOC, tV, tT] ∧
      c'.nmem = upd c.nmem (c.nreg ALLOC) (c.nreg tV) ∧
      sameRest c' c := by
  unfold tBody tT tV ALLOC K1 at *
  simp_sw
  all_goals grind

end

/-! ## The table loop -/

theorem pow_clog64 (n : ℕ) : 64 * n ≤ 2 ^ (Nat.clog 2 n + 6) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) n
  grind

theorem lt_of_pow_lt (h : 2 ^ t < 64 * n) : t < Nat.clog 2 n + 6 := by
  by_contra hc
  push Not at hc
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hc
  have := pow_clog64 n
  omega

/-- The invariant of the table loop (base `A`, bound `Λ = ⌈log₂ n⌉`). -/
abbrev tInv (A Λ n : ℕ) (c' : Config) : Prop :=
  c'.nreg tV = 2 ^ c'.nreg tT ∧ c'.nreg ALLOC = A + c'.nreg tT ∧
    (∀ i, i < c'.nreg tT → c'.nmem (A + i) = 2 ^ i) ∧ c'.nreg tT ≤ Λ + 6 ∧ c'.nreg tN = 64 * n

section
variable (c : Config) (hw : WordsBounded W c)
include hw

set_option maxRecDepth 20000 in
/-- **The table loop.** -/
theorem tLoop_exec (hk1 : c.nreg K1 = 1)
    (htN : c.nreg tN = 64 * n) (htT : c.nreg tT = 0) (htV : c.nreg tV = 1)
    (hW1 : c.nreg ALLOC + 6 * (Nat.clog 2 n + 6) ≤ W) (hW2 : 128 * n ≤ W)
    (hW3 : Nat.clog 2 n + 7 ≤ W) :
    ∃ c' k, Exec P W (.whileLtN tV tN (block tBody)) c c' k ∧ k ≤ 6 * (Nat.clog 2 n + 6) + 2 ∧
      c'.nreg ALLOC = c.nreg ALLOC + c'.nreg tT ∧ 64 * n ≤ 2 ^ c'.nreg tT ∧
      c'.nreg tT ≤ Nat.clog 2 n + 6 ∧
      (∀ i, i < c'.nreg tT → c'.nmem (c.nreg ALLOC + i) = 2 ^ i) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧
      (∀ j, j < 700 → c'.nreg (sw j) = c.nreg (sw j)) ∧
      (agreesOn r c' c, bandOf r ∉ ioBands → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ ioBands → c'.rreg r = c.rreg r) ∧ c'.output = c.output ∧
      c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  set A := c.nreg ALLOC with hA
  set Λ := Nat.clog 2 n with hΛ
  have hiK : ∀ c', IInv W c c' → c'.nreg K1 = 1 := fun c' h' => by
    rw [auto h'.hin]; omega
  have hw' := auto IRS.while (b := tN) (tInv A Λ n)
    (fun c' => Λ + 6 - c'.nreg tT) 4
    (fun c' hc' hlt => by
      obtain ⟨h1, -, -, -, h5⟩ := hc'
      rw [h1, h5] at hlt
      have := lt_of_pow_lt hlt
      omega)
    (fun c' hI' hc' hlt hroom => by
      obtain ⟨h1⟩ := hc'
      have hlt' : 2 ^ c'.nreg tT < 64 * n := by omega
      have htl := lt_of_pow_lt hlt'
      obtain ⟨c'', k, ex, hk, a1, aV, aT, ar, am, arr, arm, ao⟩ :=
        auto tBody_exec (P := P) c' hI'.hw (hiK c' hI')
      refine IRS.ofExec hI' ex (by omega) (fun r hr hra => ar r hra ?_ ?_) arr (fun a ha => ?_)
        arm ao (by omega) (by omega) ⟨⟨?_, ?_, fun i hi => ?_, ?_, ?_⟩, ?_⟩ |>.mono le_rfl
        fun _ h => h
      · grind
      · grind
      · rwd [am, upd_other]
      · grind
      · omega
      · rw [am]
        grind
      all_goals grind)
    ⟨hw, by omega, le_rfl, by omega, by grind⟩
  obtain ⟨c', k, ex, hk, hI', hfr, ⟨h1, h2, h3, h4, h5⟩, hex⟩ := hw'
  rw [htT] at hk
  refine ⟨c', k, ex, by omega, h2, ?_, h4, h3, hI'.hm, hI'.hrm, fun j hj => auto hI'.hin, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.2⟩
  omega

/-! ## The initialisation -/

theorem copy1_exec (d s : ℕ) :
    runsEq P W (block [.copyN d s]) c 1 c', c'.nreg d = c.nreg s ∧
      keeps c' c [d] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  grind

end

theorem sw_band (hr : bandOf r ∉ sweepBands ∪ oracleBands) (j : ℕ) (hj : j < 10000) :
    r ≠ sw j := by
  grind

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **The initialisation of the answers.** -/
theorem ansInit_exec (c : Config) (hw : WordsBounded W c) (h90 : c.nreg (sw 90) = 0)
    (h91 : c.nreg (sw 91) = 1) (s20 : c.nreg (sw 20) + 5 ≤ c.nreg ALLOC)
    (s21 : c.nreg (sw 21) + 5 ≤ c.nreg ALLOC) (b3 : c.nreg (sw 3) < c.nreg ALLOC)
    (b4 : c.nreg (sw 4) < c.nreg ALLOC)
    (hn : c.nmem (c.nreg (sw 3)) + c.nmem (c.nreg (sw 4)) + 1 = n)
    (hW1 : c.nreg ALLOC + 100 + 6 * (Nat.clog 2 n + 6) ≤ W) (hW2 : 128 * n ≤ W) :
    ∃ c' k, Exec P W ansInit c c' k ∧ k ≤ 100 + 6 * (Nat.clog 2 n + 6) ∧
      Frame (sweepBands ∪ oracleBands) c c' k ∧
      Consts c' ∧ c'.nreg sSide = c.nreg (sw 99) ∧
      c'.nreg (sw 30) = c.nreg ALLOC ∧ c'.nreg (sw 31) = c.nreg ALLOC + 6 ∧
      c'.nmem (c.nreg ALLOC) = 0 ∧
      (∀ j, j < 5 → c'.nmem (c.nreg ALLOC + 1 + j) = c.nmem (c.nreg (sw 20) + j)) ∧
      c'.nmem (c.nreg ALLOC + 6) = 0 ∧
      (∀ j, j < 5 → c'.nmem (c.nreg ALLOC + 6 + 1 + j) = c.nmem (c.nreg (sw 21) + j)) ∧
      c'.nreg TBR = c.nreg ALLOC + 12 ∧ c'.nreg ALLOC = c'.nreg TBR + c'.nreg TLR ∧
      64 * n ≤ 2 ^ c'.nreg TLR ∧ c'.nreg TLR ≤ Nat.clog 2 n + 6 ∧
      (∀ i, i < c'.nreg TLR → c'.nmem (c'.nreg TBR + i) = 2 ^ i) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (∀ j, j < 700 → j ≠ 30 → j ≠ 31 → j ≠ 96 → j ≠ 97 → j ≠ 98 → j ≠ 600 → j ≠ 601 →
        (j < 610 ∨ 616 < j) → c'.nreg (sw j) = c.nreg (sw j)) := by
  set A := c.nreg ALLOC with hA
  have nA : ∀ j, sw j ≠ ALLOC := by grind
  -- 1. the constants
  obtain ⟨c₁, k₁, e₁, hk₁, hK₁, r₁, m₁, rr₁, rm₁, o₁⟩ := auto ksL_exec (P := P) c
  have q₁ : ∀ j, (j < 610 ∨ 616 < j) → c₁.nreg (sw j) = c.nreg (sw j) := by grind
  have A₁ : c₁.nreg ALLOC = A := by grind
  -- 2. the model descriptors
  obtain ⟨c₂, k₂, e₂, hk₂, zA, z30, z31, z0, zq, z6, zl, zlo, zr, zrr, zrm, zo⟩ :=
    auto mdBlk_exec (P := P) c₁ e₁.wb_right
  rw [A₁] at zA z30 z31 z0 zq z6 zl zlo
  rwd [q₁, m₁] at zq
  rwd [q₁, m₁] at zl
  rw [m₁] at zlo
  have q₂ : ∀ j, j < 10000 → j ≠ 30 → j ≠ 31 → j ≠ 96 → j ≠ 97 → j ≠ 98 →
      c₂.nreg (sw j) = c₁.nreg (sw j) := by grind
  have hK₂ : c₂.nreg K1 = 1 := by
    rwd [show K1 = sw 611 from rfl, q₂]; exact hK₁.2.1
  -- 3. the head of the table
  obtain ⟨c₃, k₃, e₃, hk₃, t98, tN3, tB3, tT3, tV3, tr, tm, trr, trm, tout⟩ :=
    auto tHead_exec (P := P) c₂ e₂.wb_right hK₂ (n := n)
  have q₃ : ∀ j, j < 10000 → j ≠ 98 → j ≠ 703 → j ≠ 704 → j ≠ 702 → j ≠ 600 → j ≠ 700 →
      j ≠ 701 → c₃.nreg (sw j) = c₂.nreg (sw j) := fun j hj h1 h2 h3 h4 h5 h6 h7 =>
    auto tr
  have A₃ : c₃.nreg ALLOC = A + 12 := by
    grind
  obtain ⟨c₄, k₄, e₄, hk₄, l1, l2, l3, l4, lm, lrm, lsw, lr, lrr, lo, lA⟩ :=
    auto tLoop_exec (P := P) c₃ e₃.wb_right
  -- 5. `TLR := tT`
  obtain ⟨c₅, k₅, e₅, hk₅, v5, r5, m5, rr5, rm5, o5⟩ := copy1_exec (P := P) c₄ e₄.wb_right TLR tT
  have q₅ : ∀ j, j < 700 → j ≠ 601 → c₅.nreg (sw j) = c₄.nreg (sw j) := fun j hj h =>
    auto r5
  have A₅ : c₅.nreg ALLOC = c₄.nreg ALLOC := auto r5
  have TB₅ : c₅.nreg TBR = A + 12 := by
    grind
  have mem5 : sameBelow (A + 12) c₅.nmem c₂.nmem := fun a ha => by
    rwd [m5, lm, tm]
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, ⟨fun r hr hra => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_,
    ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, ?_, fun j hj => ?_, TB₅, ?_, ?_, ?_,
    fun i hi => ?_, fun a ha => ?_, fun j hj h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  · -- registers outside the bands
    rw [r5 r (sw_band hr 601 (by omega)), lr r (hr) hra,
      tr r (sw_band hr 98 (by omega)) (sw_band hr 703 (by omega)) (sw_band hr 704 (by omega))
        (sw_band hr 702 (by omega)) (sw_band hr 600 (by omega)) (sw_band hr 700 (by omega))
        (sw_band hr 701 (by omega)),
      zr r hra (sw_band hr 30 (by omega)) (sw_band hr 31 (by omega)) (sw_band hr 96 (by omega))
        (sw_band hr 97 (by omega)) (sw_band hr 98 (by omega)),
      r₁ r ?_]
    unfold K0 K3 sw
    by_contra hc
    apply hr
    rw [auto band_sw]
    exact bSweep_mem
  · grind
  · grind
  · rwd [rm5, lrm, trm, zrm, rm₁]
  · grind
  · omega
  · omega
  · -- the constants
    grind [Consts]
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · omega
  · grind
  · omega
  · grind
  · grind
  · rwd [q₅ j hj h7, lsw j hj,
      q₃,
      q₂, q₁ j h8]
