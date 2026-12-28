module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SpecPhases
public import Chazelle.Programs.Tactics

/-!
# WP-L: the setup phase

Proves `Chazelle.Core.setupSpec : SetupSpec`.  The program `Setup.prog`

1. reads `n` and computes the top grade `p = ⌈log₂ (n - 1)⌉` by doubling (`addN r r r`; the
   machine never multiplies): `q := 0; w := 1; while w < n - 1 do (w := w + w; q := q + 1)`;
2. writes the header `n, p` of the setup record at the allocator `S`;
3. writes the tables `2^i` (at `S + 2 + i`) and `⌈i/5⌉` (at `S + p + 4 + i`) for `i ≤ p + 1`,
   bumping the allocator by two per entry; `⌈i/5⌉` is tabulated incrementally with the
   counter `t = 5 ⌈i/5⌉ - i ∈ [0, 4]`;
4. puts the handle `S` in `coreReg 0`.

The allocator ends at `S + 2 p + 6`, the end of the record.  Cost `≤ 17 p + 51 ≤ 64 (n + 1)`.

Register map (scratch band `bSetup = 2`): `20000` `n`, `20001` the constant `1`, `20002` `n - 1`,
`20003` the power `2^i`, `20004` `p`, `20005` the loop index `i`, `20006` the bound `p + 2`,
`20007` `⌈i/5⌉`, `20008` the counter `t`, `20009` the constant `5`, `20010` / `20011` the table
pointers, `20012` the record base `S`, `20013` the constant `2`.  Band `23`: `coreReg 0 = 230000`.
Band `0`: the allocator `9999`.
-/

namespace Chazelle.Core

namespace Setup

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## A loop rule with an accumulated quantity -/

variable {P : Polygon} {W a b n S : ℕ} {c c0 c' : Config}

/-- `whileLtN` with a bounded body cost `B`, a strictly decreasing measure `μ`, and a quantity
`Ψ` growing by at most the cost of each iteration: the whole loop lets `Ψ` grow by at most its
cost. -/
theorem whileLtN_acc {body : Stmt} (I : Config → Prop)
    (μ : Config → ℕ) (B : ℕ) (Ψ : Config → ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ k ≤ B ∧ μ c' < μ c ∧ Ψ c' ≤ Ψ c + k)
 (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      k ≤ (B + 2) * μ c + 2 ∧ Ψ c' ≤ Ψ c + k := by
  induction hn : μ c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases_ht
    · obtain ⟨c₁, k₁, hb, hI₁, hk₁⟩ := hbody c hc ht
      obtain ⟨c', k₂, hl, hI', ht', hk₂⟩ := auto ih (μ c₁) _ hI₁ rfl
      refine ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, hI', ht', ?_, by omega⟩
      have : (B + 2) * (μ c₁ + 1) ≤ (B + 2) * n := auto Nat.mul_le_mul_left
      grind
    · exact ⟨c, 2, .whileLtN_false ht (hI c hc), hc, ht, by grind⟩

/-! ## Arithmetic -/

/-- `⌈i/5⌉ = (i + 4) / 5`. -/
theorem ceilBeta_eq (i : ℕ) : Cost.ceilBeta i = (i + 4) / 5 := by
  unfold Cost.ceilBeta
  rw [Cost.beta_eq]
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h' : i ≤ 5 * (((i + 4) / 5 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  · rcases Nat.eq_zero_or_pos ((i + 4) / 5) with h0 | hpos
    · omega
    · have hlt : (i + 4) / 5 - 1 < ⌈(1 / 5 : ℝ) * i⌉₊ := by
        rw [Nat.lt_ceil]
        have h' : ((5 * ((i + 4) / 5 - 1) : ℕ) : ℝ) < i := by exact_mod_cast (by omega)
        grind
      omega

section
variable (hn : 1 ≤ n)
include hn

/-- `2^p ≤ 2 n` for the top grade `p` (`n ≥ 1`). -/
theorem pow_topGrade_le : 2 ^ topGrade n ≤ 2 * n := by
  unfold topGrade
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (n - 1)) with h0 | hpos
  · grind
  · have hlt : 2 ^ (Nat.clog 2 (n - 1) - 1) < n - 1 :=
      auto (Nat.lt_clog_iff_pow_lt (by norm_num)).mp
    have : 2 ^ Nat.clog 2 (n - 1) = 2 * 2 ^ (Nat.clog 2 (n - 1) - 1) := by
      rw [← pow_succ']; grind
    omega

/-- `p < 2 n` for the top grade `p` (`n ≥ 1`). -/
theorem topGrade_lt : topGrade n < 2 * n :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (pow_topGrade_le hn)

end

/-! ## The program -/

/-- Constants and the start of the doubling loop. -/
def initS : Stmt :=
  block [.inputSize 20000, .constN 20001 1, .constN 20009 5, .constN 20013 2,
    .subN 20002 20000 20001, .constN 20003 1, .constN 20004 0]

/-- The doubling loop: afterwards `20004` holds `p` and `20003` holds `2^p`. -/
def loopA : Stmt :=
  .whileLtN 20003 20002 (block [.addN 20003 20003 20003, .addN 20004 20004 20001])

/-- The header `n, p` at `S = ALLOC`, the allocator bumped by two, the table pointers and the
loop registers initialised. -/
def headerS : Stmt :=
  block [.copyN 20012 9999, .storeN 20012 20000, .addN 20010 20012 20001, .storeN 20010 20004,
    .addN 9999 9999 20013, .addN 20010 20010 20001, .addN 20011 20010 20004,
    .addN 20011 20011 20013, .constN 20003 1, .constN 20005 0, .constN 20007 0,
    .constN 20008 0, .addN 20006 20004 20013]

/-- One table entry: store `2^i` and `⌈i/5⌉`, advance. -/
def bodyB : Stmt :=
  block [.storeN 20010 20003, .storeN 20011 20007, .addN 20003 20003 20003,
      .addN 20010 20010 20001, .addN 20011 20011 20001, .addN 9999 9999 20013,
      .addN 20005 20005 20001] ;;
    .ifLtN 20008 20001 (block [.addN 20007 20007 20001, .addN 20008 20008 20009]) .skip ;;
      block [.subN 20008 20008 20001]

/-- The table loop, `i = 0 … p + 1`. -/
def loopB : Stmt := .whileLtN 20005 20006 bodyB

/-- The handle into `coreReg 0`. -/
def finS : Stmt := block [.copyN 230000 20012]

/-- **The setup program.** -/
def prog : Stmt := initS ;; loopA ;; headerS ;; loopB ;; finS

/-! ## Invariants -/

/-- The setup frame relative to the entry configuration `c0`: registers outside band `2`,
`coreReg 0` and the allocator, the real files, the output and the memory below the entry
allocator are unchanged. -/
def SFr (c0 c : Config) : Prop :=
  (agreesOn r c c0, (r < 20000 ∨ 30000 ≤ r) → r ≠ 9999 → r ≠ 230000) ∧
    c.rreg = c0.rreg ∧ c.rmem = c0.rmem ∧ c.output = c0.output ∧
    ∀ a, a < c0.nreg 9999 → c.nmem a = c0.nmem a

/-- The invariant of the doubling loop. -/
def InvA (W n : ℕ) (c0 c : Config) : Prop :=
  WordsBounded W c ∧ SFr c0 c ∧ c.nreg 9999 = c0.nreg 9999 ∧ c.nmem = c0.nmem ∧
    c.nreg 20000 = n ∧ c.nreg 20001 = 1 ∧ c.nreg 20002 = n - 1 ∧ c.nreg 20009 = 5 ∧
    c.nreg 20013 = 2 ∧ c.nreg 20003 = 2 ^ c.nreg 20004 ∧ c.nreg 20004 ≤ topGrade n

/-- The invariant of the table loop (record base `S`). -/
def InvB (W n S : ℕ) (c0 c : Config) : Prop :=
  WordsBounded W c ∧ SFr c0 c ∧ S = c0.nreg 9999 ∧
    c.nreg 20000 = n ∧ c.nreg 20001 = 1 ∧ c.nreg 20009 = 5 ∧ c.nreg 20013 = 2 ∧
    c.nreg 20004 = topGrade n ∧ c.nreg 20012 = S ∧ c.nreg 20006 = topGrade n + 2 ∧
    c.nreg 20005 ≤ topGrade n + 2 ∧ c.nreg 20003 = 2 ^ c.nreg 20005 ∧
    c.nreg 20010 = S + 2 + c.nreg 20005 ∧ c.nreg 20011 = S + topGrade n + 4 + c.nreg 20005 ∧
    c.nreg 20007 = (c.nreg 20005 + 4) / 5 ∧
    c.nreg 20008 + c.nreg 20005 = 5 * ((c.nreg 20005 + 4) / 5) ∧
    c.nreg 9999 = S + 2 + 2 * c.nreg 20005 ∧
    c.nmem S = n ∧ c.nmem (S + 1) = topGrade n ∧
    ∀ j, j < c.nreg 20005 →
      c.nmem (S + 2 + j) = 2 ^ j ∧ c.nmem (S + topGrade n + 4 + j) = (j + 4) / 5

/-! ## The pieces -/

/-- The initial block. -/
theorem initS_spec (c : Config) (hc : WordsBounded W c) (hW : P.n + 5 ≤ W) :
    runsEq P W initS c 7 c', InvA W P.n c c' ∧ c'.nreg 20004 = 0 := by
  exec_block
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨rfl, ⟨‹_›, ⟨fun r hr h1 h2 => ?_, rfl, rfl, rfl, by grind⟩, rfl, rfl,
      by config_simp, by config_simp, by config_simp, by config_simp, by config_simp,
      by grind⟩, by config_simp⟩
    simp_disch


/-- The doubling loop computes the top grade. -/
theorem loopA_spec (c0 c : Config) (hI : InvA W P.n c0 c)
    (hq0 : c.nreg 20004 = 0) (hn : 1 ≤ P.n) (hW : 2 * P.n ≤ W) :
    runs P W loopA c (4 * topGrade P.n + 2) c', InvA W P.n c0 c' ∧
      c'.nreg 20004 = topGrade P.n := by
  obtain ⟨c', k, he, hI', ht⟩ := Exec.whileLtN_bounded (P := P) (a := 20003) (b := 20002)
    (body := block [.addN 20003 20003 20003, .addN 20004 20004 20001]) (InvA W P.n c0)
    (fun c => topGrade P.n - c.nreg 20004) 2 (fun c h => h.1) (fun c h htest => by
      obtain ⟨hw⟩ := h
      have hlt : c.nreg 20004 < topGrade P.n := by
        unfold topGrade
        rw [auto Nat.lt_clog_iff_pow_lt]
        omega
      have hq : c.nreg 20004 < 2 ^ c.nreg 20004 := Nat.lt_two_pow_self
      exec_block
      all_goals grind [SFr, InvA]) hI
  refine ⟨c', k, he, by omega, hI', ?_⟩
  obtain ⟨-, -, -, -, -, -, h2, -, -, h3, h4⟩ := hI'
  refine le_antisymm h4 ?_
  apply Nat.clog_le_of_le_pow
  omega


/-- The header block starts the table loop. -/
theorem headerS_spec (c0 c : Config) (hI : InvA W P.n c0 c)
    (hp : c.nreg 20004 = topGrade P.n) (hW : c0.nreg 9999 + 2 * topGrade P.n + 6 ≤ W) :
    runsEq P W headerS c 13 c', InvB W P.n (c0.nreg 9999) c0 c' ∧
      c'.nreg 20005 = 0 := by
  obtain ⟨hw, ⟨hr, hrr, hrm, ho, hmem⟩, hA, -, h0, h1, -, h9, h13, -⟩ := hI
  exec_block
  · grind
  · grind
  · grind
  · grind
  · grind
  · omega
  · omega
  · omega
  · omega
  · config_simp; omega
  · refine ⟨rfl, ⟨‹_›, ⟨fun r hr' h1' h2' => ?_, hrr, hrm, ho, by grind⟩, rfl,
      by config_simp; omega, by config_simp; omega, by config_simp; omega,
      by config_simp; omega, by config_simp; omega, by config_simp; omega,
      by grind, by grind, by grind,
      by grind, by grind,
      by config_simp, by config_simp, by grind,
      ?_, ?_, by grind⟩, by config_simp⟩
    · simp (disch := omega) only [Machine.upd_other]; grind
    all_goals grind


/-- An `if` with a false condition. -/
theorem iteF {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by grind

/-- The table-loop invariant after one iteration, from the effect of the body. -/
theorem bodyB_post (hI : InvB W n S c0 c)
    (hw' : WordsBounded W c')
    (hreg : keeps c' c [20003, 20010, 20011, 9999, 20005, 20007, 20008])
    (hrr : c'.rreg = c.rreg) (hrm : c'.rmem = c.rmem) (ho : c'.output = c.output)
    (hmem : c'.nmem = upd (upd c.nmem (c.nreg 20010) (c.nreg 20003)) (c.nreg 20011) (c.nreg 20007))
    (hlt : c.nreg 20005 < topGrade n + 2)
    (h3 : c'.nreg 20003 = c.nreg 20003 + c.nreg 20003)
    (h10 : c'.nreg 20010 = c.nreg 20010 + 1) (h11 : c'.nreg 20011 = c.nreg 20011 + 1)
    (hA : c'.nreg 9999 = c.nreg 9999 + 2) (h5 : c'.nreg 20005 = c.nreg 20005 + 1)
    (h7 : c'.nreg 20007 = (c.nreg 20005 + 5) / 5)
    (h8 : c'.nreg 20008 + c.nreg 20005 + 1 = 5 * ((c.nreg 20005 + 5) / 5)) :
    InvB W n S c0 c' := by
  obtain ⟨hw, ⟨hr, hrr0, hrm0, ho0, hmem0⟩, hS, g0, g1, g9, g13, g4, g12, g6, gi, g3, g10, g11,
    g7, g8⟩ := hI
  have hmem' : ∀ a, c'.nmem a = if a = S + topGrade n + 4 + c.nreg 20005 then (c.nreg 20005 + 4) / 5
      else if a = S + 2 + c.nreg 20005 then 2 ^ c.nreg 20005 else c.nmem a := by
    intro a
    rw [hmem, Machine.upd_apply, Machine.upd_apply, g11, g10, g7, g3]
  refine ⟨hw', ⟨by grind, hrr.trans hrr0, hrm.trans hrm0, ho.trans ho0,
    by grind⟩, hS, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by omega, by grind, by omega, by omega, ?_, ?_, ?_, ?_⟩
  all_goals grind


/-- One iteration of the table loop. -/
theorem bodyB_spec (c0 c : Config) (hI : InvB W P.n S c0 c)
    (ht : c.nreg 20005 < c.nreg 20006) (hn : 1 ≤ P.n) (hW : S + 8 * P.n + 9 ≤ W) :
    ∃ c' k, Exec P W bodyB c c' k ∧ InvB W P.n S c0 c' ∧ k ≤ 11 ∧
      topGrade P.n + 2 - c'.nreg 20005 < topGrade P.n + 2 - c.nreg 20005 ∧
      c'.nreg 9999 ≤ c.nreg 9999 + k := by
  have hI0 := hI
  obtain ⟨hw, -, -, -, g1, g9, g13, -, g12, g6, gi, g3, g10, g11, g7, g8, gA, -⟩ := hI
  have hp2 := pow_topGrade_le hn
  have hpl := topGrade_lt hn
  have hpow : 2 ^ (c.nreg 20005 + 1) ≤ 2 ^ (topGrade P.n + 2) :=
    auto Nat.pow_le_pow_right
  refine spec_seq ?_
  exec_block
  · grind
  · grind
  · grind
  · grind
  · grind
  · by_cases hT : c.nreg 20008 < 1
    · refine spec_seq ?_
      refine_spec_ifLtN_true_3
      all_goals grind [bodyB_post]
    · refine spec_seq ?_
      refine spec_ifLtN_false (by grind) ?_
      refine spec_skip ‹_› ?_
      exec_block
      grind [bodyB_post]


/-- The table loop writes both tables. -/
theorem loopB_spec (c0 c : Config) (hI : InvB W P.n S c0 c)
    (hi : c.nreg 20005 = 0) (hn : 1 ≤ P.n) (hW : S + 8 * P.n + 9 ≤ W) :
    ∃ c' k, Exec P W loopB c c' k ∧ k ≤ 13 * (topGrade P.n + 2) + 2 ∧ InvB W P.n S c0 c' ∧
      c'.nreg 20005 = topGrade P.n + 2 ∧ c'.nreg 9999 ≤ c.nreg 9999 + k := by
  obtain ⟨c', k, he, hI', ht, hk, hΨ⟩ := whileLtN_acc (InvB W P.n S c0) (fun c => topGrade P.n + 2 - c.nreg 20005) 11
    (fun c => c.nreg 9999) (fun c h => h.1)
    (fun c h htest => auto bodyB_spec c0 c) hI
  refine ⟨c', k, he, by omega, hI', ?_, hΨ⟩
  grind [InvB]

/-! ## The specification -/

/-- **WP-L: the setup phase meets `SetupSpec`** with the program `Setup.prog` and the constant
`κ = 64`. -/
theorem prog_meets : SetupSpec := by
  refine ⟨prog, 64, ?_⟩
  intro P W c hw ⟨hge, _hn3⟩ hroom
  have hn := hge.1.1
  have hc0 : coreReg 0 = 230000 := rfl
  rw [show ALLOC = 9999 from rfl] at hroom
  have hpl := topGrade_lt (by omega : 1 ≤ P.n)
  obtain ⟨c1, k1, e1, hk1, hI1, hq1⟩ := initS_spec c hw (by nlinarith)
  obtain ⟨c2, k2, e2, hk2, hI2, hq2⟩ := auto loopA_spec c c1 hI1 hq1 _ (by nlinarith)
  obtain ⟨c3, k3, e3, hk3, hI3, hi3⟩ := headerS_spec c c2 hI2 hq2 (by nlinarith)
  have hA3 : c3.nreg 9999 = c.nreg 9999 + 2 := by
    have := hI3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  obtain ⟨c4, k4, e4, hk4, hI4, hi4⟩ := auto loopB_spec c c3 hI3 hi3 _ (by nlinarith)
  obtain ⟨hw4, ⟨hr⟩, -, -, -, -, -, -, g12, -, -, -, -, -, -, -, gA⟩ := hI4
  have e5c := Exec.copyN (P := P) hw4 230000 20012
  have e5 : Exec P W finS c4 { c4 with nreg := upd c4.nreg 230000 (c4.nreg 20012) } 1 :=
    Exec.block_cons e5c (Exec.block_nil e5c.wb_right)
  refine ⟨_, k1 + (k2 + (k3 + (k4 + 1))), e1.seq (e2.seq (e3.seq (e4.seq e5))), by nlinarith,
    ?_, ?_⟩
  all_goals grind [Robust, SetupAt, ceilBeta_eq]


end

end Setup

public section

/-- **WP-L (proved)**: the setup phase (`Setup.prog`, constant `κ = 64`). -/
theorem setupSpec : SetupSpec := Setup.prog_meets
