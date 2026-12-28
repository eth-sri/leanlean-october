module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTOrient
public import Chazelle.Core.BruteRam3

/-!
# Down-phase transition (D2), RAM part 2: the inner-side shift `c₀`

`c0S` runs the set-up of the brute-force procedure (`Brute.setupS`) on the top chain
(`s = 0`, `m = n - 1`), which computes its top index and the tour start `S = sideS sideBeta`
(register `180015`), then `c0Calc` computes, from `S`, `2m` and the `LeftInside` bit (register
`190001`), the shift `c₀ = c0 C li` (register `190014`, `i0F`, `i0F_eq`), `c₀ + m` (`190015`),
the index of interior walk vertex `0` (`190016`) and `m` (`190010`) (`c0S_exec`).
-/

namespace Chazelle.Core.DrvT

open Machine Machine.Stmt Programs BuildRam

@[expose] public section

/-! ## The arithmetic -/

variable {li : Bool}

/-- The tour index `i0` from the tour start `S`: `sA = S mod 2m`, then
`(2m - sA) mod 2m` (if `LeftInside`) or `(3m - sA) mod 2m`. -/
def i0F (li : Bool) (m tS : ℕ) : ℕ :=
  if li then (if 0 < (if tS < 2 * m then tS else 0) then 2 * m - (if tS < 2 * m then tS else 0)
    else 0)
  else (if m < (if tS < 2 * m then tS else 0) then 2 * m + m - (if tS < 2 * m then tS else 0)
    else m - (if tS < 2 * m then tS else 0))

theorem sideS_le_two_m (C : Chain) (β : Bool) : C.sideS β ≤ 2 * C.m := by
  grind [Chain.topIdx, Chain.sideS]

/-- **The formula is `i0`.** -/
theorem i0F_eq (C : Chain) (li : Bool) : i0F li C.m (C.sideS C.sideBeta) = i0 C li := by
  have hm := C.one_le
  have hS := sideS_le_two_m C C.sideBeta
  have hsA : TourA.sA C C.sideBeta = if C.sideS C.sideBeta < 2 * C.m then C.sideS C.sideBeta
      else 0 := by
    rw [sA_eq]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show C.sideS C.sideBeta = 2 * C.m by omega, Nat.mod_self]
  rw [i0_eq]
  unfold i0F
  rw [← hsA]
  cases li
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs with h
    · rw [auto Nat.mod_eq_of_lt]; omega
    · rwd [show 3 * C.m - TourA.sA C C.sideBeta = (C.m - TourA.sA C C.sideBeta) + 2 * C.m by
        omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
  · simp only [ite_true]
    split_ifs with h
    · rwd [Nat.mod_eq_of_lt]
    · rw [show TourA.sA C C.sideBeta = 0 by omega, Nat.sub_zero, Nat.mod_self]

/-! ## The program -/

/-- `s := 0`, `m := n - 1`. -/
def c0Pre : Stmt :=
  block [.constN 180000 0, .inputSize 190002, .constN 190017 1, .subN 180001 190002 190017]

/-- The shift from the tour start. -/
def c0Calc : Stmt :=
  block [.constN 190005 0, .constN 190006 6, .constN 190012 0, .copyN 190010 180001] ;;
  .ifLtN 180015 180012 (.instr (.copyN 190012 180015)) .skip ;;
  .ifLtN 190005 190001
      (.instr (.constN 190013 0) ;;
        .ifLtN 190005 190012 (.instr (.subN 190013 180012 190012)) .skip)
      (.ifLtN 180001 190012 (block [.addN 190007 180012 180001, .subN 190013 190007 190012])
        (.instr (.subN 190013 180001 190012))) ;;
  block [.addN 190014 190013 190006, .addN 190015 190014 180001] ;;
    .ifLtN 190005 190001 (.instr (.constN 190016 0)) (.instr (.copyN 190016 180001))

/-- **The shift of the top chain.** -/
def c0S : Stmt := c0Pre ;; Brute.setupS ;; c0Calc

/-- The registers of `c0Calc`. -/
def Bcalc (r : ℕ) : Bool := decide (190005 ≤ r ∧ r ≤ 190016)

attribute [grind =] Bcalc

theorem wrM_c0Calc : wrM Bcalc c0Calc = true := by decide

/-- The registers of `c0S`. -/
def Bc0 (r : ℕ) : Bool := Brute.Bm r || B19 r

/-- The registers of `c0Pre`. -/
def Bpre (r : ℕ) : Bool := decide (r = 180000 ∨ r = 180001 ∨ r = 190002 ∨ r = 190017)

attribute [grind =] Bc0 Bpre

theorem wrM_c0Pre' : wrM Bpre c0Pre = true := by decide

section exec

variable {P : Polygon} {W : ℕ}

theorem c0Calc_exec (c : Config) (hw : WordsBounded W c) {m tS : ℕ}
    (h01 : c.nreg 180001 = m) (h12 : c.nreg 180012 = 2 * m) (h15 : c.nreg 180015 = tS)
    (hb : c.nreg 190001 = if li then 1 else 0) (_htS : tS ≤ 2 * m) (hW : 3 * m + 6 ≤ W) :
    runs P W c0Calc c 20 c', c'.nreg 190010 = m ∧
      c'.nreg 190014 = i0F li m tS + 6 ∧ c'.nreg 190015 = i0F li m tS + 6 + m ∧
      c'.nreg 190016 = (if li then 0 else m) ∧ FrameM Bcalc c c' ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, h3, h4, hm⟩ : runs P W c0Calc c 20 c',
    c'.nreg 190010 = m ∧ c'.nreg 190014 = i0F li m tS + 6 ∧
      c'.nreg 190015 = i0F li m tS + 6 + m ∧ c'.nreg 190016 = (if li then 0 else m) ∧
      c'.nmem = c.nmem := by
    refine spec_seq ?_
    exec_block
    · omega
    · omega
    · omega
    -- `sA`
    refine spec_seq ?_
    set sA := if tS < 2 * m then tS else 0 with hsA
    obtain ⟨c₁, k₁, e₁, hk₁⟩ : ∃ c₁ k₁, Exec P W
        (.ifLtN 180015 180012 (.instr (.copyN 190012 180015)) .skip)
        { pc := c.pc, nreg := upd (upd (upd (upd c.nreg 190005 0) 190006 6) 190012 0) 190010
            (c.nreg 180001), rreg := c.rreg, nmem := c.nmem, rmem := c.rmem,
            output := c.output } c₁ k₁ ∧ k₁ ≤ 2 ∧ c₁.nreg 190012 = sA ∧
        (∀ r, r ≠ 190012 → c₁.nreg r = (upd (upd (upd (upd c.nreg 190005 0) 190006 6) 190012 0)
          190010 (c.nreg 180001)) r) ∧ c₁.nmem = c.nmem := by
      by_cases h : tS < 2 * m
      · refine spec_ifLtN_true (by grind) ?_
        refine spec_instr (Exec.copyN ‹WordsBounded _ _› _ _) fun _ => ?_
        grind
      · refine spec_ifLtN_false (by grind) ?_
        refine spec_skip ‹WordsBounded _ _› ?_
        grind
    refine ⟨c₁, k₁, e₁, ?_⟩
    have w₁ := e₁.wb_right
    have v05 : c₁.nreg 190005 = 0 := by grind
    have v10 : c₁.nreg 190010 = m := by grind
    have v01 : c₁.nreg 180001 = m := by grind
    have vb : c₁.nreg 190001 = if li then 1 else 0 := by
      grind
    -- `i0`
    refine spec_seq ?_
    obtain ⟨c₂, k₂, e₂, hk₂⟩ : ∃ c₂ k₂, Exec P W
        (.ifLtN 190005 190001
          (.instr (.constN 190013 0) ;;
            .ifLtN 190005 190012 (.instr (.subN 190013 180012 190012)) .skip)
          (.ifLtN 180001 190012 (block [.addN 190007 180012 180001, .subN 190013 190007 190012])
            (.instr (.subN 190013 180001 190012)))) c₁ c₂ k₂ ∧ k₂ ≤ 8 ∧
        c₂.nreg 190013 = i0F li m tS ∧
        keeps c₂ c₁ [190013, 190007] ∧ c₂.nmem = c₁.nmem := by
      cases li
      · -- not `LeftInside`
        refine spec_ifLtN_false (by grind) ?_
        by_cases h : m < sA
        · refine_spec_ifLtN_true
          all_goals grind [i0F]
        · refine spec_ifLtN_false (by omega) ?_
          refine spec_instr (Exec.subN ‹WordsBounded _ _› _ _ _) fun _ => ?_
          grind [i0F]
      · -- `LeftInside`
        refine spec_ifLtN_true (by grind) ?_
        refine spec_seq ?_
        refine_spec_instr
        by_cases h : 0 < sA
        · refine spec_ifLtN_true (by grind) ?_
          refine spec_instr (Exec.subN ‹WordsBounded _ _› _ _ _) fun _ => ?_
          grind [i0F]
        · refine spec_ifLtN_false (by grind) ?_
          refine spec_skip ‹WordsBounded _ _› ?_
          grind [i0F]
    refine ⟨c₂, k₂, e₂, ?_⟩
    have w₂ := e₂.wb_right
    have hi0 : i0F li m tS ≤ 2 * m := by
      grind [i0F]
    refine spec_seq ?_
    exec_block
    · grind
    · grind
    have w₃ := ‹WordsBounded W _›
    cases li
    · refine spec_ifLtN_false (by grind) ?_
      refine spec_instr (Exec.copyN ‹WordsBounded _ _› _ _) fun _ => ?_
      grind
    · refine spec_ifLtN_true (by grind) ?_
      refine_spec_instr
      grind
  exact ⟨c', k, e, hk, h1, h2, h3, h4, exec_frameM e wrM_c0Calc, hm⟩

theorem c0Pre_exec (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c) :
    runsEq P W c0Pre c 4 c', c'.nreg 180000 = 0 ∧ c'.nreg 180001 = P.n - 1 ∧
      FrameM Bpre c c' ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, h1, h2, hm⟩ : runsEq P W c0Pre c 4 c',
    c'.nreg 180000 = 0 ∧ c'.nreg 180001 = P.n - 1 ∧ c'.nmem = c.nmem := by
    exec_block
    all_goals grind
  exact ⟨c', k, e, hk, h1, h2, exec_frameM e wrM_c0Pre', hm⟩

/-- **The inner-side shift of the top chain.** -/
theorem c0S_exec (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) {C : Chain} (hC : TopChain P C)
 (c : Config) (hw : WordsBounded W c) (hb : c.nreg 190001 = if li then 1 else 0)
    (hroom : c.nreg ALLOC + 2 * P.n + 10 ≤ W) :
    runs P W c0S c (260 * P.n + 1950) c',
      c'.nreg 190010 = C.m ∧ c'.nreg 190014 = c0 C li ∧ c'.nreg 190015 = c0 C li + C.m ∧
      c'.nreg 190016 = idxI li P.n 0 ∧ c'.nreg 190001 = (if li then 1 else 0) ∧
      FrameM Bc0 c c' ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain ⟨hCP, hCs⟩ := hC
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto c0Pre_exec (P := P) _ c hw
  obtain ⟨c₂, k₂, e₂, hk₂, -, hCtx, -, hlow, -, -, R₂⟩ :=
    auto Brute.setup_exec hG _
      _ hCP _ c₁ e₁.wb_right
  obtain ⟨-, x01, -, -, -, x12, -, x15, -⟩ := hCtx
  obtain ⟨c₃, k₃, e₃, hk₃, v10, v14⟩ := auto c0Calc_exec (P := P) c₂ e₂.wb_right (tS := C.sideS C.sideBeta) (li := li) x01 x12 x15 _
    (sideS_le_two_m C C.sideBeta)
  have hi0 := i0F_eq C li
  refine ⟨c₃, k₁ + (k₂ + k₃), e₁ ;; e₂ ;; e₃, by omega, v10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals grind [idxI, c0]
