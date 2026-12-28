module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvInit2

/-!
# The sweep (WP-D), stages 2–3: the initialisation, part 3 (the table of powers)

`tabS`: the table of powers `2 ^ j` for `j < L`, `L = ⌈log₂ (a₁ + a₂ + 1)⌉` (`aᵢ` the numbers of
arcs of the normal forms at `sw 3`, `sw 4`, read from their headers), at the allocator: base
`TBR = sw 600`, length `TLR = sw 601`; the allocator moves by `L`.  (The table of `OracleR.tbS`
uses registers outside the sweep and oracle bands.)
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

variable {P : Polygon} {W a b : ℕ}

def iX : ℕ := sw 712
def iN : ℕ := sw 713
def iP : ℕ := sw 714

attribute [grind =] iX iN iP

set_option hygiene false in
/-- Register arithmetic on the named registers of the table. -/
macro "swoInit3" : tactic => `(tactic| (simp (config := { failIfUnchanged := false }) only [iX, iN,
  iP, iA, iV, K1, ALLOC, TBR, TLR, sw] at *; omega))

/-- The head of the table: `TBR := ALLOC`, `TLR := 0`, `x := 1`, `N := a₁ + a₂ + 1`. -/
def tabHead : List Instr :=
  [.copyN TBR ALLOC, .constN TLR 0, .constN iX 1, .addN iA (sw 3) K1, .loadN iN iA,
    .addN iA (sw 4) K1, .loadN iV iA, .addN iN iN iV, .addN iN iN K1]

/-- The body: `T[TLR] := x`, `x := 2 x`, `TLR := TLR + 1`. -/
def tabBodyI : List Instr :=
  [.addN iP TBR TLR, .storeN iP iX, .addN iX iX iX, .addN TLR TLR K1]

/-- **The table of powers.** -/
def tabS : Stmt :=
  block tabHead ;; .whileLtN iX iN (block tabBodyI) ;; .instr (.addN ALLOC ALLOC TLR)

/-- **A loop with an exact count**: an invariant indexed by the number `j` of iterations done,
the test true exactly while `j < L`, a body of cost exactly `B`. -/
theorem while_exact {body : Stmt} (I : ℕ → Config → Prop)
    (L B : ℕ) (htest : ∀ j d, I j d → (d.nreg a < d.nreg b ↔ j < L))
    (hwb : ∀ j d, I j d → WordsBounded W d)
    (hbody : ∀ j d, I j d → j < L → ∃ d', Exec P W body d d' B ∧ I (j + 1) d') :
    ∀ j d, I j d → j ≤ L →
      ∃ d', Exec P W (.whileLtN a b body) d d' ((B + 2) * (L - j) + 2) ∧ I L d' := by
  intro j d hI hj
  induction hn : L - j generalizing j d with
  | zero =>
    have hjL : j = L := by omega
    subst hjL
    exact ⟨d, auto .whileLtN_false _ (hwb j d hI),
      hI⟩
  | succ n ih =>
    obtain ⟨d₁, e₁, hI₁⟩ := auto hbody j d
    obtain ⟨d', e', hI'⟩ := auto ih (j + 1) d₁
    refine ⟨d', (auto Exec.whileLtN_true _ e₁ e').cast (by ring), hI'⟩

set_option maxRecDepth 20000 in
theorem tabHead_val (m f : ℕ → ℕ) :
    regB m tabHead f TBR = f ALLOC ∧ regB m tabHead f TLR = 0 ∧ regB m tabHead f iX = 1 ∧
      (f K1 = 1 → regB m tabHead f iN = m (f (sw 3) + 1) + m (f (sw 4) + 1) + 1) ∧
      ∀ r, r ≠ TBR → r ≠ TLR → r ≠ iX → r ≠ iA → r ≠ iN → r ≠ iV → regB m tabHead f r = f r := by
  refine ⟨?_, ?_, ?_, fun h1 => ?_, fun r a b d e g i => ?_⟩
  all_goals simp only [tabHead, regB, regI, TBR, TLR, iX, iA, iN, iV, K1, ALLOC, sw,
    Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true]
  · grind
  · simp only [TBR, TLR, iX, iA, iN, iV, sw, Nat.reduceAdd] at a b d e g i
    simp only [upd_apply, ite_eq_right a, ite_eq_right b, ite_eq_right d, ite_eq_right e, ite_eq_right g, ite_eq_right i]

set_option maxRecDepth 20000 in
/-- **The table of powers**: base `A₀` (the allocator), length `L = ⌈log₂ (a₁ + a₂ + 1)⌉`. -/
theorem tabS_exec {c : Config} (hw : WordsBounded W c)
    (hK1 : c.nreg K1 = 1) (h3 : c.nreg (sw 3) + 1 ≤ W) (h4 : c.nreg (sw 4) + 1 ≤ W)
    (hroom : c.nreg ALLOC + 2 * (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1) + 4
      ≤ W) :
    runsEq P W tabS c (6 * Nat.clog 2 (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1) + 12) c',
      c'.nreg TBR = c.nreg ALLOC ∧
      c'.nreg TLR = Nat.clog 2 (c.nmem (c.nreg (sw 3) + 1) + c.nmem (c.nreg (sw 4) + 1) + 1) ∧
      c'.nreg ALLOC = c.nreg ALLOC + c'.nreg TLR ∧
      (∀ j, j < c'.nreg TLR → c'.nmem (c.nreg ALLOC + j) = 2 ^ j) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      keeps c' c [ALLOC, TBR, TLR, iX, iA, iN, iV, iP] ∧
      sameRest c' c := by
  set_a₁
  set A₀ := c.nreg ALLOC with hA₀
  set Lf := Nat.clog 2 (a₁ + a₂ + 1) with hLf
  have hLle : Lf ≤ a₁ + a₂ + 1 := by
    rwd [hLf, Nat.clog_le_iff_le_pow]
    exact (Nat.lt_two_pow_self).le
  -- the head
  obtain ⟨vB, vL, vX, vN, vo⟩ := tabHead_val c.nmem c.nreg
  have e₁ := exec_regB (P := P) tabHead hw (by
    simp only [tabHead, okW, okWI, regI, TBR, TLR, iX, iA, iN, iV, K1, ALLOC, sw, Nat.reduceAdd,
      upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true, true_and, and_true]
    grind)
  set c₁ := { c with nreg := regB c.nmem tabHead c.nreg } with hc₁
  have gA : c₁.nreg ALLOC = A₀ :=
    (by grind)
  have gB : c₁.nreg TBR = A₀ := vB
  have gN : c₁.nreg iN = a₁ + a₂ + 1 := vN hK1
  -- the loop
  let I : ℕ → Config → Prop := fun j d => WordsBounded W d ∧ d.nreg TLR = j ∧
    d.nreg iX = 2 ^ j ∧ (∀ t, t < j → d.nmem (A₀ + t) = 2 ^ t) ∧
    keeps d c₁ [iX, iP, TLR] ∧
    sameBelow A₀ d.nmem c₁.nmem ∧ d.rreg = c₁.rreg ∧ d.rmem = c₁.rmem ∧
    d.output = c₁.output
  have I₁ : I 0 c₁ := ⟨e₁.wb_right, vL, by omega,
    by omega, by omega, by omega, rfl, rfl, rfl⟩
  obtain ⟨c₂, e₂, w₂, hj⟩ :=
    auto while_exact (W := W) (b := iN) (body := block tabBodyI) I Lf 4
      (fun j d h => by
        rwd [h.2.2.1, (show ∀ j d, I j d → d.nreg iN = a₁ + a₂ + 1 by grind) j d h, hLf, Nat.lt_clog_iff_pow_lt])
      _
      (fun j d ⟨hwd, hj, hx, htab, hr, hm, rr, rm, o⟩ hjl => by
        have dB : d.nreg TBR = A₀ := by grind
        have ht : 2 ^ j < a₁ + a₂ + 1 := by
          rw [← auto Nat.lt_clog_iff_pow_lt]; omega
        have e₁ := auto Exec.addN (P := P) hwd iP TBR TLR
        have e₂ := Exec.storeN (P := P) e₁.wb_right iP iX
        have e₃ := auto Exec.addN (P := P) e₂.wb_right iX iX iX
        have e₄ := Exec.addN (P := P) e₃.wb_right TLR TLR K1 (by
          simp only
          rw [upd_other _ _ _ (by swoInit3), upd_other _ _ _ (by swoInit3), upd_other _ _ _ (by swoInit3),
            upd_other _ _ _ (by swoInit3), hj, show d.nreg K1 = 1 by grind]; omega)
        refine ⟨_, Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_cons e₃
          (Exec.block_cons e₄ (Exec.block_nil e₄.wb_right)))), e₄.wb_right, ?_, ?_,
          by grind, by grind, by grind, rr, rm, o⟩
        all_goals grind)
      0 c₁ I₁ (Nat.zero_le _)
  -- the end of the loop
  have g9 : c₂.nreg ALLOC = A₀ := by grind
  refine ⟨_, _, e₁ ;; e₂ ;; auto Exec.addN w₂ ALLOC ALLOC TLR, ?_, ?_, ?_, ?_, by grind⟩
  · simp only [tabHead, List.length_cons, List.length_nil]; omega
  all_goals grind
