module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase18

/-!
# WP-J up phase, part 19: the execution of one grade

`gradeB_exec`: from `GradeInv` at grade `g ≤ p` to `GradeInv` at grade `g + 1` (the new grade
record `h'` with the row `R'` of grade `g`).  The package contracts are bundled as `BruteM`,
`L41M`, `GranM`.
-/

namespace Chazelle.Core.Up

open Machine Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {κB κL g h hp R S D : ℕ}

/-- The contract of the brute-force procedure (`BruteSpec`). -/
def BruteM (sB : Stmt) (κB : ℕ) : Prop := BruteOn sB κB

/-- The contract of Lemma 4.1 (`Lemma41Spec O`). -/
def L41M (O : OracleIface) (sL : Stmt) (κL : ℕ) : Prop := Lemma41On O sL κL

/-- The contract of the granularity enforcement (`GranularizeSpec`). -/
def GranM (sG : Stmt) (κG : ℕ → ℕ) : Prop := GranularizeOn sG κG

section proofs

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "rw_auto_4" : tactic => `(tactic| (
    rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; omega))

set_option maxHeartbeats 64000000 in
/-- **One grade.** -/
theorem gradeB_exec {sB sL sG : Stmt} {κG : ℕ → ℕ} (hB : BruteM sB κB)
    (hL : L41M O sL κL) (hGr : GranM sG κG) (hV : O.Valid) (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config} (hw : WordsBounded W c)
 (hI : GradeInv O P c g h hp R S D) (hg : g ≤ topGrade P.n)
    (hW : c.nreg ALLOC + gradeC κB κL κG O.κ P.n g + stepB κB κL κG O.κ g + 8 ≤ W)
    (hWγ : gradeGran (g + 1) + g + 3 ≤ W) :
    ∃ c' k h' R', Exec P W (gradeB sB sL sG O.prep) c c' k ∧
      k ≤ gradeC κB κL κG O.κ P.n g ∧ WordsBounded W c' ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧
      GradeInv O P c' (g + 1) h' hp R' S D ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, GK r) ∧
      (∀ r, OutB (bandOf r) → c'.rreg r = c.rreg r) := by
  have_hAl
  have hW128 : 128 * P.n + 8 ≤ W := by grind
  obtain ⟨hu, i00, i02, i03, i06, i09, i15, i16, i35, i36, hM⟩ := hI
  obtain ⟨A, hA⟩ : ∃ A, c.nreg ALLOC = A := by grind
  rw [hA] at hM hW
  obtain ⟨hT0, hmh0, hR0, hS0, hD0⟩ := hM.holds
  obtain ⟨-, hSet, hHalf, -, -, ⟨hh4, hSA, hDA⟩, hTA, -⟩ := hT0
  rw [hS0] at hSet hSA
  rw [hD0] at hHalf hDA
  rw [hmh0] at hTA
  have h2g := two_pow_le_of_le_top hn hg
  set cnt := gradeCount P.n g with hcnt
  set K := stepB κB κL κG O.κ g with hK
  have hcntn : cnt ≤ P.n := by
    rw [hcnt]; unfold gradeCount; have := Nat.div_le_self (P.n - 2) (2 ^ g); omega
  unfold gradeC at hW
  rw [← hcnt, ← hK] at hW
  clear_value K
  -- the chains
  have hb1 : A + (cnt + 1) * (K + 8) ≤ W := by
    grind
  obtain ⟨c1, k1, e1, hk1, hw1, a11, a12, hu1, hM1, m1, r1, o1, f1, ff1⟩ :=
    auto chainsL_exec hB hL hGr hV hG hWh hn hw hu hA i15 i16 rfl i35 i36 h2g (robust_of hM le_rfl fun m h' => ⟨h'.1, h'.2.1, h'.2.2.1, trivial⟩)
  have g1 : agreesOn r c1 c, GK r := fun r hr => by
    obtain ⟨k⟩ := hr.kept; grind
  have u1 : agreesOn r c1 c, URegR r := fun r hr =>
    auto f1 r hr.kept
  obtain ⟨A1, hA1⟩ : ∃ A1, c1.nreg ALLOC = A1 := by grind
  rw [hA1] at a11 a12 hM1
  have hk1' : k1 ≤ cnt * (K + 2) + 2 := by grind
  have hKc := Nat.mul_le_mul_left cnt (show K + 2 ≤ K + 19 by omega)
  have hc19 : cnt * (K + 19) = cnt * (K + 2) + 17 * cnt := by ring
  -- the row
  obtain ⟨c2, k2, e2, hk2, hw2, A2e, a22, j44, hE2, m2, fr2, hrr2, hrm2⟩ :=
    auto rowS_exec hw1 hA1 hu1.r08 rfl hu1.r20 hu1.r21 hu1.r22
      hu1.r29 (robust_of hM1 le_rfl fun m h' => h'.2.2.2)
  have u2 : agreesOn r c2 c1, URegR r := fun r hr =>
    auto fr2 r
  have hmc2 : sameBelow A c2.nmem c.nmem := by grind
  have U2 : agreesOn r c2 c, URegR r := by grind
  -- the header
  obtain ⟨c3, k3, e3, hk3, hw3, A3e, j51, j52, j56, j57, j50, w0, w1, w2, w3, m3, fr3, hrr3,
      hrm3⟩ :=
    auto recA_exec (P := P) (g := g) hw2 A2e ((auto U2 170005).trans hu.r05)
      ((auto U2 170007).trans hu.r07)
      ((auto U2 170020).trans hu.r20)
      ((auto U2 170021).trans hu.r21)
      ((auto U2 170022).trans hu.r22)
      ((auto U2 170025).trans hu.r25)
  have u3 : agreesOn r c3 c2, URegR r := fun r hr =>
    auto fr3 r
  have hT : c2.nmem (h + 2) + g ≤ A := by grind
  obtain ⟨c4, k4, e4, hk4, hw4, A4e, a42, hcp, m4, fr4, hrr4, hrm4⟩ :=
    auto copyL_exec (P := P) hw3 j50
      (((auto u3 170007).trans (auto U2 170007)).trans hu.r07)
      j57 j56 A3e
      (((auto u3 170020).trans (auto U2 170020)).trans hu.r20)
  have u4 : agreesOn r c4 c, URegR r := fun r hr => by
    rw [auto fr4 r (by unfold URegR at hr; unfold CopyRG; omega),
      u3 r hr, u2 r hr, u1 r hr]
  have g4 : agreesOn r c4 c, GK r := fun r hr => by
    rw [fr4 r (by have := hr.range; unfold CopyRG; omega) hr.ne_alloc,
      (fun r hr =>
        fr3 r (by have := hr.range; unfold RecRG; omega) hr.ne_alloc) r hr, (fun r hr =>
        fr2 r (by have := hr.range; unfold RowRG; omega) hr.ne_alloc) r hr, g1 r hr]
  have hmc4 : sameBelow A c4.nmem c.nmem := fun a ha => by
    rw [auto m4 a, auto m3 a, hmc2 a ha]
  -- the new row, the registers of the next grade
  set Q := (P.n - 2) / 2 ^ g with hQ
  clear_value Q
  have hQn : Q ≤ P.n := by grind
  have hQ2 : c4.nmem (D + Q) = Q / 2 := by grind
  have hj44 : c4.nreg 170044 = A1 := by
    rw [auto fr4,
      auto fr3]; omega
  have hTT : A + 1 ≤ A1 + 3 * cnt + 4 := by omega
  obtain ⟨c5, k5, e5, hk5, hw5, w5, A5e, j05, j12, j14, j19, j10, j09, j08, j07, j15, j16, j35,
      j36, m5, fr5, hrr5, hrm5⟩ :=
    recB_exec (P := P) (T' := A1 + 3 * cnt + 4) (g := g) (R' := A1) (h' := A1 + 3 * cnt)
      (cnt := cnt) (pg := 2 ^ g) (D := D) (Q := Q) (g1 := g + 1) hw4 A4e
      ((auto fr4 170056).trans j56)
      ((auto u4 170007).trans hu.r07) hj44
      ((auto fr4 170051).trans j51)
      ((auto u4 170008).trans hu.r08)
      ((auto u4 170010).trans hu.r10)
      ((auto u4 170003).trans i03)
      ((auto u4 170009).trans i09)
      ((auto fr4 170052).trans j52)
      ((auto u4 170020).trans hu.r20) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have w5r : agreesOn r c5 c, URegR r → ¬ RecBRG r := by grind
  have g5 : agreesOn r c5 c, GK r := fun r hr => by
    rw [fr5 r (by have := hr.range; unfold RecBRG; omega) hr.ne_alloc,
      g4 r hr]
  have hSc : ∀ i, i ≤ topGrade P.n + 1 → c5.nmem (S + 2 + i) = 2 ^ i ∧
      c5.nmem (S + topGrade P.n + 4 + i) = Cost.ceilBeta i := fun i hi => by
    rw [m5 _ (by omega), m5 _ (by omega), auto hmc4, auto hmc4]
    exact hSet.2.2.1 i hi
  obtain ⟨c6, k6, e6, hk6, hw6, j11, fr6, hm6, hrr6, hrm6⟩ :=
    gamS_exec (P := P) (S := S) (p := topGrade P.n) (g1 := g + 1) hw5
      ((w5r 170000 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans i00)
      ((w5r 170002 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans i02) j07
      ((w5r 170021 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans hu.r21)
      ((w5r 170025 (by unfold URegR; omega) (by unfold RecBRG; omega)).trans hu.r25)
      (by omega) (by omega) hSc (by omega) (by omega) (by omega)
  have v6 : agreesOn r c6 c5, 170000 ≤ r → r ≠ 170053 → r ≠ 170054 → r ≠ 170011 :=
    fun r a b d e => auto fr6 r (Or.inr a)
  have hA6 : c6.nreg ALLOC = A1 + 3 * cnt + 4 + g + 1 :=
    (auto fr6 ALLOC).trans A5e
  -- memory
  have mc62 : sameBelow (A1 + 3 * cnt) c6.nmem c2.nmem := fun a ha => by
    rw [hm6, m5 a (by grind), m4 a (by grind),
      m3 a (Or.inl ha)]
  have mc61 : sameBelow A1 c6.nmem c1.nmem := fun a ha => by
    rw [mc62 a (by grind), m2 a (Or.inl ha)]
  have mc6 : sameBelow A c6.nmem c.nmem := fun a ha => by
    rw [mc61 a (by grind), m1 a ha]
  refine ⟨c6, k1 + (k2 + (k3 + (k4 + (k5 + k6)))), A1 + 3 * cnt, A1,
    e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6, ?_, hw6,
    by grind,
    by grind,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, j11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => mc6 a (hA ▸ ha), by grind,
    by grind, fun r hr => by
      have := hr.range
      rw [auto fr6 r, g5 r hr],
    fun r hr => by
      rw [hrr6, hrr5, hrr4, hrr3, hrr2, ff1 r hr]⟩
  · unfold gradeC; grind
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r01
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r04
  · rw [auto v6, j05]
  · rw [auto v6, j07]
  · rw [auto v6, j08, hQ2, gradeCount_succ, ← hQ]
  · rw [auto v6, j10, pow_succ]; ring
  · rw [auto v6, j12, Nat.add_sub_cancel]; try rfl
  · rw [auto v6, j14]
  · rw [auto v6, j19, Nat.add_sub_cancel]
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r20
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r21
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r22
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r23
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r25
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r26
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r28
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r29
  · rw [auto v6, w5r _ (by unfold URegR; decide) (by unfold RecBRG; decide)]; exact hu.r37
  · rw_auto_4
  · rw_auto_4
  · rw_auto_4
  · rw_auto_4
  · rw [auto v6, j09, hQ2, show Q / 2 = (P.n - 2) / 2 ^ (g + 1) by
        rw [hQ, Nat.div_div_eq_div_mul, ← pow_succ]]
  · rw [auto v6, j15]
  · rw [auto v6, j16]
  · rw [auto v6, j35]
  · rw [auto v6, j36]
  · rw [hA6]
    intro m hm
    clear * - hm hM mc6 hm6 m5 m4 m3 w0 w1 w2 w3 hmc2 hS0 hD0 hcp w5 hE2 mc61 mc62 hcnt a11 hh4
      hSA hDA hTA hg
    have hmc : sameBelow A m c.nmem := by grind
    obtain ⟨hTm, hmhm, -, hSm, hDm⟩ := hM m hmc
    obtain ⟨-, hSetm, hHalfm, hHm, hhpm, -, -, hrowm, hEm⟩ := hTm
    rw [hSm] at hSetm; rw [hDm] at hHalfm; rw [hmhm] at hrowm hEm
    have mc63 : sameBelow (A1 + 3 * cnt + 4) c6.nmem c3.nmem := by grind
    have e0 : m (A1 + 3 * cnt) = g + 1 :=
      by grind
    have e1 : m (A1 + 3 * cnt + 1) = S :=
      by grind
    have e2 : m (A1 + 3 * cnt + 2) = A1 + 3 * cnt + 4 :=
      by grind
    have e3 : m (A1 + 3 * cnt + 3) = D :=
      by grind
    have hTc : c2.nmem (h + 2) = c.nmem (h + 2) := by grind
    have et : ∀ j, j < g → m (A1 + 3 * cnt + 4 + j) = m (m (h + 2) + j) := fun j hj => by
      rw [auto hmc (h + 2), auto hmc (c.nmem (h + 2) + j),
        auto hm (A1 + 3 * cnt + 4 + j), hm6, auto m5, hcp j hj,
        auto m3, hTc, auto hmc2]
    have eg : m (A1 + 3 * cnt + 4 + g) = A1 := by grind
    refine ⟨⟨by omega, by grind, by rw [e3]; omega, hHm,
      by omega, by omega, by omega,
      fun g' hg' => ?_, fun g' i hg' hi => ?_⟩, e0, fun _ => by
        rw [e2, Nat.add_sub_cancel, eg], e1, e3⟩
    · rw [e2]
      rcases Nat.lt_or_ge g' g with h1 | h1
      · grind
      · rw [show g' = g by omega, eg, ← hcnt]; omega
    · rw [e0] at hg'
      simp only [rowE]
      rw [e2]
      rcases Nat.lt_or_ge g' g with h1 | h1
      · rw [et g' h1]; exact auto (hEm g' i h1 hi).mono
      · rw [show g' = g by omega] at hi ⊢
        have hmm : sameBelow (A1 + 3 * cnt) m c2.nmem := by grind
        rw [eg, auto hmm, auto hmm, auto hmm]
        exact auto (auto hE2 i _ m).mono
