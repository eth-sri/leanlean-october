module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase21
public import Chazelle.Core.UpPhaseCost2
public import Chazelle.Core.Granularize
public import Chazelle.Core.Lemma41Of

/-!
# WP-J: the up phase meets `UpPhaseSpec`

`upS = initA; halfS; initH; initR; gradesL; outS` and **`upPhase_of`**: with a valid oracle
interface `O`, `Lemma41Spec O` and `BruteSpec` (and the proved `GranularizeSpec`), the up phase
meets `UpPhaseSpec (gradeCtx O)`.  `upPhase_of'` takes `MergeSpec` and `ShootCutSpec O` instead
of `Lemma41Spec O` (`lemma41_of`).
-/

namespace Chazelle.Core.Up

open Machine Machine.Stmt Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {W h R : ℕ}

/-- The outputs: `coreReg 1 := h`, `coreReg 2 :=` the normal form of the top chain. -/
def outS : Stmt := block [.copyN 230001 170005, .addN 170053 170014 170020, .loadN 230002 170053]

/-- **The up phase.** -/
def upS (sB sL sG sP : Stmt) : Stmt :=
  initA ;; halfS ;; initH ;; initR ;; gradesL sB sL sG sP ;; outS

section proofs

variable {O : OracleIface}

theorem gradeGran_zero : gradeGran 0 = 1 := by
  unfold gradeGran Cost.ceilBeta; simp

theorem outS_exec {P : Polygon} {c : Config} (hw : WordsBounded W c)
    (h05 : c.nreg 170005 = h) (h14 : c.nreg 170014 = R) (h20 : c.nreg 170020 = 1)
    (hWR : R + 1 ≤ W) :
    runsEq P W outS c 3 c', WordsBounded W c' ∧
      c'.nreg 230001 = h ∧ c'.nreg 230002 = c.nmem (R + 1) ∧
      keeps c' c [230001, 230002, 170053] ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind [WordsBounded]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
/-- **WP-J: the up phase meets its contract.** -/
theorem upPhase_of (hV : O.Valid) (hL41 : Lemma41Spec O) (hBr : BruteSpec) :
    UpPhaseSpec O.gradeCtx := by
  obtain ⟨sL, κL, hL⟩ := hL41
  obtain ⟨sB, κB, hB⟩ := hBr
  obtain ⟨sG, κG, hGr⟩ := granularize
  obtain ⟨K, hK⟩ := upT_le κB κL κG O.κ
  have hB' : BruteM sB κB := by exact hB
  have hL' : L41M O sL κL := by exact hL
  have hGr' : GranM sG κG := by exact hGr
  clear hB hL hGr
  refine ⟨upS sB sL sG O.prep, K + 300, fun P W c hw ⟨hG, hWn3, hSet⟩ hbud => ?_⟩
  have_hAl
  have hn3 := hG.1.1
  have hn : 2 ≤ P.n := by omega
  obtain ⟨A0, hA0⟩ : ∃ A0, c.nreg ALLOC = A0 := by grind
  obtain ⟨S, hS0⟩ : ∃ S, c.nreg (coreReg 0) = S := by grind
  rw [hA0, hS0] at hSet
  have hbud' : A0 + (K * P.n + K + 300 * P.n + 300) ≤ W := by
    grind
  obtain ⟨sS0, sS1, sST⟩ := hSet.holds
  have h230 : c.nreg 230000 = S := hS0
  -- initA
  obtain ⟨c1, k1, e1, hk1, hw1, i20, i21, i22, i23, i25, i26, i29, i37, i00, i01, i02, i06, i28,
      fr1, hm1, hrr1, hrm1, ho1⟩ :=
    auto initA_exec (P := P)
  have hA1 : c1.nreg ALLOC = A0 := by
    grind
  -- halfS
  obtain ⟨c2, k2, e2, hk2, hw2, j03, a21, a22, a23, hHalf, hm2, fr2, hrr2, hrm2, ho2⟩ :=
    auto halfS_exec (P := P)
  obtain ⟨A2, hA2⟩ : ∃ A2, c2.nreg ALLOC = A2 := by grind
  rw [hA2] at a21 a22 a23
  -- initH
  obtain ⟨c3, k3, e3, hk3, hw3, A3e, j04, hH3, hm3, fr3, hrr3, hrm3, ho3⟩ :=
    auto initH_exec (P := P)
  have u3 : agreesOn r c3 c1, 170000 ≤ r → r < 170080 → ¬ HalfRG r → r ≠ 170004 := by grind
  -- initR
  obtain ⟨c4, k4, e4, hk4, hw4, r05, A4e, w0, w1, w2, w3, r07, r08, r09, r10, r11, r12, r14, r19,
      r15, r16, r35, r36, mw4, fr4, hrr4, hrm4, ho4⟩ :=
    initR_exec (P := P) (S := S) (D := A0) (n1 := P.n - 1) hw3 A3e
      (by grind)
      (by rw [auto fr3]; omega)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by omega) (by omega)
  have U : ∀ r, 170000 ≤ r → r < 170080 → ¬ HalfRG r → r ≠ 170004 → ¬ InitRRG r →
      ∀ v, c1.nreg r = v → c4.nreg r = v := by grind
  -- the grade invariant at grade `0`
  have hI4 : GradeInv O P c4 0 (A2 + 7) A2 0 S A0 := by
    refine ⟨⟨auto U _ _ _ _ _
        (by unfold InitRRG; omega),
      by rw [auto fr4 _ (by unfold InitRRG; omega)]; omega, r05, r07,
      by grind, by omega,
      by rw [r11, gradeGran_zero], by rw [r12]; unfold gradeCount; omega, r14,
      by omega,
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega)⟩,
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      by rw [auto fr4 _ (by unfold InitRRG; omega),
        auto fr3]; omega,
      auto U _ _ _ _ _ (by unfold InitRRG; omega),
      by omega, r15, r16, r35, r36, ?_⟩
    rw [A4e]
    intro m hm
    have m4 : sameBelow (A2 + 7) m c3.nmem := fun a ha =>
      (auto hm a).trans (mw4 a (Or.inl ha))
    have m3 : sameBelow A2 m c2.nmem := fun a ha =>
      (auto m4 a).trans (hm3 a (Or.inl ha))
    have m0 : sameBelow A0 m c.nmem := fun a ha => by
      rwd [m3, hm2 a ha, hm1]
    have e0 := (hm _ (by omega)).trans w0
    have e2 := (hm _ (by omega)).trans w2
    obtain ⟨t0, t1, t2, t3⟩ := auto hSet m
    refine ⟨⟨by omega, by rw [(hm _ (by omega)).trans w1]; exact ⟨t0, t1, t2, le_refl _⟩,
      fun x hx => by rwd [(hm _ (by omega)).trans w3, m3]; grind,
      auto L41.hostAt_agree hH3 rfl _ m4, by omega,
      ⟨by omega, by grind, by grind⟩, by grind⟩,
      e0, by omega, (hm _ (by omega)).trans w1, (hm _ (by omega)).trans w3⟩
  -- all grades
  have hup := hK P.n hn
  obtain ⟨c5, k5, h', R', e5, hk5, hw5, a51, a52, hI5, m5, rm5, o5, f5, ff5⟩ :=
    auto gradesL_exec hB' hL' hGr' hV hG _ hn hw4 hI4
  obtain ⟨hu5, x00, x02, x03, x06, x09, x15, x16, x35, x36, hM5⟩ := hI5
  obtain ⟨hT5, hmh5, hR5, -⟩ := hM5.holds
  have hR5' := auto hR5
  rw [show topGrade P.n + 1 - 1 = topGrade P.n by omega] at hR5'
  have hc1 : 0 < gradeCount P.n (topGrade P.n) := by rw [gradeCount_top hn]; omega
  have hrow := auto hT5.2.2.2.2.2.2.2.1 (topGrade P.n)
  rw [hR5'] at hrow
  -- the outputs
  obtain ⟨c6, k6, e6, hk6, hw6, o1, o2, fr6, hm6, hrr6, hrm6, ho6⟩ :=
    auto outS_exec (P := P) hw5 hu5.r05 hu5.r14 hu5.r20
  have hA6 : c6.nreg ALLOC = c5.nreg ALLOC := auto fr6
  -- the frame of the phase
  have hkeep : c6.nreg (coreReg 0) = c.nreg (coreReg 0) := by
    show c6.nreg 230000 = c.nreg 230000
    rwd [fr6,
      f5 _ (auto Or.inl),
      auto fr4 _ (by unfold InitRRG; omega),
      auto fr3 _ (by unfold bandOf bL41; omega),
      auto fr2 _ (by unfold HalfRG; omega), fr1 _ (by unfold bandOf bUp; omega)]
  have mem5 : sameBelow A0 c5.nmem c.nmem := fun a ha => by
    rwd [m5, mw4, hm3,
      hm2 a ha, hm1]
  refine ⟨c6, k1 + (k2 + (k3 + (k4 + (k5 + k6)))),
    e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · grind
  · intro i hi
    grind
  · show O.gradeCtx.holds P c6.nmem (c6.nreg 230001) (c6.nreg ALLOC)
    rw [hm6, o1, hA6]
    exact holds_of_upTab hn (robust_of hM5 le_rfl fun m h => h.1)
  · show P.n - 1 ≤ 2 ^ (c6.nmem (c6.nreg 230001) - 1)
    rw [hm6, o1, hmh5, show topGrade P.n + 1 - 1 = topGrade P.n by omega]
    exact auto Nat.le_pow_clog
  · obtain ⟨hN, -⟩ := auto hT5.2.2.2.2.2.2.2.2 (topGrade P.n) 0
    simp only [rowE, hR5', Nat.mul_zero, Nat.add_zero] at hN
    let C0 := gChain P (topGrade P.n) 0 hn hc1
    obtain ⟨-, -, -, -, -, -, N, hNW, hc⟩ := hN C0 rfl rfl rfl
    refine ⟨C0, N, ⟨rfl, by show gradeStart (topGrade P.n) 0 = 0; unfold gradeStart; simp,
      by show gradeLen P.n (topGrade P.n) 0 + 1 = P.n; rw [gradeLen_top hn]; omega⟩, ?_, hc⟩
    show Robust (c6.nreg ALLOC) c6.nmem fun m => NFAt m (c6.nreg 230002) N
    rwa [hm6, o2, hA6]
  · refine ⟨by
        intro r h1 h2
        have hb : OutB (bandOf r) := by
          unfold phaseBands at h1; simp only [Finset.mem_Icc, not_and_or, not_le] at h1
          unfold OutB; omega
        have hr : r < 10000 ∨ 250000 ≤ r := by unfold OutB bandOf at hb; omega
        rwd [fr6, f5 r (auto Or.inl),
          fr4 r (by unfold InitRRG; omega) h2, auto fr3 r (by unfold bandOf bL41; omega),
          fr2 r (by unfold HalfRG; omega) h2, fr1 r (by unfold bandOf bUp; omega)], fun r h1 => ?_, fun a ha => by rwd [hm6, mem5],
      fun a ha => ?_, by grind⟩
    · rw [hrr6, auto ff5 r, hrr4, hrr3, hrr2, hrr1]
    · rwd [hrm6, rm5, hrm4, hrm3, hrm2, hrm1]

/-- **WP-J** with Lemma 4.1 from `MergeSpec` and `ShootCutSpec O`. -/
theorem upPhase_of' (hM : MergeSpec) (hV : O.Valid) (hSC : ShootCutSpec O) (hBr : BruteSpec) :
    UpPhaseSpec O.gradeCtx :=
  upPhase_of hV (lemma41_of O hM hSC) hBr
