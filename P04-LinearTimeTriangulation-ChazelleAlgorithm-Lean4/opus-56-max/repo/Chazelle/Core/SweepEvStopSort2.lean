module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopSort

/-!
# The sweep (WP-D), stage 2: sorting the raw stop records, part 2 (writing one record)

`ssWr`: the raw record whose index is in `srX` (at `gRB + 11 srX`) is written as the stop record
`(e, h, kind, k, b)` (words `0, 1, 3, 4, 5`) at `sB + 5 sC` and as the auxiliary record
(words `6 … 10`) at `aB + 5 sC`; then `sC := sC + 1`.  The memory after the writes is `ssWM`
(`ssWr_exec`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

/-! ## Registers of the task -/

variable {m : ℕ → ℕ} {Src D E nd ne u W R : ℕ} {P : Polygon} {d : Config}

def srIB : ℕ := sw 3001
def srI : ℕ := sw 3002
def srA : ℕ := sw 3003
def srSB : ℕ := sw 3004
def srJ : ℕ := sw 3005
def srX : ℕ := sw 3006
def srP : ℕ := sw 3007
def srT : ℕ := sw 3008
def srS : ℕ := sw 3009
def srD : ℕ := sw 3010
def srE : ℕ := sw 3011
def srV : ℕ := sw 3012
def sr1 : ℕ := sw 3013
def sr2 : ℕ := sw 3014
def sr3 : ℕ := sw 3015
def sr4 : ℕ := sw 3016

attribute [grind =] srIB srI srA srSB srJ srX srP srT srS srD srE srV sr1 sr2 sr3 sr4

set_option hygiene false in
/-- Register arithmetic on the named registers of the sort task. -/
macro "ssoSrt" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [srA0, srIB, srI, srA, srSB, srJ, srX,
                srP, srT, srS, srD, srE, srV, sr1, sr2, sr3, sr4, sB, sC, aB, gRB, gRC, K0, K1, ALLOC,
                sw, Nat.reduceAdd, ne_eq]; omega))

/-! ## The memory after a record write -/

/-- The word of the raw record copied to word `t < 5` of the stop record. -/
def ssOff (t : ℕ) : ℕ := if t < 2 then t else t + 1

attribute [grind =] ssOff

/-- The memory after writing `nd` words of the stop record at `D` and `ne` words of the
auxiliary record at `E` from the raw record at `Src`. -/
def ssWM (m : ℕ → ℕ) (Src D E nd ne : ℕ) (a : ℕ) : ℕ :=
  if D ≤ a ∧ a < D + nd then m (Src + ssOff (a - D))
  else if E ≤ a ∧ a < E + ne then m (Src + 6 + (a - E)) else m a

theorem ssWM_zero (m : ℕ → ℕ) (Src D E : ℕ) : ssWM m Src D E 0 0 = m := by
  grind [ssWM]

theorem ssWM_src (hSD : Src + 11 ≤ D) (hDE : D + 5 ≤ E)
 (hu : u < 11) : ssWM m Src D E nd ne (Src + u) = m (Src + u) := by
  grind [ssWM]

theorem ssWM_stepD (_hDE : D + 5 ≤ E) (hnd : nd < 5) (_hne : ne ≤ 5) :
    upd (ssWM m Src D E nd ne) (D + nd) (m (Src + ssOff nd)) = ssWM m Src D E (nd + 1) ne := by
  grind [ssWM]

theorem ssWM_stepE (hDE : D + 5 ≤ E) (hnd : nd ≤ 5) (hne : ne < 5) :
    upd (ssWM m Src D E nd ne) (E + ne) (m (Src + 6 + ne)) = ssWM m Src D E nd (ne + 1) := by
  grind [ssWM]

/-! ## One copied word -/

/-- Copy the word at `srS` to the address in `R`, advancing both. -/
def ssCw (R : ℕ) : List Instr := [.loadN srV srS, .storeN R srV, .addN srS srS K1, .addN R R K1]

theorem ssCw_exec (hw : WordsBounded W d)
    (hK1 : d.nreg K1 = 1) (hR1 : R ≠ srV) (hR2 : R ≠ srS) (_hR3 : R ≠ K1) (hs : d.nreg srS + 1 ≤ W)
    (ht : d.nreg R + 1 ≤ W) :
    ∃ d', Exec P W (block (ssCw R)) d d' 4 ∧ d'.nreg srS = d.nreg srS + 1 ∧
      d'.nreg R = d.nreg R + 1 ∧ keeps d' d [srV, srS, R] ∧
      d'.nmem = upd d.nmem (d.nreg R) (d.nmem (d.nreg srS)) ∧ sameRest d' d := by
  have nK1 : K1 ≠ srV ∧ K1 ≠ srS := by grind
  have nVS : srS ≠ srV := by ssoSrt
  have e₁ := Exec.loadN (P := P) hw srV srS
  have e₂ := Exec.storeN (P := P) e₁.wb_right R srV
  have e₃ := auto Exec.addN (P := P) e₂.wb_right srS srS K1
  have e₄ := auto Exec.addN (P := P) e₃.wb_right R R K1
  refine ⟨_, Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_cons e₃ (Exec.block_cons e₄
    (Exec.block_nil e₄.wb_right)))), ?_, ?_, by grind, ?_, rfl, rfl, rfl⟩
  all_goals grind

/-! ## The record write -/

/-- The source and destination pointers. -/
def ssWrHead : List Instr :=
  [.addN sr1 srX srX, .addN sr2 sr1 sr1, .addN sr3 sr2 sr2, .addN sr4 sr3 sr1, .addN sr4 sr4 srX,
    .addN srS sr4 gRB, .addN sr1 sC sC, .addN sr2 sr1 sr1, .addN sr2 sr2 sC, .addN srD sB sr2,
    .addN srE aB sr2]

/-- **Write the record of `srX`.** -/
def ssWr : Stmt :=
  block ssWrHead ;; block (ssCw srD) ;; block (ssCw srD) ;;
    .instr (.addN srS srS K1) ;; block (ssCw srD) ;; block (ssCw srD) ;;
      block (ssCw srD) ;; block (ssCw srE) ;; block (ssCw srE) ;;
        block (ssCw srE) ;; block (ssCw srE) ;; block (ssCw srE) ;;
          .instr (.addN sC sC K1)

set_option maxRecDepth 20000 in
theorem ssWrHead_val (m f : ℕ → ℕ) :
    regB m ssWrHead f srS = f srX + f srX + (f srX + f srX) + (f srX + f srX + (f srX + f srX)) +
      (f srX + f srX) + f srX + f gRB ∧
    regB m ssWrHead f srD = f sB + (f sC + f sC + (f sC + f sC) + f sC) ∧
    regB m ssWrHead f srE = f aB + (f sC + f sC + (f sC + f sC) + f sC) ∧
    ∀ r, r ≠ sr1 → r ≠ sr2 → r ≠ sr3 → r ≠ sr4 → r ≠ srS → r ≠ srD → r ≠ srE →
      regB m ssWrHead f r = f r := by
  refine ⟨?_, ?_, ?_, fun r a b d e g h i => ?_⟩
  all_goals simp only [ssWrHead, regB, regI, sr1, sr2, sr3, sr4, srS, srD, srE, srX, sC, sB, aB, gRB, sw,
    Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true]
  simp only [upd_apply]
  grind

set_option maxRecDepth 20000 in
theorem ssWrHead_ok (m f : ℕ → ℕ)
    (h1 : f gRB + 11 * f srX + 11 ≤ f sB + 5 * f sC) (h2 : f aB + 5 * f sC + 6 ≤ W)
    (h3 : f sB ≤ f aB) : okW W m ssWrHead f := by
  simp only [srX, sC, sB, aB, gRB, sw, Nat.reduceAdd] at h1 h2 h3
  simp only [ssWrHead, okW, okWI, regI, sr1, sr2, sr3, sr4, srS, srD, srE, srX, sC, sB, aB, gRB, sw,
    Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true, and_true]
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Writing one record**: from the raw record `x` at `Src = gRB + 11 x` (below the destination),
the stop record at `D = sB + 5 sC`, the auxiliary record at `E = aB + 5 sC` (`D + 5 ≤ E`),
`sC := sC + 1`. -/
theorem ssWr_exec (hw : WordsBounded W d)
    (hK1 : d.nreg K1 = 1)
    (hSD : d.nreg gRB + 11 * d.nreg srX + 11 ≤ d.nreg sB + 5 * d.nreg sC)
    (hDE : d.nreg sB + 5 * d.nreg sC + 5 ≤ d.nreg aB + 5 * d.nreg sC)
    (hEW : d.nreg aB + 5 * d.nreg sC + 6 ≤ W) :
    runsEq P W ssWr d 53 d',
      d'.nmem = ssWM d.nmem (d.nreg gRB + 11 * d.nreg srX) (d.nreg sB + 5 * d.nreg sC)
        (d.nreg aB + 5 * d.nreg sC) 5 5 ∧
      d'.nreg sC = d.nreg sC + 1 ∧
      keeps d' d [sr1, sr2, sr3, sr4, srS, srD, srE, srV, sC] ∧
      sameRest d' d := by
  set Src := d.nreg gRB + 11 * d.nreg srX with hSrc
  set D := d.nreg sB + 5 * d.nreg sC with hD
  set E := d.nreg aB + 5 * d.nreg sC with hE
  set m := d.nmem with hm
  obtain ⟨vS⟩ := ssWrHead_val d.nmem d.nreg
  have e₀ := exec_regB (P := P) ssWrHead hw (auto ssWrHead_ok d.nmem d.nreg)
  set d₀ := { d with nreg := regB d.nmem ssWrHead d.nreg } with hd₀
  have p0S : d₀.nreg srS = Src := by grind
  have p0D : d₀.nreg srD = D := by grind
  have p0E : d₀.nreg srE = E := by grind
  have hDEv : D + 5 ≤ E := by omega
  have hCW : d.nreg sC + 1 ≤ W := by omega
  -- the state after `nd`, `ne` words, with the source pointer at `u`
  let St : ℕ → ℕ → ℕ → Config → Prop := fun nd ne u d' => WordsBounded W d' ∧
    d'.nreg srS = Src + u ∧ d'.nreg srD = D + nd ∧ d'.nreg srE = E + ne ∧
    d'.nmem = ssWM m Src D E nd ne ∧
    keeps d' d [sr1, sr2, sr3, sr4, srS, srD, srE, srV] ∧ d'.rreg = d.rreg ∧ d'.rmem = d.rmem ∧ d'.output = d.output
  have stepD : ∀ nd ne u d', St nd ne u d' → nd < 5 → ne ≤ 5 → ssOff nd = u →
      ∃ d'', Exec P W (block (ssCw srD)) d' d'' 4 ∧ St (nd + 1) ne (u + 1) d'' := by
    intro nd ne u d' ⟨w', s1, s2, s3, s4, s5, s6, s7, s8⟩ hnd hne hu
    have hu11 : u < 11 := by grind
    obtain ⟨d'', ex, t1, t2, t3, t4, t5⟩ := ssCw_exec (R := srD) w' (by grind) (by ssoSrt)
      (by ssoSrt) (by ssoSrt) (by omega) (by omega)
    refine ⟨d'', ex, ex.wb_right, by omega, by omega, ?_, ?_,
      fun r a b c' e f g h i => ?_, by grind⟩
    · grind
    · rwd [t4, s4, s2, s1, ssWM_src, ← hu]
      exact auto ssWM_stepD
    · rw [auto t3 r, auto s5 r]
  have stepE : ∀ ne u d', St 5 ne u d' → ne < 5 → 6 + ne = u →
      ∃ d'', Exec P W (block (ssCw srE)) d' d'' 4 ∧ St 5 (ne + 1) (u + 1) d'' := by
    intro ne u d' ⟨w', s1, s2, s3, s4, s5, s6, s7, s8⟩ hne hu
    obtain ⟨d'', ex, t1, t2, t3, t4, t5⟩ := ssCw_exec (R := srE) w' (by
        rw [s5 K1 (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt)]; omega) (by ssoSrt)
      (by ssoSrt) (by ssoSrt) (by omega) (by omega)
    refine ⟨d'', ex, ex.wb_right, by omega, ?_, by omega, ?_,
      fun r a b c' e f g h i => ?_, by grind⟩
    · rw [t3 srD (by ssoSrt) (by ssoSrt) (by ssoSrt), s2]
    · rwd [t4, s4, s3, s1, ssWM_src, ← hu,
        show Src + (6 + ne) = Src + 6 + ne by omega]
      exact auto ssWM_stepE
    grind
  obtain ⟨d₁, x₁, S1⟩ := auto stepD 0 0 0 d₀ ⟨e₀.wb_right, by omega, by omega,
      by omega,
      by rw [ssWM_zero], by grind, rfl, rfl, rfl⟩ _ _ rfl
  obtain ⟨d₂, x₂, S2⟩ := auto stepD 1 0 1 d₁ S1 _ _ rfl
  -- skip word `2`
  obtain ⟨w₂, s21, s22, s23, s24, s25, s26, s27, s28⟩ := S2
  have hK₂ : d₂.nreg K1 = 1 := by
    rw [s25 K1 (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt)]; omega
  have x₃ := auto Exec.addN (P := P) w₂ srS srS K1
  set d₃ := { d₂ with nreg := upd d₂.nreg srS (d₂.nreg srS + d₂.nreg K1) } with hd₃
  obtain ⟨d₄, x₄, S4⟩ := auto stepD 2 0 3 d₃ (by
      refine ⟨x₃.wb_right, by simp only [hd₃, upd_same]; omega, ?_, ?_, s24,
        fun r a b c' e f g h i => ?_, s26, s27, s28⟩
      all_goals grind) _ _ rfl
  obtain ⟨d₅, x₅, S5⟩ := auto stepD 3 0 4 d₄ S4 _ _ rfl
  obtain ⟨d₆, x₆, S6⟩ := auto stepD 4 0 5 d₅ S5 _ _ rfl
  obtain ⟨d₇, x₇, S7⟩ := auto stepE 0 6 d₆ S6 _ rfl
  obtain ⟨d₈, x₈, S8⟩ := auto stepE 1 7 d₇ S7 _ rfl
  obtain ⟨d₉, x₉, S9⟩ := auto stepE 2 8 d₈ S8 _ rfl
  obtain ⟨d₁₀, x₁₀, S10⟩ := auto stepE 3 9 d₉ S9 _ rfl
  obtain ⟨d₁₁, x₁₁, S11⟩ := auto stepE 4 10 d₁₀ S10 _ rfl
  obtain ⟨w₁₁, -, -, -, s114, s115, s116, s117, s118⟩ := S11
  have hK₁₁ : d₁₁.nreg K1 = 1 := by
    rw [s115 K1 (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt)]; omega
  have hC₁₁ :=
    s115 sC (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt) (by ssoSrt)
  refine ⟨_, _, e₀ ;; x₁ ;; x₂ ;; x₃ ;; x₄ ;; x₅ ;; x₆ ;; x₇ ;; x₈ ;;
    x₉ ;; x₁₀ ;; x₁₁ ;; auto Exec.addN w₁₁ sC sC K1, by simp [ssWrHead], s114, ?_,
    fun r a b c' e f g h i j => ?_, s116, s117, s118⟩
  · simp only [upd_same]; omega
  · simp only; rw [auto upd_other]; exact auto s115 r
