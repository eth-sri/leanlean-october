module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepPosRam

/-!
# Lemma 3.6 (WP-H), preprocessing part 6: the model descriptor and the inverse table

* `mdS`: a fresh model descriptor `[0, D₀, …, D₄]` of the chain (`120040 := MD`), `mdS_exec`;
* `posS'`: the inverse `POS` of the arc-sequence table (`120031 := POS`), `posS'_exec`.

Each stage allocates its array at the allocator and writes memory only from there on (the frame
`PF` with the entry allocator).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK
@[expose] public section

/-! ## The model descriptor -/

variable {P : Polygon} {W D A₀ SB A K : ℕ} {c : Config}

/-- The copy body: address `MD + 1 + i`, value `D[i]`. -/
def mdBody : Stmt := block [.addN 110035 120013 110039, .loadN 110036 110035, .addN 110037 110033 110039]

/-- **The model descriptor**: six words at the allocator, `0` then the chain descriptor. -/
def mdS : Stmt :=
  block [.copyN 120040 9999, .constN 110030 6, .addN 9999 9999 110030, .constN 110031 0,
      .storeN 120040 110031, .addN 110033 120040 120011, .constN 110038 5] ;;
    scatS 110039 110038 120011 110037 110036 mdBody

/-- The registers written by `mdS`. -/
def BMD (r : ℕ) : Bool := decide (r = 9999) || decide (r = 120040) || decide (110030 ≤ r ∧ r ≤ 110039)

attribute [grind =] BMD

section
variable (hw : WordsBounded W c)
include hw

theorem mdS_exec
    (hD : c.nreg 120013 = D) (h1 : c.nreg 120011 = 1) (hA : c.nreg 9999 = A₀) (hDA : D + 5 ≤ A₀)
    (hW : A₀ + 6 ≤ W) :
    runs P W mdS c 60 c', PF BMD A₀ c c' ∧ c'.nreg 9999 = A₀ + 6 ∧
      c'.nreg 120040 = A₀ ∧ c'.nmem A₀ = 0 ∧ ∀ i, i < 5 → c'.nmem (A₀ + 1 + i) = c.nmem (D + i) := by
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁, rm₁⟩ : runsEq P W (block [.copyN 120040 9999,
      .constN 110030 6, .addN 9999 9999 110030, .constN 110031 0, .storeN 120040 110031,
      .addN 110033 120040 120011, .constN 110038 5]) c 7 c₁,
    c₁.nreg = upd (upd (upd (upd (upd (upd c.nreg 120040 A₀) 110030 6) 9999 (A₀ + 6)) 110031 0)
        110033 (A₀ + 1)) 110038 5 ∧
      c₁.nmem = upd c.nmem A₀ 0 ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  have hr₁ : agreesOn r c₁ c, BMD r = false := fun r hr => by
    rw [n₁]; grind
  let J := JK c₁ (fun r => decide (r = 110033) || decide (r = 120013)) A₀
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, mm₂, rm₂, o₂, -⟩ := scatS_exec
    (ri := 110039) (rn := 110038) (r1 := 120011)
    (B := fun r => decide (110035 ≤ r ∧ r ≤ 110037)) (by decide) (by decide) (by decide)
    (by decide) (by decide) J A₀
    (fun d d' hJ hr hm => JK.stable (rs := [110039]) (fun r hr' => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with rfl | rfl <;> decide) hJ (fun r a b => hr r a (by simpa using b)) hm)
    (n := 5) (κ := 3) (fun i => A₀ + 1 + i) (fun i => c.nmem (D + i)) (by omega)
    (fun i d hi hJ hwd hri => by
      have g33 : d.nreg 110033 = A₀ + 1 := by rwd [hJ.1, show c₁.nreg 110033 = A₀ + 1 by rw [n₁]; config_simp]
      have g13 : d.nreg 120013 = D := by rwd [hJ.1, show c₁.nreg 120013 = D by grind]
      have gm : d.nmem (D + i) = c.nmem (D + i) := by
        rwd [hJ.2, m₁, upd_other]
      obtain ⟨d', k', e', hk', v1, v2⟩ : runsEq P W mdBody d 3 d',
        d'.nreg 110037 = A₀ + 1 + i ∧ d'.nreg 110036 = c.nmem (D + i) := by
        exec_block
        all_goals grind
      exact ⟨d', k', e', by omega, auto exec_frameB, v1, v2⟩)
    e₁.wb_right (JK.refl _ _ _) (by rw [n₁]; config_simp) (by grind) (by omega)
  refine ⟨c₂, _, e₁ ;; e₂, by omega, ⟨fun r hr => ?_, fun r hr => ?_, fun a ha => ?_,
    by grind⟩, ?_, ?_, ?_, fun i hi => ?_⟩
  · simp only [BMD, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
    rw [auto r₂ r (by simp; omega)]; exact hr₁ r (by simp [BMD]; omega)
  · rw [rr₂ r (by simp only [BMD, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr ⊢; omega),
      rr₁]
  · rw [mm₂, auto scat_below _ ha, m₁, auto upd_other]
  · rwd_r₂
  · rwd_r₂
  · rw [mm₂, scat_other fun i _ => by omega, m₁, upd_same]
  · rw [mm₂]
    exact auto scat_at

/-! ## The inverse of the arc-sequence table -/

/-- The inverse body: address `POS + σ p`, value `p`. -/
def posBody : Stmt :=
  block [.addN 110045 120046 110049, .loadN 110044 110045, .addN 110047 120031 110044,
    .copyN 110046 110049]

/-- **The inverse table**: `POS[σ p] := p` for `p < A`, with `σ` the table at `SB` (`120046`). -/
def posTS : Stmt :=
  block [.copyN 120031 9999, .addN 9999 9999 120030] ;;
    scatS 110049 120030 120011 110047 110046 posBody

/-- The registers written by `posTS`. -/
def BPT (r : ℕ) : Bool := decide (r = 9999) || decide (r = 120031) || decide (110044 ≤ r ∧ r ≤ 110049)

attribute [grind =] BPT

theorem posTS_exec
    {σ : ℕ → ℕ} (hSB : c.nreg 120046 = SB) (hA : c.nreg 120030 = A) (h1 : c.nreg 120011 = 1)
    (hAl : c.nreg 9999 = A₀) (hseq : ∀ p, p < A → c.nmem (SB + p) = σ p) (hSA : SB + A ≤ A₀)
    (hW : A₀ + 2 * A ≤ W) (hlt : ∀ p, p < A → σ p < A)
    (hinj : ∀ p q, p < A → q < A → σ p = σ q → p = q)
    (hsurj : ∀ j, j < A → ∃ p, p < A ∧ σ p = j) :
    runs P W posTS c (8 * A + 5) c', PF BPT A₀ c c' ∧ c'.nreg 9999 = A₀ + A ∧
      c'.nreg 120031 = A₀ ∧ ∀ j, j < A → c'.nmem (A₀ + j) < A ∧ σ (c'.nmem (A₀ + j)) = j := by
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁, rm₁⟩ : runsEq P W (block [.copyN 120031 9999,
      .addN 9999 9999 120030]) c 2 c₁,
    c₁.nreg = upd (upd c.nreg 120031 A₀) 9999 (A₀ + A) ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  have hr₁ : agreesOn r c₁ c, BPT r = false := fun r hr => by
    rw [n₁]; grind
  have v31 : c₁.nreg 120031 = A₀ := by rw [n₁]; config_simp
  have v30 : c₁.nreg 120030 = A := by grind
  let J := JK c₁ (fun r => decide (r = 120031) || decide (r = 120046)) A₀
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, rr₂, mm₂, rm₂, o₂, -⟩ := scatS_exec
    (ri := 110049) (r1 := 120011)
    (B := fun r => decide (110044 ≤ r ∧ r ≤ 110047)) (by decide) (by decide) (by decide)
    (by decide) (by decide) J A₀
    (fun d d' hJ hr hm => JK.stable (rs := [110049]) (fun r hr' => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with rfl | rfl <;> decide) hJ (fun r a b => hr r a (by simpa using b)) hm) (κ := 4) (fun p => A₀ + σ p) (fun p => p) (by omega)
    (fun i d hi hJ hwd hri => by
      have g31 : d.nreg 120031 = A₀ := by rwd [hJ.1, v31]
      have g46 : d.nreg 120046 = SB := by rwd [hJ.1, show c₁.nreg 120046 = SB by grind]
      have gm : d.nmem (SB + i) = σ i := by rwd [hJ.2, m₁, hseq i hi]
      obtain ⟨d', k', e', hk', v1, v2⟩ : runsEq P W posBody d 4 d',
        d'.nreg 110047 = A₀ + σ i ∧ d'.nreg 110046 = i := by
        exec_block
        · omega
        · config_simp; rw [g31, g46, hri, gm]; grind
        · refine_rfl_3
          · config_simp; rw [g31, g46, hri, gm]
          grind
      exact ⟨d', k', e', by omega, auto exec_frameB, v1, v2⟩)
    e₁.wb_right (JK.refl _ _ _) v30 (by grind) (by omega)
  refine ⟨c₂, _, e₁ ;; e₂, by nlinarith, ⟨fun r hr => ?_, fun r hr => ?_, fun a ha => ?_,
    by grind⟩, ?_, ?_, fun j hj => ?_⟩
  · simp only [BPT, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
    rw [auto r₂ r (by simp; omega)]; exact hr₁ r (by simp [BPT]; omega)
  · rw [rr₂ r (by simp only [BPT, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr ⊢; omega),
      rr₁]
  · rw [mm₂, auto scat_below _ ha, m₁]
  · rwd_r₂
  · rwd [r₂, v31]
  · obtain ⟨p, hp, hpj⟩ := hsurj j hj
    rw [mm₂, ← hpj, auto scat_at]
    omega

end

/-! ## The table of powers -/

/-- The body of the table loop: `TB[j] := x`, `x := 2 x`, `j := j + 1`. -/
def tbBody : Stmt :=
  block [.addN 110042 120041 120042, .storeN 110042 110040, .addN 110040 110040 110040,
    .addN 120042 120042 120011]

/-- **The table of powers** `2 ^ j` for `2 ^ j ≤ A + K` at the allocator (`120041`), its length
`L = ⌈log₂ (A + K + 1)⌉` in `120042`. -/
def tbS : Stmt :=
  block [.copyN 120041 9999, .constN 120042 0, .constN 110040 1, .addN 110041 120030 120039,
      .addN 110041 110041 120011] ;;
    .whileLtN 110040 110041 tbBody ;; .instr (.addN 9999 9999 120042)

/-- The registers written by `tbS`. -/
def BTB (r : ℕ) : Bool :=
  decide (r = 9999) || decide (r = 120041) || decide (r = 120042) || decide (110040 ≤ r ∧ r ≤ 110042)

attribute [grind =] BTB

theorem clog_succ_le (x : ℕ) : Nat.clog 2 (x + 1) ≤ Nat.clog 2 x + 1 := by
  rwd [Nat.clog_le_iff_le_pow, pow_succ]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have := Nat.le_pow_clog (by norm_num : 1 < 2) x
    omega

theorem tbS_exec (hw : WordsBounded W c)
    (hA : c.nreg 120030 = A) (hK : c.nreg 120039 = K) (h1 : c.nreg 120011 = 1)
    (hAl : c.nreg 9999 = A₀) (hW : A₀ + 2 * (A + K) + 4 ≤ W) :
    runs P W tbS c (8 * Nat.clog 2 (A + K + 1) + 12) c', PF BTB A₀ c c' ∧
      c'.nreg 9999 = A₀ + Nat.clog 2 (A + K + 1) ∧ c'.nreg 120041 = A₀ ∧
      c'.nreg 120042 = Nat.clog 2 (A + K + 1) ∧
      (∀ j, j < Nat.clog 2 (A + K + 1) → c'.nmem (A₀ + j) = 2 ^ j) ∧
      A < 2 ^ Nat.clog 2 (A + K + 1) ∧ K < 2 ^ Nat.clog 2 (A + K + 1) := by
  set Lf := Nat.clog 2 (A + K + 1) with hLf
  have hLpow : A + K + 1 ≤ 2 ^ Lf := auto Nat.le_pow_clog
  have hLle : Lf ≤ A + K + 1 := by
    rwd [hLf, Nat.clog_le_iff_le_pow]
    exact (Nat.lt_two_pow_self).le
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, m₁, rr₁, rm₁⟩ : runsEq P W (block [.copyN 120041 9999,
      .constN 120042 0, .constN 110040 1, .addN 110041 120030 120039,
      .addN 110041 110041 120011]) c 5 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 120041 A₀) 120042 0) 110040 1) 110041 (A + K + 1) ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  have hr₁ : agreesOn r c₁ c, BTB r = false := fun r hr => by
    rw [n₁]; grind
  -- the loop
  let I : Config → Prop := fun d => WordsBounded W d ∧ ∃ j, d.nreg 120042 = j ∧
    d.nreg 110040 = 2 ^ j ∧ j ≤ Lf ∧ (∀ t, t < j → d.nmem (A₀ + t) = 2 ^ t) ∧
    keeps d c₁ [110040, 110042, 120042] ∧
    sameBelow A₀ d.nmem c₁.nmem ∧ d.rreg = c₁.rreg ∧ d.rmem = c₁.rmem ∧
    d.output = c₁.output
  have I₁ : I c₁ := ⟨e₁.wb_right, 0, by rw [n₁]; grind, by rw [n₁]; grind,
    Nat.zero_le _, by omega, by omega,
    by omega, rfl, rfl, rfl⟩
  obtain ⟨c₂, k₂, e₂, ⟨w₂, j, hj, hx, hjL, htab, hr₂, hm₂, rr₂, rm₂⟩, hstop, hk₂⟩ :=
    auto Exec.whileLtN_potential (W := W) (b := 110041) I
      (fun d => (Lf - d.nreg 120042) * 7) _
      fun d ⟨hwd, j, hj, hx, hjL, htab, hr, hm, rr, rm, o⟩ ht => by
        have g41 : d.nreg 120041 = A₀ := by rwd [hr, n₁]; config_simp
        have g11 : d.nreg 120011 = 1 := by grind
        have gl : d.nreg 110041 = A + K + 1 := by
          rwd [hr, n₁]; config_simp
        rw [hx, gl] at ht
        have hjl : j < Lf := by grind
        obtain ⟨d', k', e', hk', n', m', rr'⟩ : runsEq P W tbBody d 4 d',
          d'.nreg = upd (upd (upd d.nreg 110042 (A₀ + j)) 110040 (2 ^ j + 2 ^ j)) 120042 (j + 1) ∧
            d'.nmem = upd d.nmem (A₀ + j) (2 ^ j) ∧ sameRest d' d := by
          exec_block
          all_goals grind
        refine ⟨d', k', e', ⟨e'.wb_right, j + 1, by rw [n']; config_simp, ?_, by omega,
          fun t ht' => ?_, fun r a b c' => ?_, fun a ha => ?_, by grind⟩, ?_⟩
        · rw [n']; grind
        · rw [m']
          grind
        · rw [n', auto upd_other, auto upd_other, auto upd_other]; grind
        · rwd [m', upd_other]; grind
        · rw [hj, show d'.nreg 120042 = j + 1 by rw [n']; config_simp]
          omega
  -- the end of the loop
  have gl : c₂.nreg 110041 = A + K + 1 := by
    rwd [hr₂, n₁]; config_simp
  rw [hx, gl] at hstop
  have hjL' : j = Lf := by
    have : Lf ≤ j := by rw [hLf, auto Nat.clog_le_iff_le_pow]; omega
    omega
  subst hjL'
  have a9 : c₁.nreg 9999 = A₀ := by rw [n₁]; grind
  rw [show c₁.nreg 120042 = 0 by rw [n₁]; config_simp, Nat.sub_zero] at hk₂
  have g9 : c₂.nreg 9999 = A₀ := by grind
  refine ⟨_, _, e₁ ;; e₂ ;; auto Exec.addN w₂ 9999 9999 120042, by omega, ⟨fun r hr => ?_, fun r _ => ?_, fun a ha => ?_,
    by grind⟩, ?_, ?_, ?_, by grind⟩
  · grind
  · rw [rr₂, rr₁]
  · rw [hm₂ a ha, m₁]
  · config_simp; rw [hj, g9]
  · config_simp; rwd [hr₂, n₁]; config_simp
  all_goals grind
