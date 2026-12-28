module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamXp

/-!
# Lemma 3.6 (WP-H), RAM part 9: binary search with a stored table of powers

The binary search of `SearchR` builds its table of powers `2 ^ j` in fresh memory.  The query of
Lemma 3.6 writes no memory (its precondition does not place its structure below the allocator),
so it searches with the table stored by the preprocessing: `tsearch rT rL cmp` takes the table
base and length from the registers `rT`, `rL` and runs the lifting loop `SearchR.liftLoop`.

Main result: `tsearch_exec` (the partition point in `lr 105`, no memory written, the allocator
unchanged).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK SearchR WalkKey

@[expose] public section

variable {P : Polygon} {W κ rT rL T L : ℕ}

/-- Initialise the lifting from the stored table (`rT` base, `rL` length). -/
def tsInit (rT rL : ℕ) : Stmt :=
  block [.constN 50106 1, .copyN 50109 rT, .constN 50105 0, .constN 50115 0, .copyN 50112 rL]

/-- **The search with a stored table.** -/
def tsearch (rT rL : ℕ) (cmp : Stmt) : Stmt := tsInit rT rL ;; liftLoop cmp

/-- **The search with a stored table.**  From a configuration satisfying `J` with the items
`lr 104 = n` at `lr 103` (below the table), the table of the powers `2 ^ j`, `j < L`, at `T`
(`n < 2 ^ L`), the search leaves the partition point `t ≤ n` in `lr 105`. -/
theorem tsearch_exec {cmp : Stmt} {Bc : Finset ℕ} {J : Config → Prop}
    {pr : ℕ → Bool} (hcmp : PredOK P W cmp Bc J pr κ) (hB : bLocate ∉ Bc)
 (hrT5 : bandOf rT ≠ bLocate) (hrL5 : bandOf rL ≠ bLocate)
    {c : Config} (hw : WordsBounded W c) (hJ : J c) (hJs : JStableL J T)
    (hrT : c.nreg rT = T) (hrL : c.nreg rL = L) (htab : ∀ j, j < L → c.nmem (T + j) = 2 ^ j)
    (hbig : c.nreg 50104 < 2 ^ L) (hA : c.nreg 50103 + c.nreg 50104 ≤ T) (hTW : T + L ≤ W)
    (hmono : ∀ i j, i ≤ j → j < c.nreg 50104 → pr (c.nmem (c.nreg 50103 + j)) = true →
      pr (c.nmem (c.nreg 50103 + i)) = true) (hW1 : 1 ≤ W) :
    runs P W (tsearch rT rL cmp) c ((κ + 15) * L + 7) c', J c' ∧
      LocL Bc T c c' ∧ c'.nmem = c.nmem ∧ c'.nreg ALLOC = c.nreg ALLOC ∧
      c'.nreg 50105 ≤ c.nreg 50104 ∧
      (∀ j, j < c'.nreg 50105 → pr (c.nmem (c.nreg 50103 + j)) = true) ∧
      (c'.nreg 50105 < c.nreg 50104 → pr (c.nmem (c.nreg 50103 + c'.nreg 50105)) = false) := by
  set A := c.nreg 50103 with hAdef
  set n := c.nreg 50104 with hndef
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (tsInit rT rL) c 5 c₁,
    (c₁.nreg 50106 = 1 ∧ c₁.nreg 50109 = T ∧ c₁.nreg 50105 = 0 ∧ c₁.nreg 50115 = 0 ∧
        c₁.nreg 50112 = L ∧
        keeps c₁ c [50106, 50109, 50105, 50115, 50112] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block
    · omega
    · omega
    · omega
    · refine ⟨rfl, by config_simp, ?_, by config_simp, by config_simp, ?_, fun r h1 h2 h3 h4 h5 => ?_,
        rfl, rfl, rfl, rfl⟩
      · grind
      · ((try simp only [Machine.upd_apply]); grind)
      · upd_solve
  obtain ⟨o₁, t₁, s₁, z₁, i₁, r₁, m₁, rr₁, rm₁, out₁⟩ := q
  have sl₁ : SLL T c c₁ := ⟨by grind,
    rr₁, by grind, rm₁, out₁⟩
  have I₁ : LiftInv W J Bc T c c₁ pr A n L c₁ :=
    { wb := e₁.wb_right, hJ := hJs c c₁ hJ sl₁.1 sl₁.2.1 sl₁.2.2.1 sl₁.2.2.2.1 sl₁.2.2.2.2,
      loc := (LocL.refl Bc T c).sl sl₁,
      rA := by grind,
      rn := by grind,
      one := o₁, rT := t₁, zero := z₁, mem := rfl, alloc := rfl, iL := by omega,
      posn := by omega, tab := by grind,
      bA := hA, bT := hTW, pre := by omega,
      post := (by grind) }
  obtain ⟨c₂, k₂, e₂, I₂, hk₂, hfin⟩ := auto liftLoop_inv
  rw [i₁] at hk₂
  refine ⟨c₂, _, e₁ ;; e₂, by omega, I₂.hJ, I₂.loc, by rw [I₂.mem, m₁], ?_, I₂.posn, I₂.pre,
    hfin⟩
  rwd [I₂.alloc, r₁]

/-! ## The search predicate on the chords -/

section Chord
variable (m : ℕ → ℕ) (V : QV)

/-- The height vertex of chord record `i`. -/
def chH (i : ℕ) : ℕ := m (V.CB + 5 * i)
/-- The walk edge of the left end of chord record `i`. -/
def chL (i : ℕ) : ℕ := m (V.CB + 5 * i + 1)
/-- The walk edge of the right end of chord record `i`. -/
def chR (i : ℕ) : ℕ := m (V.CB + 5 * i + 2)
/-- The chord at position `q` of the sorted chord table. -/
def chAt (q : ℕ) : ℕ := m (V.CH + q)

end Chord

open Classical in
/-- **The search predicate** on the chord record `i`: below the height of the ray, or at it and
before the origin (the right end not ahead, rightwards; the left end behind, leftwards). -/
noncomputable def chPr (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (i < V.K ∧ (chH m V i < V.hz ∨ (chH m V i = V.hz ∧
    (if V.σb = 1 then ¬ EndGtZ P C V (chR m V i) V.hz else EndLtZ P C V (chL m V i) V.hz))))

/-- **The search predicate procedure** (item in `lr 100`, bit in `lr 102`). -/
def chordPr : Stmt :=
  .ifLtN 50100 120039
    (t5 120130 50100 120043 ;;
      block [.loadN 120131 120130, .addN 120130 120130 120011, .loadN 120132 120130,
          .addN 120130 120130 120011, .loadN 120133 120130] ;;
        .ifLtN 120131 120023 (.instr (.constN 50102 1))
          (.ifLtN 120023 120131 (.instr (.constN 50102 0))
            (.ifLtN 120024 120011
              (block [.copyN 120120 120132, .copyN 120121 120023] ;;
                ltZS ;; .instr (.copyN 50102 120128))
              (block [.copyN 120120 120133, .copyN 120121 120023] ;;
                gtZS ;; .instr (.subN 50102 120011 120128)))))
    (.instr (.constN 50102 0))

/-- The registers written by `chordPr`. -/
def BP (r : ℕ) : Bool := BX2 r || decide (120120 ≤ r ∧ r ≤ 120133) || decide (r = 50102)

attribute [grind =] chPr BP

theorem wr_chordPr : wr BP chordPr = true := by decide

/-- The invariant of the chord search: the constants, and the memory below the table. -/
def ChJ (P : Polygon) (V : QV) (T : ℕ) (m₀ : ℕ → ℕ) (c : Config) : Prop :=
  QConst P V c ∧ ∀ a, a < T → c.nmem a = m₀ a

theorem chJ_stable (P : Polygon) (V : QV) (T : ℕ) (m₀ : ℕ → ℕ) : JStableL (ChJ P V T m₀) T := by
  intro c c' h hr _ hm _ _
  refine ⟨h.1.congr fun r h1 h2 => hr r ?_ (by unfold ALLOC; omega), fun a ha => (hm a ha).trans (h.2 a ha)⟩
  unfold bandOf bLocate; omega

open Classical in
/-- **The search predicate procedure meets the contract of the binary search.** -/
theorem chordPr_ok (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) {C : Chain}
    {V : QV} (hv : QVOK P C V) (htv : V.tv < P.n) {m₀ : ℕ → ℕ}
    (hKT : ∀ i, i < V.K → V.CB + 5 * i + 2 < T) (hTW : T ≤ W) :
    PredOK P W chordPr {bSign, bOQuery} (ChJ P V T m₀) (chPr P C V m₀) 700 := by
  intro c hw ⟨hq, hm⟩
  suffices H : ∃ c' k, Exec P W chordPr c c' k ∧ k ≤ 700 ∧
      c'.nreg 50102 = (if chPr P C V m₀ (c.nreg 50100) then 1 else 0) by
    obtain ⟨c', k, ex, hk, hv'⟩ := H
    have fb := exec_frameB ex wr_chordPr
    have hBP : ∀ r, BP r = true → bandOf r ∈ ({bSign, bOQuery} : Finset ℕ) ∨ r = 50102 := by
      grind
    refine ⟨c', k, ex, hk, ⟨auto hq.frame, by grind⟩,
      hv', by grind, fun r h1 => exec_rframe ex (B := Bk) (by decide) r ?_,
      fb.2.2.1, fb.2.2.2.1, fb.2.2.2.2⟩
    all_goals grind
  obtain ⟨i, hi⟩ : ∃ i, c.nreg 50100 = i := by grind
  rw [hi]
  by_cases hiK : i < V.K
  swap
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 50102 0
    refine ⟨c₁, _, .ifLtN_false (by rw [hi, hq.K]; omega) e₁, by omega, ?_⟩
    grind
  obtain ⟨c₁, e₁, v₁, r₁, m₁, -⟩ := auto t5_exec (P := P) (rd := 120130) (rs := 50100) (rb := 120043)
    _ _ c hw (by rw [hi, hq.CB]; grind)
  rw [hi, hq.CB] at v₁
  obtain ⟨c₂, k₂, e₂, hk₂, v₂⟩ : runsEq P W (block [.loadN 120131 120130,
      .addN 120130 120130 120011, .loadN 120132 120130, .addN 120130 120130 120011,
      .loadN 120133 120130]) c₁ 5 c₂,
    (c₂.nreg 120131 = chH m₀ V i ∧ c₂.nreg 120132 = chL m₀ V i ∧ c₂.nreg 120133 = chR m₀ V i ∧
        (agreesOn r c₂ c₁, r < 120130 ∨ 120133 < r) ∧ c₂.nmem = c₁.nmem) := by
    have w₁ := e₁.wb_right
    have one₁ : c₁.nreg 120011 = 1 := by rwd [r₁, hq.one]
    exec_block
    all_goals grind [chL, chH, chR]
  obtain ⟨x131, x132⟩ := v₂
  have hq₂ : QConst P V c₂ := auto hq.congr
  have ex₀ : Exec P W (t5 120130 50100 120043 ;; block [.loadN 120131 120130,
      .addN 120130 120130 120011, .loadN 120132 120130, .addN 120130 120130 120011,
      .loadN 120133 120130]) c c₂ (4 + k₂) := e₁ ;; e₂
  have hpr : chPr P C V m₀ i = decide (chH m₀ V i < V.hz ∨ (chH m₀ V i = V.hz ∧
      (if V.σb = 1 then ¬ EndGtZ P C V (chR m₀ V i) V.hz else EndLtZ P C V (chL m₀ V i) V.hz))) := by
    grind
  rw [hpr]
  have w₂ := e₂.wb_right
  by_cases hlt : chH m₀ V i < V.hz
  · obtain ⟨c₃, e₃, v₃, -⟩ := auto const_exec (P := P) w₂ 50102 1
    refine ⟨c₃, _, .ifLtN_true (by rw [hi, hq.K]; omega) (e₁ ;; e₂ ;;
      .ifLtN_true (by rw [x131, hq₂.hz]; omega) e₃), by omega, ?_⟩
    grind
  by_cases hgt : V.hz < chH m₀ V i
  · obtain ⟨c₃, e₃, v₃, -⟩ := auto const_exec (P := P) w₂ 50102 0
    refine ⟨c₃, _, .ifLtN_true (by rw [hi, hq.K]; omega) (e₁ ;; e₂ ;;
      .ifLtN_false (by rw [x131, hq₂.hz]; omega) (.ifLtN_true (by rw [x131, hq₂.hz]; omega)
        e₃)), by omega, ?_⟩
    grind
  have heq : chH m₀ V i = V.hz := by omega
  by_cases hσ : V.σb < 1
  · -- leftwards: the left end is behind
    obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ : runsEq P W (block [.copyN 120120 120132,
        .copyN 120121 120023]) c₂ 2 c₃,
      (c₃.nreg 120120 = chL m₀ V i ∧
          c₃.nreg 120121 = V.hz ∧ keeps c₃ c₂ [120120, 120121]) := by
      exec_block_rfl_2
    obtain ⟨x120, x121, r₃⟩ := v₃
    obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto ltZS_exec hG _ hv htv c₃ e₃.wb_right (auto hq₂.congr)
      (by rw [x121]; exact hv.hz_lt)
    obtain ⟨c₅, e₅, v₅, -⟩ := copy_exec (P := P) e₄.wb_right 50102 120128
    refine ⟨c₅, _, .ifLtN_true (by rw [hi, hq.K]; omega) (e₁ ;; e₂ ;;
      .ifLtN_false (by rw [x131, hq₂.hz]; omega) (.ifLtN_false (by rw [x131, hq₂.hz]; omega)
        (.ifLtN_true (by rw [hq₂.σb, hq₂.one]; omega) (e₃ ;; e₄ ;; e₅)))), by omega, ?_⟩
    grind
  · -- rightwards: the right end is not ahead
    obtain ⟨c₃, k₃, e₃, hk₃, v₃⟩ : runsEq P W (block [.copyN 120120 120133,
        .copyN 120121 120023]) c₂ 2 c₃,
      (c₃.nreg 120120 = chR m₀ V i ∧
          c₃.nreg 120121 = V.hz ∧ keeps c₃ c₂ [120120, 120121]) := by
      exec_block_rfl_2
    obtain ⟨x120, x121, r₃⟩ := v₃
    obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄⟩ := auto gtZS_exec hG _ hv htv c₃ e₃.wb_right (auto hq₂.congr)
      (by rw [x121]; exact hv.hz_lt)
    obtain ⟨c₅, e₅, v₅, -⟩ : ∃ c₅, Exec P W (.instr (.subN 50102 120011 120128)) c₄ c₅ 1 ∧
        c₅.nreg 50102 = c₄.nreg 120011 - c₄.nreg 120128 ∧ True :=
      ⟨_, Exec.subN e₄.wb_right _ _ _, by config_simp, trivial⟩
    refine ⟨c₅, _, .ifLtN_true (by rw [hi, hq.K]; omega) (e₁ ;; e₂ ;;
      .ifLtN_false (by rw [x131, hq₂.hz]; omega) (.ifLtN_false (by rw [x131, hq₂.hz]; omega)
        (.ifLtN_false (by rw [hq₂.σb, hq₂.one]; omega) (e₃ ;; e₄ ;; e₅)))), by omega, ?_⟩
    rw [v₅, show c₄.nreg 120011 = 1 by
        rwd [f₄.1, r₃, hq₂.one], x120, x121] at *
    have hσ' : V.σb = 1 := by have := hv.σb_le; omega
    grind
