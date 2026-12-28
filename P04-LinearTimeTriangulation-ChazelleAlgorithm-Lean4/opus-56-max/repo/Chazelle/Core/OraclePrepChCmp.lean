module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepOrd

/-!
# Lemma 3.6 (WP-H), preprocessing part 26: the comparator of the chord table

`chCmp` compares two chord records `a`, `b` (registers `30000`, `30001`) by `ChLe`: height
vertex, then the class of the left end, then (class `1`) the abscissa of the left end, by the sign
kernel.  Records `≥ K` come after, in their natural order (`chLeB`).  The chord area and `K` are in
`116000`, `116001`; the constants of the query (`120010 … 120049`) are those of a configuration
`c₀`, read through the values `qvOf c₀`.  Main result: `chCmp_ok` (the comparator contract).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

/-! ## The order -/

section Order

variable (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ)

theorem chLe_total (a b : ℕ) : ChLe P C V m a b ∨ ChLe P C V m b a := by
  grind [ChLe]

theorem chLe_trans {a b d : ℕ} (h1 : ChLe P C V m a b) (h2 : ChLe P C V m b d) :
    ChLe P C V m a d := by
  grind [ChLe]

open Classical in
/-- **The comparison of the sort**: records below `K` by `ChLe`, then the others. -/
noncomputable def chLeB (K a b : ℕ) : Bool :=
  if a < K then (if b < K then decide (ChLe P C V m a b) else true)
  else (if b < K then false else decide (a ≤ b))

attribute [grind =] chLeB

theorem chLeB_total (K a b : ℕ) : (chLeB P C V m K a b || chLeB P C V m K b a) = true := by
  grind [chLe_total]

theorem chLeB_trans (K a b d : ℕ) (h1 : chLeB P C V m K a b = true)
    (h2 : chLeB P C V m K b d = true) : chLeB P C V m K a d = true := by
  grind [chLe_trans]

end Order

/-! ## The values read from the constant registers -/

/-- The values of the query read from the constant registers of `c`. -/
def _root_.Chazelle.Config.qvOf (c : Config) : QV where
  D := c.nreg 120013
  NB := c.nreg 120014
  s := c.nreg 120015
  m := c.nreg 120016
  tIdx := c.nreg 120017
  β := c.nreg 120018
  sS := c.nreg 120021
  tv := c.nreg 120022
  hz := c.nreg 120023
  σb := c.nreg 120024
  zo := none
  A := c.nreg 120030
  POS := c.nreg 120031
  FL := c.nreg 120032
  LAB := c.nreg 120033
  DL := c.nreg 120034
  nD := c.nreg 120035
  ORD := c.nreg 120036
  RK := c.nreg 120037
  CH := c.nreg 120038
  K := c.nreg 120039
  MD := c.nreg 120040
  TB := c.nreg 120041
  L := c.nreg 120042
  CB := c.nreg 120043
  AB := c.nreg 120044
  RB := c.nreg 120045
  SB := c.nreg 120046
  LB := c.nreg 120047
  μ := c.nreg 120049

/-- The constant registers of `c` are those of the query for `qvOf c`, when they are consistent. -/
theorem qconst_qvOf {P : Polygon} {c : Config} (hn : c.nreg 120010 = P.n) (h1 : c.nreg 120011 = 1)
    (h0 : c.nreg 120012 = 0) (h2 : c.nreg 120048 = 2) (h6 : c.nreg 120028 = 6)
    (hm2 : c.nreg 120019 = 2 * c.nreg 120016) (hnW : c.nreg 120020 = 2 * c.nreg 120016 + 7)
    (hE : c.nreg 120029 = 2 * c.nreg 120016 + 6) (h25 : c.nreg 120025 = 2) :
    QConst P c.qvOf c :=
  ⟨hn, h1, h0, rfl, rfl, rfl, rfl, rfl, rfl, hm2, hnW, rfl, rfl, rfl, rfl,
    Or.inl ⟨h25, rfl⟩, h6, hE, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, h2, rfl⟩

/-- The record address `CB + 5 x` and the height of the record `x` (in `30000`). -/
def chRecA : Stmt :=
  block [.addN 116012 30000 30000, .addN 116012 116012 116012, .addN 116012 116012 30000, .addN 116012 116012 116000,
    .loadN 116010 116012]

theorem chRecA_exec {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) {CB x : ℕ}
    (h0 : c.nreg 116000 = CB) (hx : c.nreg 30000 = x) (hb : CB + 5 * x ≤ W) :
    runsEq P W chRecA c 5 c',
      FrameB (fun r => decide (r = 116012 ∨ r = 116010)) c c' ∧ c'.nreg 116012 = CB + 5 * x ∧
      c'.nreg 116010 = c.nmem (CB + 5 * x) := by
  suffices H : ∃ c' k, Exec P W chRecA c c' k ∧ k = 5 ∧ c'.nreg 116012 = CB + 5 * x ∧
      c'.nreg 116010 = c.nmem (CB + 5 * x) by
    obtain_c_3
  exec_block
  all_goals grind

/-- The record address `CB + 5 x` and the height of the record `x` (in `30001`). -/
def chRecB : Stmt :=
  block [.addN 116013 30001 30001, .addN 116013 116013 116013, .addN 116013 116013 30001, .addN 116013 116013 116000,
    .loadN 116011 116013]

theorem chRecB_exec {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) {CB x : ℕ}
    (h0 : c.nreg 116000 = CB) (hx : c.nreg 30001 = x) (hb : CB + 5 * x ≤ W) :
    runsEq P W chRecB c 5 c',
      FrameB (fun r => decide (r = 116013 ∨ r = 116011)) c c' ∧ c'.nreg 116013 = CB + 5 * x ∧
      c'.nreg 116011 = c.nmem (CB + 5 * x) := by
  suffices H : ∃ c' k, Exec P W chRecB c c' k ∧ k = 5 ∧ c'.nreg 116013 = CB + 5 * x ∧
      c'.nreg 116011 = c.nmem (CB + 5 * x) by
    obtain_c_3
  exec_block
  all_goals grind

/-- The walk edge of the left end of the record at `116012`. -/
def chWA : Stmt := block [.addN 116014 116012 120011, .loadN 116014 116014]

set_option hygiene false

local macro "obtain_c₁_8" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, ex, hk, a, b⟩ := H
    exact ⟨c₁, k₁, ex, hk, auto exec_frameB, a, b⟩))

local macro "obtain_c₂_6" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, F₂, x1, x2⟩ := xpS_exec hW hv c₁ e₁.wb_right (hq.frame F₁ ((by grind)))))

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, v⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, v⟩))

theorem chWA_exec {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) {a : ℕ}
    (ht : c.nreg 116012 = a) (h1 : c.nreg 120011 = 1) (hb : a + 1 ≤ W) :
    runsEq P W chWA c 2 c', FrameB (fun r => decide (r = 116014)) c c' ∧
      c'.nreg 116014 = c.nmem (a + 1) := by
  suffices H : ∃ c' k, Exec P W chWA c c' k ∧ k = 2 ∧ c'.nreg 116014 = c.nmem (a + 1) by
    obtain_c_11
  exec_block
  all_goals grind

/-- The walk edge of the left end of the record at `116013`. -/
def chWB : Stmt := block [.addN 116015 116013 120011, .loadN 116015 116015]

theorem chWB_exec {P : Polygon} {W : ℕ} {c : Config} (hw : WordsBounded W c) {a : ℕ}
    (ht : c.nreg 116013 = a) (h1 : c.nreg 120011 = 1) (hb : a + 1 ≤ W) :
    runsEq P W chWB c 2 c', FrameB (fun r => decide (r = 116015)) c c' ∧
      c'.nreg 116015 = c.nmem (a + 1) := by
  suffices H : ∃ c' k, Exec P W chWB c c' k ∧ k = 2 ∧ c'.nreg 116015 = c.nmem (a + 1) by
    obtain_c_11
  exec_block
  all_goals grind

/-- The class and the symbolic point of the left end of `a`, saved in `116016 … 116019`. -/
def xpA : Stmt :=
  block [.copyN 120120 116014, .copyN 120121 116010] ;;
    xpS ;; block [.copyN 116016 120122, .copyN 116017 120123, .copyN 116018 120124,
      .copyN 116019 120125]

/-- The class and the symbolic point of the left end of `b` (in `120122 …`). -/
def xpB : Stmt := block [.copyN 120120 116015, .copyN 120121 116011] ;; xpS

/-- The registers written by the comparator (besides the kernel's and `30002`). -/
def BCh (r : ℕ) : Bool := decide (116010 ≤ r ∧ r ≤ 116019) || decide (120120 ≤ r ∧ r ≤ 120128)

attribute [grind =] BCh

theorem xpA_exec {P : Polygon} {W : ℕ} (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) {c : Config} (hw : WordsBounded W c) (hq : QConst P V c) :
    runs P W xpA c 46 c',
      FrameB (fun r => decide (116016 ≤ r ∧ r ≤ 116019) || decide (120120 ≤ r ∧ r ≤ 120128)) c c' ∧
      c'.nreg 116016 = xpClass (c.nreg 116014) ∧
      (xpClass (c.nreg 116014) = 1 →
        c'.SymPtIn 116017 (xpSym C V P.n (c.nreg 116014) (c.nreg 116010))) := by
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, a0, a1⟩ : runsEq P W (block [.copyN 120120 116014, .copyN 120121 116010]) c 2 c₁,
    FrameB (fun r => decide (r = 120120 ∨ r = 120121)) c c₁ ∧
      c₁.nreg 120120 = c.nreg 116014 ∧ c₁.nreg 120121 = c.nreg 116010 := by
    suffices H : ∃ c₁ k₁, Exec P W (block [.copyN 120120 116014, .copyN 120121 116010]) c c₁ k₁ ∧
        k₁ = 2 ∧ c₁.nreg 120120 = c.nreg 116014 ∧ c₁.nreg 120121 = c.nreg 116010 by
      obtain_c₁_8
    exec_block
    grind
  obtain_c₂_6
  rw [a0] at x1 x2; obtain ⟨c₃, k₃, e₃, hk₃⟩ : runsEq P W (block [.copyN 116016 120122, .copyN 116017 120123, .copyN 116018 120124,
        .copyN 116019 120125]) c₂ 4 c₃,
    FrameB (fun r => decide (116016 ≤ r ∧ r ≤ 116019)) c₂ c₃ ∧
      c₃.nreg 116016 = c₂.nreg 120122 ∧ c₃.nreg 116017 = c₂.nreg 120123 ∧
      c₃.nreg 116018 = c₂.nreg 120124 ∧ c₃.nreg 116019 = c₂.nreg 120125 := by
    suffices H : ∃ c₃ k₃, Exec P W (block [.copyN 116016 120122, .copyN 116017 120123,
        .copyN 116018 120124, .copyN 116019 120125]) c₂ c₃ k₃ ∧ k₃ = 4 ∧
        c₃.nreg 116016 = c₂.nreg 120122 ∧ c₃.nreg 116017 = c₂.nreg 120123 ∧
        c₃.nreg 116018 = c₂.nreg 120124 ∧ c₃.nreg 116019 = c₂.nreg 120125 by
      obtain ⟨c₃, k₃, ex, hk, a, b, d, e⟩ := H
      exact ⟨c₃, k₃, ex, hk, auto exec_frameB, a, b, d, e⟩
    have w₂ := e₂.wb_right
    exec_block
    grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ?_, by omega, fun h => ?_⟩
  all_goals grind [Config.SymPtIn, xpSym]

theorem xpB_exec {P : Polygon} {W : ℕ} (hW : 4 * P.n + 8 ≤ W) {C : Chain} {V : QV}
    (hv : QVOK P C V) {c : Config} (hw : WordsBounded W c) (hq : QConst P V c) :
    runs P W xpB c 42 c', FrameB (fun r => decide (120120 ≤ r ∧ r ≤ 120128)) c c' ∧
      c'.nreg 120122 = xpClass (c.nreg 116015) ∧
      (xpClass (c.nreg 116015) = 1 →
        c'.SymPtIn 120123 (xpSym C V P.n (c.nreg 116015) (c.nreg 116011))) := by
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, a0, a1⟩ : runsEq P W (block [.copyN 120120 116015, .copyN 120121 116011]) c 2 c₁,
    FrameB (fun r => decide (r = 120120 ∨ r = 120121)) c c₁ ∧
      c₁.nreg 120120 = c.nreg 116015 ∧ c₁.nreg 120121 = c.nreg 116011 := by
    suffices H : ∃ c₁ k₁, Exec P W (block [.copyN 120120 116015, .copyN 120121 116011]) c c₁ k₁ ∧
        k₁ = 2 ∧ c₁.nreg 120120 = c.nreg 116015 ∧ c₁.nreg 120121 = c.nreg 116011 by
      obtain_c₁_8
    exec_block
    grind
  obtain_c₂_6
  rw [a0] at x1 x2; rw [a1] at x2
  refine ⟨c₂, _, e₁ ;; e₂, by omega, ?_, x1, x2⟩
  grind

/-! ## The comparator -/

/-- The decision on equal heights: by the classes, then by the abscissas (sign kernel). -/
def chDec : Stmt :=
  .ifLtN 116016 120122 (.instr (.constN 30002 1))
    (.ifLtN 120122 116016 (.instr (.constN 30002 0))
      (.ifLtN 116016 120011 (.instr (.constN 30002 1))
        (.ifLtN 120011 116016 (.instr (.constN 30002 1))
          (sgnS 0 (.regs 120123) (.regs 116017) (.regs 116017) ;;
            .instr (.subN 30002 120011 10010)))))

/-- Equal heights. -/
def chTie : Stmt := chWA ;; chWB ;; xpA ;; xpB ;; chDec

/-- Two records. -/
def chBoth : Stmt :=
  chRecA ;; chRecB ;; .ifLtN 116010 116011 (.instr (.constN 30002 1))
    (.ifLtN 116011 116010 (.instr (.constN 30002 0)) chTie)

/-- **The comparator of the chord table.** -/
def chCmp : Stmt :=
  .ifLtN 30000 116001 (.ifLtN 30001 116001 chBoth (.instr (.constN 30002 1)))
    (.ifLtN 30001 116001 (.instr (.constN 30002 0))
      (.ifLtN 30001 30000 (.instr (.constN 30002 0)) (.instr (.constN 30002 1))))

/-- The registers written by the comparator. -/
def BCmp (r : ℕ) : Bool := decide (r = 30002) || BCh r || Bk r

attribute [grind =] BCmp

theorem wr_chCmp : wr BCmp chCmp = true := by decide

theorem wrR_chCmp : wrR Bk chCmp = true := by decide

/-- The invariant of the comparator. -/
def ChCJ (c₀ : Config) (m₀ : ℕ → ℕ) (A₀ K : ℕ) (c : Config) : Prop :=
  c.nreg 116000 = c₀.qvOf.CB ∧ c.nreg 116001 = K ∧
    (agreesOn r c c₀, 120010 ≤ r → r ≤ 120049) ∧ ∀ a, a < A₀ → c.nmem a = m₀ a

theorem chCJ_stable (c₀ : Config) (m₀ : ℕ → ℕ) (A₀ K : ℕ) :
    SortR.JStable (ChCJ c₀ m₀ A₀ K) A₀ := by
  grind [SortR.JStable, ChCJ]

set_option maxHeartbeats 8000000 in
theorem chBoth_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) {C : Chain}
    {c₀ : Config} {m₀ : ℕ → ℕ} {A₀ K : ℕ} (hv : QVOK P C c₀.qvOf)
    (hq : QConst P c₀.qvOf c₀) (hrec : ∀ i, i < K → c₀.qvOf.CB + 5 * i + 2 ≤ A₀)
    (hAW : A₀ ≤ W)
    (hh : ∀ i, i < K → m₀ (c₀.qvOf.CB + 5 * i) < P.n) (htv : c₀.qvOf.tv < P.n)
    (hn : 0 < P.n) {c : Config} (hw : WordsBounded W c) (hJ : ChCJ c₀ m₀ A₀ K c)
    (hA : c.nreg 30000 < K) (hB : c.nreg 30001 < K) :
    runs P W chBoth c 480 c',
      (ChLe P C c₀.qvOf m₀ (c.nreg 30000) (c.nreg 30001) → c'.nreg 30002 = 1) ∧
      (¬ ChLe P C c₀.qvOf m₀ (c.nreg 30000) (c.nreg 30001) → c'.nreg 30002 = 0) := by
  obtain ⟨j0, j1, j2, j3⟩ := hJ
  have hra := hrec _ hA
  have hrb := hrec _ hB
  set V := c₀.qvOf with hV
  have_hW1
  set a := c.nreg 30000 with ha
  set b := c.nreg 30001 with hb
  -- the heights
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, t12⟩ := auto chRecA_exec (P := P) (x := a) hw j0 rfl
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, t13, h11⟩ := auto chRecB_exec (P := P) (CB := V.CB) (x := b) e₁.wb_right
  have hHa : c₂.nreg 116010 = chH m₀ V a := by
    grind [chH]
  have hHb : c₂.nreg 116011 = chH m₀ V b := by
    grind [chH]
  have hq₂ := auto (auto (auto hq.congr).frame).frame
  rcases lt_trichotomy (chH m₀ V a) (chH m₀ V b) with hlt | heq | hgt
  · refine ⟨_, _, e₁ ;; e₂ ;; auto .ifLtN_true _
      (Exec.constN e₂.wb_right 30002 1 hW1), by omega, by grind, fun hc => ?_⟩
    exact absurd (Or.inl hlt) hc
  · -- equal heights
    obtain ⟨c₃, k₃, e₃, hk₃, F₃, w14⟩ := auto chWA_exec (P := P) e₂.wb_right (show c₂.nreg 116012 = V.CB + 5 * a by grind) hq₂.one
    obtain ⟨c₄, k₄, e₄, hk₄, F₄, w15⟩ := auto chWB_exec (P := P) e₃.wb_right
      (by rwd [F₃.1, t13])
      (by rwd [F₃.1]; exact hq₂.one)
    have hq₄ := auto (auto hq₂.frame).frame
    obtain ⟨c₅, k₅, e₅, hk₅, F₅, x16, sA⟩ := auto xpA_exec _ hv e₄.wb_right
    rw [show c₄.nreg 116014 = chL m₀ V a by
        grind [chL]] at x16 sA; rw [show c₄.nreg 116010 = chH m₀ V a by
                            grind] at sA
    have hq₅ := auto hq₄.frame
    obtain ⟨c₆, k₆, e₆, hk₆, F₆, x22, sB⟩ := auto xpB_exec _ hv e₅.wb_right
    rw [show c₅.nreg 116015 = chL m₀ V b by
        grind [chL]] at x22 sB; rw [show c₅.nreg 116011 = chH m₀ V b by
                             grind] at sB
    have x16' : c₆.nreg 116016 = xpClass (chL m₀ V a) := by grind
    have sA' : xpClass (chL m₀ V a) = 1 →
        c₆.SymPtIn 116017 (xpSym C V P.n (chL m₀ V a) (chH m₀ V a)) := fun h => by
      have := sA h
      unfold Config.SymPtIn at this ⊢
      split at this <;> grind <;> omega
    have w₆ := e₆.wb_right
    have one₆ := (auto hq₅.frame).one
    have hTie : ∀ c' k, Exec P W chDec c₆ c' k →
        ∃ k', Exec P W chBoth c c' k' ∧ k' = k₁ + k₂ + k₃ + k₄ + k₅ + k₆ + k + 4 := by
      intro c' k ex
      exact ⟨_, e₁ ;; e₂ ;; auto .ifLtN_false _ (auto .ifLtN_false _
        (e₃ ;; e₄ ;; e₅ ;; e₆ ;; ex)), by omega⟩
    rcases lt_trichotomy (xpClass (chL m₀ V a)) (xpClass (chL m₀ V b)) with g | g | g
    · obtain ⟨k'⟩ := hTie _ _ (auto .ifLtN_true _
        (Exec.constN w₆ 30002 1 hW1))
      grind [ChLe]
    · by_cases g1 : xpClass (chL m₀ V a) = 1
      · -- the abscissas
        have la := xpSym_lt (C := C) (w := chL m₀ V a) hn htv (hh a hA)
        obtain ⟨c₇, k₇, e₇, hk₇⟩ := sgnS_exec hG (by omega) 0 (by norm_num)
          (.regs 120123) (.regs 116017) (.regs 116017) c₆ w₆ (by decide) (by decide) (by decide)
          (auto sB) (sA' g1) (sA' g1) (xpSym_lt hn htv (hh b hB)) la la
        obtain ⟨k', ex', hk'⟩ := hTie _ _ (auto .ifLtN_false _
          (auto .ifLtN_false _ (auto .ifLtN_false _
            (auto .ifLtN_false _ (e₇ ;; Exec.subN e₇.wb_right 30002 120011 10010)))))
        refine ⟨_, k', ex', by omega, ?_, ?_⟩
        all_goals grind [ChLe, SignTest, xpX']
      · -- the classes `0` and `2`
        have hc1 : xpClass (chL m₀ V a) < 1 ∨ 1 < xpClass (chL m₀ V a) := by omega
        have hok : ChLe P C V m₀ a b := auto Or.inr
        rcases hc1 with hc1 | hc1
        · obtain ⟨k'⟩ := hTie _ _ (auto .ifLtN_false _
            (auto .ifLtN_false _ (auto .ifLtN_true _
              (Exec.constN w₆ 30002 1 hW1))))
          grind
        · obtain ⟨k'⟩ := hTie _ _ (auto .ifLtN_false _
            (auto .ifLtN_false _ (auto .ifLtN_false _
              (auto .ifLtN_true _ (Exec.constN w₆ 30002 1 hW1)))))
          grind
    · obtain ⟨k', ex', hk'⟩ := hTie _ _ (auto .ifLtN_false _
        (auto .ifLtN_true _ (Exec.constN w₆ 30002 0 (Nat.zero_le _))))
      refine ⟨_, k', ex', by omega, fun hc => ?_, by grind⟩
      grind [ChLe]
  · refine ⟨_, _, e₁ ;; e₂ ;; auto .ifLtN_false _
      (auto .ifLtN_true _ (Exec.constN e₂.wb_right 30002 0 (Nat.zero_le _))),
      by omega, fun hc => ?_, by grind⟩
    grind [ChLe]

theorem chCmp_ok {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) {C : Chain}
    {c₀ : Config} {m₀ : ℕ → ℕ} {A₀ K : ℕ} (hv : QVOK P C c₀.qvOf)
    (hq : QConst P c₀.qvOf c₀) (hrec : ∀ i, i < K → c₀.qvOf.CB + 5 * i + 2 ≤ A₀)
    (hAW : A₀ ≤ W)
    (hh : ∀ i, i < K → m₀ (c₀.qvOf.CB + 5 * i) < P.n) (htv : c₀.qvOf.tv < P.n)
    (hn : 0 < P.n) :
    SortR.CmpOK P W chCmp {bSign, bOPrep, bOQuery} (ChCJ c₀ m₀ A₀ K)
      (chLeB P C c₀.qvOf m₀ K) 500 := by
  intro c hw hJ
  obtain ⟨j0, j1, j2, j3⟩ := hJ
  set V := c₀.qvOf with hV
  suffices H : ∃ c' k, Exec P W chCmp c c' k ∧ k ≤ 500 ∧
      c'.nreg 30002 = (if chLeB P C V m₀ K (c.nreg 30000) (c.nreg 30001) then 1 else 0) by
    obtain ⟨c', k, ex, hk⟩ := H
    have f := exec_frameB ex wr_chCmp
    have fr := WalkKey.exec_rframe ex wrR_chCmp
    grind [ChCJ]
  set a := c.nreg 30000 with ha
  set b := c.nreg 30001 with hb
  unfold chCmp chLeB
  by_cases hA : a < K
  · rw [ite_eq_left hA]
    by_cases hB : b < K
    · rw [ite_eq_left hB]
      obtain ⟨c', k, ex, hk⟩ := chBoth_exec hG hW hv hq hrec hAW hh htv hn hw
        ⟨j0, j1, j2, j3⟩ hA hB
      refine ⟨c', _, auto .ifLtN_true _ (auto .ifLtN_true),
        by omega, ?_⟩
      grind
    · exact ⟨_, _, auto .ifLtN_true _ (auto .ifLtN_false _
        (auto Exec.constN hw 30002 1)), by grind⟩
  · rw [ite_eq_right hA]
    by_cases hB : b < K
    · exact ⟨_, _, auto .ifLtN_false _ (auto .ifLtN_true _
        (Exec.constN hw 30002 0 (Nat.zero_le _))), by grind⟩
    · rw [ite_eq_right hB]
      by_cases hba : b < a
      · exact ⟨_, _, auto .ifLtN_false _ (auto .ifLtN_false _
          (.ifLtN_true hba (Exec.constN hw 30002 0 (Nat.zero_le _)))), by grind⟩
      · exact ⟨_, _, auto .ifLtN_false _ (auto .ifLtN_false _
          (.ifLtN_false hba (auto Exec.constN hw 30002 1))), by grind⟩
