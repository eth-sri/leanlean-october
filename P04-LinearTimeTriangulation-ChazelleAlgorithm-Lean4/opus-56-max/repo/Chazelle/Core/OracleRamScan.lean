module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleHitSem

/-!
# Lemma 3.6 (WP-H), RAM part 3: the constants of the query, and the scan of one walk edge

The query program keeps its constants in the registers `120010 … 120049` (`QConst`, for the
values `QV`); every kernel writes only registers `≥ 120050` (and the kernel bands), so the
constants survive (`QConst.congr`).

`wstep` scans the walk edge `w` (register `120070`): a tour edge `w = i + 6` (`i < 2 m`) is the
chain edge `tci i` (computed from `u = (sideS + i) mod 2m`), tested by `edgeT`; box and slit
edges are skipped.  `wstep_exec`: the new best is `wupd`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

/-! ## The constants -/

variable {P : Polygon} {c c' : Config} {C : Chain}

/-- **The values of the constants of the query.** -/
structure QV where
  /-- The chain descriptor. -/
  D : ℕ
  /-- The normal-form handle. -/
  NB : ℕ
  /-- Start of the chain. -/
  s : ℕ
  /-- Number of edges. -/
  m : ℕ
  /-- Top index. -/
  tIdx : ℕ
  /-- Orientation bit. -/
  β : ℕ
  /-- `sideS`. -/
  sS : ℕ
  /-- Index in `Q` of the top vertex. -/
  tv : ℕ
  /-- Height vertex of the ray. -/
  hz : ℕ
  /-- Direction bit. -/
  σb : ℕ
  /-- The origin (`none`: box). -/
  zo : Option Point
  /-- Number of arcs. -/
  A : ℕ
  /-- Base of the inverse sequence table. -/
  POS : ℕ
  /-- Base of the `D*` flags. -/
  FL : ℕ
  /-- Base of the labels. -/
  LAB : ℕ
  /-- Base of the `D*` list. -/
  DL : ℕ
  /-- Length of the `D*` list. -/
  nD : ℕ
  /-- Base of the nodes sorted by label. -/
  ORD : ℕ
  /-- Base of the ranks. -/
  RK : ℕ
  /-- Base of the sorted chords. -/
  CH : ℕ
  /-- Number of chords. -/
  K : ℕ
  /-- Model descriptor. -/
  MD : ℕ
  /-- Table of powers. -/
  TB : ℕ
  /-- Its length. -/
  L : ℕ
  /-- Chord area. -/
  CB : ℕ
  /-- Arc area. -/
  AB : ℕ
  /-- Region area. -/
  RB : ℕ
  /-- Sequence table. -/
  SB : ℕ
  /-- List area. -/
  LB : ℕ
  /-- Number of nodes of the book. -/
  μ : ℕ

/-- **The constants of the query in the registers `120010 … 120049`.** -/
structure QConst (P : Polygon) (V : QV) (c : Config) : Prop where
  n : c.nreg 120010 = P.n
  one : c.nreg 120011 = 1
  zero : c.nreg 120012 = 0
  D : c.nreg 120013 = V.D
  NB : c.nreg 120014 = V.NB
  s : c.nreg 120015 = V.s
  m : c.nreg 120016 = V.m
  tIdx : c.nreg 120017 = V.tIdx
  β : c.nreg 120018 = V.β
  twoM : c.nreg 120019 = 2 * V.m
  nW : c.nreg 120020 = 2 * V.m + 7
  sS : c.nreg 120021 = V.sS
  tv : c.nreg 120022 = V.tv
  hz : c.nreg 120023 = V.hz
  σb : c.nreg 120024 = V.σb
  org : OriginOK P c V.zo
  six : c.nreg 120028 = 6
  tEnd : c.nreg 120029 = 2 * V.m + 6
  A : c.nreg 120030 = V.A
  POS : c.nreg 120031 = V.POS
  FL : c.nreg 120032 = V.FL
  LAB : c.nreg 120033 = V.LAB
  DL : c.nreg 120034 = V.DL
  nD : c.nreg 120035 = V.nD
  ORD : c.nreg 120036 = V.ORD
  RK : c.nreg 120037 = V.RK
  CH : c.nreg 120038 = V.CH
  K : c.nreg 120039 = V.K
  MD : c.nreg 120040 = V.MD
  TB : c.nreg 120041 = V.TB
  L : c.nreg 120042 = V.L
  CB : c.nreg 120043 = V.CB
  AB : c.nreg 120044 = V.AB
  RB : c.nreg 120045 = V.RB
  SB : c.nreg 120046 = V.SB
  LB : c.nreg 120047 = V.LB
  two : c.nreg 120048 = 2
  μ : c.nreg 120049 = V.μ

/-- The constants survive a statement that does not write the registers `120010 … 120049`. -/
theorem QConst.congr {V : QV} (h : QConst P V c)
    (hr : agreesOn r c' c, 120010 ≤ r → r ≤ 120049) : QConst P V c' := by
  have g : ∀ r, 120010 ≤ r → r ≤ 120049 → ∀ v, c.nreg r = v → c'.nreg r = v :=
    by grind
  exact ⟨auto g _ _ _ _ h.n, auto g _ _ _ _ h.one,
    auto g _ _ _ _ h.zero, auto g _ _ _ _ h.D,
    auto g _ _ _ _ h.NB, auto g _ _ _ _ h.s,
    auto g _ _ _ _ h.m, auto g _ _ _ _ h.tIdx,
    auto g _ _ _ _ h.β, auto g _ _ _ _ h.twoM,
    auto g _ _ _ _ h.nW, auto g _ _ _ _ h.sS,
    auto g _ _ _ _ h.tv, auto g _ _ _ _ h.hz,
    auto g _ _ _ _ h.σb,
    auto originOK_congr _ h.org,
    auto g _ _ _ _ h.six, auto g _ _ _ _ h.tEnd,
    auto g _ _ _ _ h.A, auto g _ _ _ _ h.POS,
    auto g _ _ _ _ h.FL, auto g _ _ _ _ h.LAB,
    auto g _ _ _ _ h.DL, auto g _ _ _ _ h.nD,
    auto g _ _ _ _ h.ORD, auto g _ _ _ _ h.RK,
    auto g _ _ _ _ h.CH, auto g _ _ _ _ h.K,
    auto g _ _ _ _ h.MD, auto g _ _ _ _ h.TB,
    auto g _ _ _ _ h.L, auto g _ _ _ _ h.CB,
    auto g _ _ _ _ h.AB, auto g _ _ _ _ h.RB,
    auto g _ _ _ _ h.SB, auto g _ _ _ _ h.LB,
    auto g _ _ _ _ h.two, auto g _ _ _ _ h.μ⟩

/-- A statement whose written registers (natural and real) lie outside `120010 … 120049`. -/
theorem QConst.frame {V : QV} {B : ℕ → Bool} (h : QConst P V c)
    (hf : FrameB B c c') (hB : ∀ r, 120010 ≤ r → r ≤ 120049 → B r = false) : QConst P V c' :=
  auto h.congr

/-- **The facts about the values** used by the scan. -/
structure QVOK (P : Polygon) (C : Chain) (V : QV) : Prop where
  CQ : C.P = P.sheared
  s : V.s = C.s
  m : V.m = C.m
  sS : V.sS = C.sideS C.sideBeta
  hz_lt : V.hz < P.n
  σb_le : V.σb ≤ 1
  s_lt : V.s < P.n

/-- The edge test's constants from the query's. -/
theorem QConst.econst {V : QV} (h : QConst P V c)
    (hv : QVOK P C V) : EConst P V.s V.hz V.σb V.zo c :=
  ⟨h.n, h.one, h.two, h.s, h.hz, h.σb, hv.σb_le, h.org, hv.s_lt, hv.hz_lt⟩

/-! ## One walk edge -/

/-- **The scan of walk edge `w`** (register `120070`). -/
def wstep : Stmt :=
  .ifLtN 120070 120028 .skip
    (.ifLtN 120070 120029
      (block [.subN 120071 120070 120028, .addN 120071 120071 120021] ;;
        modSub 120071 120019 ;;
          .ifLtN 120071 120016 (.instr (.copyN 120060 120071))
                  (block [.subN 120060 120019 120011, .subN 120060 120060 120071]) ;;
            edgeT)
      .skip)

/-- The registers written by `wstep`. -/
def BW (r : ℕ) : Bool := BE r || decide (r = 120071) || decide (r = 120060)

attribute [grind =] BW

theorem wr_wstep : wr BW wstep = true := by decide

theorem BW_const (r : ℕ) (h1 : 120010 ≤ r) (h2 : r ≤ 120049) : BW r = false := by
  grind

open Classical in
/-- **The new best after walk edge `w`.** -/
noncomputable def wupd (Q : Polygon) (C : Chain) (s hz : ℕ) (σ : ℝ) (zo : Option Point)
    (best : Option ℕ) (w : ℕ) : Option ℕ :=
  if 6 ≤ w ∧ w < 2 * C.m + 6 then upd1 Q s hz σ zo best (tci C (w - 6)) else best

theorem wstep_exec {W : ℕ} (hG : P.GoodEnv) (hW : 4 * P.n + 8 ≤ W)
    (hD : P.sheared.DistinctHeights) {V : QV} (hv : QVOK P C V) (c : Config)
    (hw : WordsBounded W c) (hq : QConst P V c) (hb : BestOK P.n V.s V.m c) :
    runs P W wstep c 1120 c', FrameB BW c c' ∧ BestOK P.n V.s V.m c' ∧
      bestOf c' = wupd P.sheared C V.s V.hz (sgnOf V.σb) V.zo (bestOf c) (c.nreg 120070) := by
  have_hmn
  suffices H : ∃ c' k, Exec P W wstep c c' k ∧ k ≤ 1120 ∧ BestOK P.n V.s V.m c' ∧
      bestOf c' = wupd P.sheared C V.s V.hz (sgnOf V.σb) V.zo (bestOf c) (c.nreg 120070) by
    obtain ⟨c', k, ex, hk, hb', hv'⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_wstep, hb', hv'⟩
  set w := c.nreg 120070 with hw_def
  by_cases h6 : w < 6
  · refine ⟨c, _, .ifLtN_true (by grind [QConst.six]) (.skip hw), by omega, hb, ?_⟩
    unfold wupd; grind
  by_cases hE : w < 2 * C.m + 6
  swap
  · refine ⟨c, _, .ifLtN_false (by grind [QConst.six])
      (.ifLtN_false (by grind [QVOK.m, QConst.tEnd]) (.skip hw)), by omega, hb, ?_⟩
    unfold wupd; grind
  -- the tour edge `i = w - 6`
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, r₁⟩ : runsEq P W (block [.subN 120071 120070 120028, .addN 120071 120071 120021]) c 2 c₁,
    c₁.nreg 120071 = w - 6 + V.sS ∧ keeps c₁ c [120071] := by
    exec_block
    · config_simp; rw [hq.six, hq.sS, hv.sS]
      have := C.sideS_lt C.sideBeta; omega
    grind [QConst.six, QConst.sS]
  have_hsS
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, r₂, -⟩ := auto modSub_exec (P := P) (r := 120071) (nr := 120019)
    _ c₁ e₁.wb_right (by grind [QVOK.m, QConst.twoM])
  rwd [v₁, r₁, hq.twoM, hv.m] at v₂
  have htj : c₂.nreg 120071 = tj C (w - 6) := by
    grind [QVOK.sS, tj]
  have hu := tj_lt C (w - 6)
  have R₂ : keeps c₂ c [120071] := by grind
  -- the chain edge
  obtain ⟨c₃, k₃, e₃, hk₃⟩ : runs P W (.ifLtN 120071 120016 (.instr (.copyN 120060 120071))
        (block [.subN 120060 120019 120011, .subN 120060 120060 120071])) c₂ 4 c₃,
    c₃.nreg 120060 = tci C (w - 6) ∧ keeps c₃ c₂ [120060] := by
    have hm2 : c₂.nreg 120016 = C.m := by grind [QConst.m, QVOK.m]
    by_cases hlt : tj C (w - 6) < C.m
    · refine_auto
    · have w₂ := e₂.wb_right
      obtain ⟨c₃, k₃, e₃, hk₃, v₃, r₃⟩ : runsEq P W (block [.subN 120060 120019 120011, .subN 120060 120060 120071]) c₂ 2 c₃,
        c₃.nreg 120060 = 2 * C.m - 1 - tj C (w - 6) ∧
          keeps c₃ c₂ [120060] := by
        exec_block
        grind [QConst.one, QVOK.m, QConst.twoM]
      refine ⟨c₃, _, auto .ifLtN_false, by omega, ?_, r₃⟩
      grind [tci]
  obtain ⟨c₄, k₄, e₄, hk₄, -, hb₄, v₄⟩ := auto edgeT_exec hG _ hD c₃ e₃.wb_right
    ((hq.congr (by grind)).econst hv) (by grind [tci])
    (by grind [tci, QVOK.m]) (show BestOK P.n V.s V.m c₃ by
      grind [BestOK])
  have hbo₃ : bestOf c₃ = bestOf c := by
    grind [bestOf]
  refine ⟨c₄, _, .ifLtN_false (by grind [QConst.six])
    (.ifLtN_true (by grind [QVOK.m, QConst.tEnd]) (e₁ ;; e₂ ;; e₃ ;; e₄)),
    by omega, hb₄, ?_⟩
  grind [wupd]

/-! ## The semantic context -/

/-- **The geometric context of the scan**: the ray from `z` at the height of vertex `hz`, in
direction `σ = sgnOf σb`, the origin data `zo` of the registers. -/
structure SemOK (P : Polygon) (C : Chain) (V : QV) (z : Point) : Prop where
  hv : QVOK P C V
  hD : P.sheared.DistinctHeights
  zy : z.2 = (P.sheared.vtx V.hz).2
  σ : sgnOf V.σb = 1 ∨ sgnOf V.σb = -1
  zo : ZoOK C (sgnOf V.σb) z V.zo

/-- **One walk edge, semantically.** -/
theorem wupd_step {V : QV} {z : Point} (hs : SemOK P C V z)
    {S : Set Point} {best : Option ℕ}
    (hS : Sweep.FirstHitOpt S z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z best))
    (w : ℕ) :
    Sweep.FirstHitOpt (S ∪ wseg C w) z (sgnOf V.σb)
      (bestVal P.sheared V.s V.hz (sgnOf V.σb) z
        (wupd P.sheared C V.s V.hz (sgnOf V.σb) V.zo best w)) := by
  unfold wupd wseg
  by_cases h : 6 ≤ w ∧ w < 2 * C.m + 6
  · rw [ite_eq_left h, ite_eq_left h]
    exact fold_step hs.hv.CQ hs.hv.s.symm hs.hD (tci_lt C _) hs.zy hs.σ hs.zo hS
  · rw [ite_eq_right h, ite_eq_right h, Set.union_empty]; omega
