module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimDir

/-!
# Sweep RAM primitives (WP-D2), part 6: `leftSec`

`leftSec` (design-merge-v2 §9.6 item 3): for a walk position `x = (e, h)` of `chainModel C` and a
direction code `σ`, the bit of `sideLeft W e (param x) (rayPt (pos x) (dirOf σ) 1)` — the ray
direction points into the open left sector of the walk at `x` (the query precondition, and the
sector test of `leave_cases`).

Cases (`leftSec_math`):

* **inside an edge** (`0 < param x`): the left sector is the open left half-plane of the edge,
  so the bit is the sign test `dirOf σ · (y_b - y_a) < 0` of the edge direction
  (`sideLeft_interior`), i.e. `turnCode (dirCode e) σ = 1` (`interior_bit`);
* **at a walk vertex** (`param x = 0`, which the machine decides by the height code, the edge
  direction and one height comparison: `param_eq_zero_iff`): the sector procedure `secAt` of
  the tour vertex `e - 6`.

Positions on the box block are inside their edge because the point is strictly inside the height
range of the box (`box_param_pos`, from the input condition `|y| < radius`).
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideCcw sideCross sideDot sideLeft sideLeftOf)

@[expose] public section

/-! ## Mathematics -/

variable {Q P : Polygon} {x : WPos} {W p e : ℕ}

/-- The point of a walk position is the walk point at its parameter. -/
theorem pos_eq_sidePt (M : Model) (Q : Polygon) (x : WPos) :
    M.pos Q x = M.W.sidePt x.edge (M.param Q x) := rfl

/-- **When the parameter vanishes**: height code `0`, a horizontal edge, or the height of the start
vertex. -/
theorem param_eq_zero_iff (M : Model) (Q : Polygon) (x : WPos) :
    M.param Q x = 0 ↔ (x.hgt = 0 ∨ (M.wa x.edge).2 = (M.wb x.edge).2 ∨
      (Q.vtx (x.hgt - 1)).2 = (M.wa x.edge).2) := by
  grind [Model.param]

/-- A positive parameter lies on a non-horizontal edge. -/
theorem ne_of_param_pos {M : Model} (h : 0 < M.param Q x) :
    (M.wa x.edge).2 ≠ (M.wb x.edge).2 := fun he =>
  (ne_of_gt h) (auto (param_eq_zero_iff M Q x).2)

/-- **The left sector inside an edge** for a horizontal direction. -/
theorem sideLeft_interior {W : Polygon} {t s : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hne : (W.vtx p).2 ≠ (W.vtx ((p + 1) % W.n)).2) :
    sideLeft W p t (Visibility.rayPt (W.sidePt p t) s 1) ↔
      s * ((W.vtx ((p + 1) % W.n)).2 - (W.vtx p).2) < 0 := by
  rw [Chazelle.Chain.sideLeft_edge (by grind) (by grind)]
  unfold Polygon.sidePt
  simp only [det, Visibility.rayPt, Geometry.lerp_fst, Geometry.lerp_snd]
  grind

/-- The interior sign test is the turning code `1`. -/
theorem interior_bit (M : Model) (e σ : ℕ) :
    dirOf σ * ((M.W.vtx ((e + 1) % M.W.n)).2 - (M.W.vtx e).2) < 0 ↔
      turnCode (dirCode M e) σ = 1 := by
  unfold turnCode dirCode Model.wa Model.wb dirOf
  split_ifs <;> first
    | (constructor <;> intro h <;> first | rfl | omega | (exfalso; linarith) | linarith)
    | grind

/-- **Positions on the box block are inside their edge** when the point is strictly inside the
height range of the box. -/
theorem box_param_pos (C : Chain) (he : x.edge < 6)
    (hp : 0 ≤ C.model.param Q x)
    (hy : |(C.model.pos Q x).2| < C.radius) : 0 < C.model.param Q x := by
  rcases hp.lt_or_eq with h | h
  · omega
  exfalso
  rw [pos_eq_sidePt, ← h] at hy
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := C.sidePt_box C.sideBeta 0
  have hw : C.model.W = C.sideWalk C.sideBeta := rfl
  grind

/-! ## The machine -/

/-- The interior bit: `50210 := [turnCode (10502) (50203) = 1]`. -/
def intOut : Stmt :=
  turnOut ;; .ifLtN 50210 50032 (.instr (.constN 50210 0))
    (.ifLtN 50032 50210 (.instr (.constN 50210 0)) (.instr (.constN 50210 1)))

theorem intOut_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    (h32 : c.nreg 50032 = 1) (hd : c.nreg 10502 ≤ 2) :
    runs P W intOut c 14 c', BitIs c' 50210 (turnCode (c.nreg 10502) (c.nreg 50203) = 1) ∧
      keeps c' c [50210] := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto turnOut_exec (P := P) c
  have p₁ : c₁.nreg 50032 = 1 := by grind
  set t := turnCode (c.nreg 10502) (c.nreg 50203)
  have fin : ∀ v, v ≤ 1 → (v = 1 ↔ t = 1) → runsEq P W (.instr (.constN 50210 v)) c₁ 1 c',
    BitIs c' 50210 (t = 1) ∧ keeps c' c [50210] := fun v hv hvt =>
    ⟨_, 1, auto Exec.constN e₁.wb_right, rfl, ⟨by grind, by grind⟩,
      by grind⟩
  by_cases h0 : t < 1
  · obtain ⟨c', k, e, hk, h1, h2⟩ := auto fin 0
    exact ⟨c', _, e₁ ;; auto .ifLtN_true, by omega, h1, h2⟩
  by_cases h2 : 1 < t
  · obtain ⟨c', k, e, hk, h1, h3⟩ := auto fin 0
    exact ⟨c', _, e₁ ;; auto .ifLtN_false _
      (auto .ifLtN_true), by omega, h1, h3⟩
  · obtain_c_4
    exact ⟨c', _, e₁ ;; auto .ifLtN_false _
      (auto .ifLtN_false), by omega, h1, h3⟩

/-- The vertex case: the sector procedure at the tour vertex `e - 6`, answer copied. -/
def vtxOut : Stmt :=
  .instr (.subN 50121 50201 50081) ;; secAt ;; .instr (.copyN 50210 50110)

/-- **`leftSec`**: edge in `50201`, height code in `50202`, direction code in `50203`; answer bit
in `50210`. -/
def leftSecCore : Stmt :=
  .instr (.copyN 50002 50201) ;; dirAt ;;
    .ifLtN 50201 50081 intOut
      (.ifLtN 50202 50032 vtxOut
        (.ifLtN 10502 50032 vtxOut
          (.instr (.subN 50120 50201 50081) ;; tvLoad 50133 ;;
            block [.constN 50160 0, .subN 50161 50202 50032] ;;
              kbit 50133 50160 50133 1 50170 ;; kbit 50160 50133 50160 1 50171 ;;
                .ifLtN 50170 50032 (.ifLtN 50171 50032 vtxOut intOut) intOut)))

/-- **The primitive `leftSec`.** -/
def leftSec : Stmt := pHead ;; leftSecCore

theorem wr_leftSec : wr Bprim leftSec = true := by decide

/-- The vertex case of `leftSec`. -/
theorem vtxOut_exec {H : Host} {C : Chain} (c : Config)
    (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e) (he6 : 6 ≤ e)
    (he : e < 2 * C.m + 7) :
    runs P W vtxOut c (81 * H.length + 3202) c', BitIs c' 50210 (sideLeft C.model.W e 0
        (Visibility.rayPt (C.model.W.vtx e) (dirOf (c.nreg 50203)) 1)) := by
  have e₁ := Exec.subN (P := P) hE.wb 50121 50201 50081
  set c₁ := { c with nreg := upd c.nreg 50121 (c.nreg 50201 - c.nreg 50081) } with hc₁
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, -, b₂⟩ := auto secAt_exec c₁ (auto hE.frame (exec_frameB e₁ (B := fun r => r == 50121)
      (by decide)) e₁.wb_right) (i := e - 6)
    (by rw [hc₁]; simp [h01, hE.r81])
  refine ⟨_, _, e₁ ;; e₂ ;; Exec.copyN e₂.wb_right 50210 50110, by omega, ?_⟩
  grind [BitIs]

/-- The input condition of `leftSec`: a proper position of the walk whose point is strictly
inside the height range of the box. -/
def LeftIn (P : Polygon) (_ : ℕ) (C : Chain) (c : Config) : Prop :=
  c.nreg 50201 < C.model.W.n ∧
    C.model.ProperPos P.sheared P.n ⟨c.nreg 50201, c.nreg 50202⟩ ∧
    |(C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩).2| < C.radius

/-- The output condition of `leftSec`. -/
def LeftOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  BitIs c' 50210 (sideLeft C.model.W (c.nreg 50201)
    (C.model.param P.sheared ⟨c.nreg 50201, c.nreg 50202⟩)
    (Visibility.rayPt (C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩)
      (dirOf (c.nreg 50203)) 1))

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, b⟩ := auto interior c₇ hE₇ _
      _ (lt_of_le_of_ne hp0 fun h => by
        rcases_param_eq_zero_iff
        all_goals grind [dirCode])))

local macro "obtain_c_12" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, b⟩ := auto vertex c₂ hE₂ q01 q03 _
      (auto (param_eq_zero_iff _ _ _).2)))

/-- **Contract of `leftSec`** (at most `17400` steps): the bit of "the direction `dirOf σ` points
into the open left sector of the walk at the position `(e, h)`". -/
theorem leftSec_meets : Meets leftSec primBands (PrimPre LeftIn) (PrimPost LeftOut)
    (fun _ _ => 17400) := by
  refine prim_meets (by grind) wr_leftSec ?_
  intro P W H C c₀ c _hC hE ⟨hen, ⟨hp0, hp1, hhn⟩, hy⟩ hinp
  have_i01
  have i03 := auto hinp 50203
  unfold LeftOut
  set e := c₀.nreg 50201 with he_def
  set hc := c₀.nreg 50202 with hc_def
  set σ := c₀.nreg 50203 with hσ_def
  set_M_2
  have hlen := hE.hlen
  have hW := hE.hW
  -- the edge direction
  have_e₁
  have q01 := auto g₂ 50201
  have q02 := auto g₂ 50202
  have q03 := auto g₂ 50203
  have interior : ∀ c₃ : Config, CEnv P W H C c₃ → c₃.nreg 10502 = dirCode M e →
      c₃.nreg 50203 = σ → 0 < M.param P.sheared x →
      runs P W intOut c₃ 14 c', BitIs c' 50210 (sideLeft M.W e (M.param P.sheared x)
          (Visibility.rayPt (M.pos P.sheared x) (dirOf σ) 1)) := by
    intro c₃ hE₃ d₃ s₃ hpos
    obtain ⟨c', k, ex, hk, b, -⟩ := intOut_exec c₃ hE₃.wb (by omega) hE₃.r32
      (by grind [dirCode])
    refine ⟨c', k, ex, hk, b.congr ?_⟩
    rw [d₃, s₃, ← interior_bit, pos_eq_sidePt]
    exact (sideLeft_interior hpos hp1 (ne_of_param_pos hpos)).symm
  -- the vertex case, shared
  have vertex : ∀ c₃ : Config, CEnv P W H C c₃ → c₃.nreg 50201 = e → c₃.nreg 50203 = σ →
      6 ≤ e → M.param P.sheared x = 0 →
      runs P W vtxOut c₃ (81 * H.length + 3202) c',
        BitIs c' 50210 (sideLeft M.W e (M.param P.sheared x)
          (Visibility.rayPt (M.pos P.sheared x) (dirOf σ) 1)) := by
    grind [pos_eq_sidePt, vtxOut_exec, Polygon.sidePt]
  by_cases hsm : e < 6
  · -- the box block
    obtain ⟨c', k, ex, hk, b⟩ := interior c₂ hE₂ d₂ q03 (auto box_param_pos C)
    exact_c_6
  have_t1
  · obtain_c_12
    exact_c_5
  have_t2
  · have_hdir
    obtain_c_12
    exact_c_4
  have_t3
  set_c₃
  obtain_q60
  have lh : (SymPt.vtx (hc - 1)).Lt P.n := by show hc - 1 < P.n; grind
  have_ia₅
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, b₆, t₆⟩ := kbit_exec (op := 1) (dst := 50170) hE.hG hW c₅ e₅.wb_right
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) la lh la ia₅ ih ia₅
  have ih₆ := symPtIn_keep ih f₆ (by grind)
  obtain ⟨c₇, k₇, e₇, hk₇, f₇, b₇, t₇⟩ := kbit_exec (op := 1) (dst := 50171) hE.hG hW c₆
    e₆.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lh la lh
    ih₆ (symPtIn_keep ia₅ f₆ (by grind)) ih₆
  have hE₇ := ((hE₄.keep e₅.wb_right (auto exec_frameB e₅ (B := fun r => r == 50160 ||
        r == 50161)).2.2.1 fun r hr => r₅ r (by intro h; subst h; revert hr; decide)
          (by intro h; subst h; revert hr; decide)).frame f₆ e₆.wb_right (by decide)).frame f₇ e₇.wb_right (by decide)
  -- registers kept since `c₂`
  have g₇ : agreesOn r c₇ c₂, r = 50201 ∨ r = 50203 ∨ r = 10502 := by
    intro r hr
    rwd [f₇.1 r (by rcases hr with rfl | rfl | rfl <;> decide),
      f₆.1 r (by rcases hr with rfl | rfl | rfl <;> decide),
      r₅, f₄.1 r (by rcases hr with rfl | rfl | rfl <;> decide), hc₃]
    simp only
    rwd [upd_other]
  have_b70
  rw_vtx
  · rw_r32
    · rw_r32_2
      obtain ⟨c', k, ex, hk, b⟩ := auto vertex c₇ hE₇ _
        _ _
        (auto (param_eq_zero_iff _ _ _).2)
      exact_c
    · have_p71
      obtain_c_11
      exact_c_2
  · have_p70
    obtain_c_11
    exact_c_3
