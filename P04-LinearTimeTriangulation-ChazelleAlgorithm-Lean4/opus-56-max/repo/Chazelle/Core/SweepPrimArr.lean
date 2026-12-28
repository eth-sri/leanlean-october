module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimArrMath
public import Chazelle.Core.SweepDetect2

/-!
# Sweep RAM primitives (WP-D2), part 8: `arrivalPos`

`arrivalPos` (design-merge-v2 §9.6 item 1).  Input: the walk position `x = (e, h)` of
`chainModel C` in `50201, 50202` (a proper position whose point `w` is strictly inside the
height range of the box) and, in `50203`, the code `ρ` of the **reversed** ray direction: the ray
arrives at `w` in direction `σ = -dirOf ρ` (so its left-sector test is in direction `dirOf ρ`; for
a shot in direction `dirOf v` pass `ρ = 1 - v` if `v ≤ 1`, see `neg_dirOf_flip`).  Output:
`50210 = 1` and a proper position `(p, h')` in `50211, 50212` with
`Sweep.Arrival W w σ p (param (p, h'))`, or `50210 = 0` if no position of `w` is an arrival
position (`ArrRes`).

The machine classifies `x` like `leftSec` (inside an edge, or at a tour vertex), then

* inside an edge: tests the edge; if the test fails, the answer is the twin edge (a slit edge or a
  tour edge; `twin_left`), or none on a vertical side of the box (`wall_none`);
* at the chain vertex `v_k`: tests the candidates `candIdx m S k`, `candIdx m S (2m - k)` and, if
  `k` is the top, `2m` (`cand_complete`, `vertex_positions`).
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideE sideLeft)

@[expose] public section

/-! ## The result -/

variable {y x : WPos} {p p' h e i k W K hc ρ r m S j rs rd : ℕ} {s σ : ℝ} {Q P : Polygon}
  {H : Host} {C : Chain} {c' : Config}

/-- **The result of `arrivalPos`** for the input position `(e, h)` and reversed direction code
`ρ`. -/
def ArrRes (P : Polygon) (C : Chain) (e h ρ : ℕ) (c' : Config) : Prop :=
  c'.nreg 50210 ≤ 1 ∧
    (c'.nreg 50210 = 1 → c'.nreg 50211 < C.model.W.n ∧
      C.model.ProperPos P.sheared P.n ⟨c'.nreg 50211, c'.nreg 50212⟩ ∧
      Sweep.Arrival C.model.W (C.model.pos P.sheared ⟨e, h⟩) (-dirOf ρ)
        (c'.nreg 50211) (C.model.param P.sheared ⟨c'.nreg 50211, c'.nreg 50212⟩)) ∧
    (c'.nreg 50210 ≠ 1 → ∀ p t, ¬ Sweep.Arrival C.model.W
      (C.model.pos P.sheared ⟨e, h⟩) (-dirOf ρ) p t)

/-- Reversing a direction code. -/
theorem neg_dirOf_flip (v : ℕ) : -dirOf (if v = 1 then 0 else 1) = dirOf v := by
  grind [dirOf]

/-! ## Mathematics of the answers -/

/-- An arrival position at the point of a proper position. -/
theorem arrival_iff (M : Model) (Q : Polygon) (hy : y.edge < M.W.n)
    (h0 : 0 ≤ M.param Q y) (h1 : M.param Q y < 1) (σ : ℝ) :
    Sweep.Arrival M.W (M.pos Q y) σ y.edge (M.param Q y) ↔
      sideLeft M.W y.edge (M.param Q y) (Visibility.rayPt (M.pos Q y) (-σ) 1) :=
  ⟨fun h => h.2.2.2.2, fun h => ⟨hy, h0, h1, rfl, h⟩⟩

/-- **The twin edge takes over** when the arriving ray is not in the half-plane of the edge. -/
theorem twin_left (M : Model) (Q : Polygon) (hh : 1 ≤ h)
    (h1 : M.wa p' = M.wb p) (h2 : M.wb p' = M.wa p) (ht : 0 < M.param Q ⟨p, h⟩)
    (ht1 : M.param Q ⟨p, h⟩ < 1) (hs : s = 1 ∨ s = -1)
    (hn : ¬ sideLeft M.W p (M.param Q ⟨p, h⟩) (Visibility.rayPt (M.pos Q ⟨p, h⟩) s 1)) :
    sideLeft M.W p' (M.param Q ⟨p', h⟩) (Visibility.rayPt (M.pos Q ⟨p', h⟩) s 1) ∧
      M.pos Q ⟨p', h⟩ = M.pos Q ⟨p, h⟩ ∧ 0 < M.param Q ⟨p', h⟩ ∧ M.param Q ⟨p', h⟩ < 1 := by
  have hne := ne_of_param_pos ht
  obtain ⟨hpos, hpar⟩ := auto twin_pos_param M Q
  have ht' : 0 < M.param Q ⟨p', h⟩ := by grind
  have ht1' : M.param Q ⟨p', h⟩ < 1 := by grind
  refine ⟨?_, hpos, ht', ht1'⟩
  have hne' : (M.W.vtx p').2 ≠ (M.W.vtx ((p' + 1) % M.W.n)).2 := by
    grind [Model.wa, Model.wb]
  rw [pos_eq_sidePt] at hn ⊢
  rw [auto sideLeft_interior]
  rw [auto sideLeft_interior] at hn
  have e4 : M.W.vtx ((p + 1) % M.W.n) = M.wb p := rfl
  rw [show M.W.vtx p' = M.wa p' from rfl, show M.W.vtx ((p' + 1) % M.W.n) = M.wb p' from rfl, h1, h2]
  rw [show M.W.vtx p = M.wa p from rfl, e4] at hn
  rcases hs with rfl | rfl
  all_goals grind

/-- **No arrival position on a vertical side of the box** when the edge test fails. -/
theorem wall_none (C : Chain) (hP : C.P.Simple) (he : e = 1 ∨ e = 3)
    (ht : 0 < C.model.param Q ⟨e, h⟩) (ht1 : C.model.param Q ⟨e, h⟩ < 1)
    (hn : ¬ sideLeft C.model.W e (C.model.param Q ⟨e, h⟩)
      (Visibility.rayPt (C.model.pos Q ⟨e, h⟩) (-σ) 1)) :
    ∀ p t, ¬ Sweep.Arrival C.model.W (C.model.pos Q ⟨e, h⟩) σ p t := by
  rintro p t ⟨hp, ht0, ht1', hpt, hl⟩
  rw [pos_eq_sidePt] at hpt hl hn
  obtain ⟨rfl, rfl⟩ := auto wall_unique C
  grind

/-- **An arrival position at a tour vertex.** -/
theorem arrival_vertex (C : Chain) (hi : i ≤ 2 * C.m)
    (hv : C.model.W.vtx (i + 6) = C.model.pos Q x)
    (hl : sideLeft C.model.W (i + 6) 0
      (Visibility.rayPt (C.model.W.vtx (i + 6)) (-σ) 1)) :
    Sweep.Arrival C.model.W (C.model.pos Q x) σ (i + 6)
      (C.model.param Q ⟨i + 6, 0⟩) := by
  have_hn_2
  grind [Sweep.Arrival, Polygon.sidePt, Polygon.vtx, Model.param]

/-- **No arrival position at a chain vertex** when all candidates fail. -/
theorem vertex_none (C : Chain) (hP : C.P.Simple)
    (hk : k ≤ C.m) (hv : C.model.pos Q x = C.vertex k)
    (hn : ∀ i, i ≤ 2 * C.m → (i = candIdx C.m (C.sideS C.sideBeta) k ∨
        i = candIdx C.m (C.sideS C.sideBeta) (2 * C.m - k) ∨ (i = 2 * C.m ∧ k = C.topIdx)) →
      ¬ sideLeft C.model.W (i + 6) 0
        (Visibility.rayPt (C.model.W.vtx (i + 6)) (-σ) 1)) :
    ∀ p t, ¬ Sweep.Arrival C.model.W (C.model.pos Q x) σ p t := by
  rintro p t ⟨hp, ht0, ht1, hpt, hl⟩
  rw [hv] at hpt hl
  obtain ⟨rfl, i, hi, rfl, hik⟩ := auto vertex_positions C
  have hcand := cand_complete C C.sideBeta hi hik
  refine hn i hi ?_ ?_
  · rcases hcand with h | h | h
    · omega
    · omega
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      rw [← hik, h, C.sideIdx_two_m]
  grind [Polygon.sidePt]


/-- Inside an edge, the edge test is the turning code `1`. -/
theorem interior_iff (M : Model) (Q : Polygon) (ht : 0 < M.param Q x)
    (ht1 : M.param Q x < 1) (ρ : ℕ) :
    turnCode (dirCode M x.edge) ρ = 1 ↔
      sideLeft M.W x.edge (M.param Q x) (Visibility.rayPt (M.pos Q x) (dirOf ρ) 1) := by
  rw [← interior_bit, pos_eq_sidePt]
  exact (sideLeft_interior ht ht1 (ne_of_param_pos ht)).symm

/-! ## The machine -/

/-- Found at the input position (the flag is already `1`). -/
def foundIn : Stmt := block [.copyN 50211 50201, .copyN 50212 50202]
/-- Found at the up-slit edge `2m + 6`, same height code. -/
def foundTop : Stmt :=
  block [.constN 50210 1, .addN 50211 50053 50053, .addN 50211 50211 50081, .copyN 50212 50202]
/-- Found at the down-slit edge `5`, same height code. -/
def found5 : Stmt := block [.constN 50210 1, .constN 50211 5, .copyN 50212 50202]
/-- Found at the tour edge `50121 + 6`, same height code. -/
def foundT : Stmt := block [.constN 50210 1, .addN 50211 50121 50081, .copyN 50212 50202]
/-- Found at the tour vertex `50121 + 6`. -/
def foundV : Stmt := block [.constN 50210 1, .addN 50211 50121 50081, .constN 50212 0]
/-- No arrival position. -/
def noneS : Stmt := .instr (.constN 50210 0)

/-- Inside an edge of the box block. -/
def boxArr : Stmt := intOut ;; .ifLtN 50210 50032 (.ifLtN 50201 50085 .skip foundTop) foundIn

/-- The twin of a tour or up-slit edge. -/
def twinT : Stmt :=
  .instr (.subN 50120 50201 50081) ;; tvIdx ;;
    .ifLtN 50120 50058
      (block [.subN 50224 50058 50032, .subN 50224 50224 50077] ;;
        .ifLtN 50224 50059 (.instr (.addN 50121 50224 50089))
          (.instr (.subN 50121 50224 50059)) ;; foundT)
      found5

/-- Inside an edge of the tour or the up-slit edge. -/
def intArr : Stmt := intOut ;; .ifLtN 50210 50032 twinT foundIn

/-- The candidate tour step `candIdx m S (r)` into `50121`. -/
def candS (r : ℕ) : Stmt :=
  .ifLtN r 50221 (.instr (.addN 50121 r 50223)) (.instr (.subN 50121 r 50221))

/-- Test the sector of the candidate `50121`; answer or continue. -/
def tryS (rest : Stmt) : Stmt := secAt ;; .ifLtN 50110 50032 rest foundV

/-- At a tour vertex: all tour vertices of the same chain vertex. -/
def vtxArr : Stmt :=
  .instr (.subN 50120 50201 50081) ;; tvIdx ;;
    block [.copyN 50220 50091, .copyN 50221 50059, .copyN 50222 50058, .copyN 50223 50089] ;;
      candS 50220 ;; tryS
        (.instr (.subN 50224 50222 50220) ;; candS 50224 ;; tryS
          (.ifLtN 50220 50054 noneS (.ifLtN 50054 50220 noneS
            (.instr (.copyN 50121 50222) ;; tryS noneS))))

/-- **`arrivalPos`**: the classification of `leftSec`, then the cases. -/
def arrCore : Stmt :=
  .instr (.copyN 50002 50201) ;; dirAt ;;
    .ifLtN 50201 50081 boxArr
      (.ifLtN 50202 50032 vtxArr
        (.ifLtN 10502 50032 vtxArr
          (.instr (.subN 50120 50201 50081) ;; tvLoad 50133 ;;
            block [.constN 50160 0, .subN 50161 50202 50032] ;;
              kbit 50133 50160 50133 1 50170 ;; kbit 50160 50133 50160 1 50171 ;;
                .ifLtN 50170 50032 (.ifLtN 50171 50032 vtxArr intArr) intArr)))

/-- **The primitive `arrivalPos`.** -/
def arrivalPos : Stmt := pHead ;; arrCore

theorem wr_arrivalPos : wr Bprim arrivalPos = true := by decide


/-! ## The vertex case -/

/-- **Testing one candidate tour vertex.** -/
theorem tryS_exec {rest : Stmt}
    (c : Config) (hE : CEnv P W H C c) (h03 : c.nreg 50203 = ρ)
    (h121 : c.nreg 50121 = i) (hi : i ≤ 2 * C.m) (hWn : 2 * C.m + 7 ≤ W)
    (hv : C.model.W.vtx (i + 6) = C.model.pos P.sheared ⟨e, hc⟩)
    (hrest : ∀ c₁, CEnv P W H C c₁ → FrameB Bsec c c₁ →
      ¬ sideLeft C.model.W (i + 6) 0
        (Visibility.rayPt (C.model.W.vtx (i + 6)) (dirOf ρ) 1) →
      runs P W rest c₁ K c', ArrRes P C e hc ρ c') :
    runs P W (tryS rest) c (K + 81 * H.length + 3205) c', ArrRes P C e hc ρ c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, hE₁, b₁⟩ := auto secAt_exec c
  rw [h03] at b₁
  have w₁ := e₁.wb_right
  by_cases h0 : c₁.nreg 50110 < c₁.nreg 50032
  · rw [hE₁.r32] at h0
    obtain ⟨c', k, ex, hk, hr⟩ := hrest c₁ hE₁ f₁ fun h => by
        have := b₁.2.2 h; omega
    exact ⟨c', _, e₁ ;; .ifLtN_true (by rw [hE₁.r32]; omega) ex, by omega, hr⟩
  · have h0' : ¬ c₁.nreg 50110 < 1 := by rw [hE₁.r32] at h0; omega
    have hl :=
      b₁.2.1 (by have := b₁.1; omega)
    have q121 : c₁.nreg 50121 = i := by rwd [f₁.1, h121]
    obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runsEq P W foundV c₁ 3 c₂,
      (c₂.nreg 50210 = 1 ∧ c₂.nreg 50211 = i + 6 ∧ c₂.nreg 50212 = 0) := by
      exec_block
      · omega
      · config_simp; rw [q121, hE₁.r81]; omega
      · omega
      · refine ⟨rfl, ?_⟩
        config_simp
        rw [q121, hE₁.r81]
    obtain ⟨q10⟩ := q
    have_hn_2
    refine ⟨c₂, _, e₁ ;; .ifLtN_false h0 e₂, by omega,
      by omega, fun _ => ?_, by omega⟩
    grind [Core.Model.ProperPos, Model.param, arrival_vertex]

set_option hygiene false

local macro "obtain_c₁_8" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, b₁, r₁⟩ := auto intOut_exec (P := P) c hE.wb _ hE.r32
      (by grind [dirCode])
    rw [hd, h03, interior_iff _ _ ht ht1] at b₁
    have w₁ := e₁.wb_right
    have p32 : c₁.nreg 50032 = 1 := by rwd [r₁, hE.r32]))

local macro "rw_p32" : tactic => `(tactic| (
    rw [p32] at h0
    have hn : ¬ sideLeft C.model.W e (C.model.param P.sheared ⟨e, hc⟩)
        (Visibility.rayPt (C.model.pos P.sheared ⟨e, hc⟩) (dirOf ρ) 1) := fun h => by
      have := b₁.2.2 h; omega))

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, b⟩ := auto intArr_exec c₇ hE₇ _
      _ (by rwd [g₇, q03])
      _ _ _ (lt_of_le_of_ne hp0 fun h => by
        rcases_param_eq_zero_iff
        all_goals grind [dirCode])))

local macro "obtain_c_12" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, b⟩ := auto vtxArr_exec (hc := hc) c₂ hE₂ hP q01 q03 _ _ hWn
      (auto (param_eq_zero_iff _ _ _).2)))

local macro "refine_spec_ifLtN_true_7" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) (spec_instr (auto Exec.addN) fun _ => ⟨by omega, ?_, fun r' hr' => by simp [hr']⟩)))

local macro "refine_spec_ifLtN_false_5" : tactic => `(tactic| (
    refine spec_ifLtN_false (by omega) (spec_instr (auto Exec.subN)
      fun _ => ⟨by omega, ?_, fun r' hr' => by simp [hr']⟩)))

/-- The candidate computation. -/
theorem candS_exec (c : Config) (hw : WordsBounded W c)
    (_hr : r ≠ 50121) (h221 : c.nreg 50221 = S) (h223 : c.nreg 50223 = 2 * m - S)
    (hrj : c.nreg r = j) (hS : S ≤ 2 * m) (_hj : j ≤ 2 * m) (hmW : 2 * m ≤ W) :
    runs P W (candS r) c 3 c', c'.nreg 50121 = candIdx m S j ∧
      keeps c' c [50121] := by
  unfold candS candIdx
  by_cases h : j < S
  · refine_spec_ifLtN_true_7
    config_simp; rw [hrj, h223, ite_eq_left h]
  · refine_spec_ifLtN_false_5
    config_simp; rw [hrj, h221, ite_eq_right h]

/-- The walk vertex of a candidate is the chain vertex. -/
theorem walk_vtx_cand (C : Chain) (hi : i ≤ 2 * C.m) (hk : C.sideIdx C.sideBeta i = k) :
    C.model.W.vtx (i + 6) = C.vertex k := by
  rw [walk_vtx_tour C hi, hk]

/-- **The vertex case of `arrivalPos`.** -/
theorem vtxArr_exec (c : Config)
    (hE : CEnv P W H C c) (hP : C.P.Simple) (h01 : c.nreg 50201 = e)
    (h03 : c.nreg 50203 = ρ) (he6 : 6 ≤ e) (hen : e < 2 * C.m + 7) (hWn : 2 * C.m + 7 ≤ W)
    (hpar : C.model.param P.sheared ⟨e, hc⟩ = 0) :
    runs P W vtxArr c 26000 c', ArrRes P C e hc ρ c' := by
  have hlen := hE.hlen
  have hS := C.sideS_lt C.sideBeta
  set S := C.sideS C.sideBeta with hSdef
  -- the chain vertex
  have_e₁_4
  have hE₁ := hE.step e₁ (by decide)
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, k91, k58, k59, k89, -⟩ := auto tvIdx_exec c₁ hE₁ (i := e - 6)
    (by rw [hc₁]; simp [h01, hE.r81])
  set k := C.sideIdx C.sideBeta (e - 6) with hkdef
  have hkm : k ≤ C.m := C.sideIdx_le _ _
  have hposx : C.model.pos P.sheared ⟨e, hc⟩ = C.vertex k := by
    rw [pos_eq_sidePt, hpar, Chazelle.Chain.sidePt_zero]
    rwd [show e = (e - 6) + 6 by omega, walk_vtx_tour]
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W (block [.copyN 50220 50091, .copyN 50221 50059,
      .copyN 50222 50058, .copyN 50223 50089]) c₂ 4 c₃,
    (c₃.nreg 50220 = k ∧ c₃.nreg 50221 = S ∧ c₃.nreg 50222 = 2 * C.m ∧
        c₃.nreg 50223 = 2 * C.m - S ∧
        keeps c₃ c₂ [50220, 50221, 50222, 50223]) := by
    have hw₂ := e₂.wb_right
    exec_block
    grind
  obtain ⟨q20, q21, q22, q23, r₃⟩ := q
  have s₃ : c₃.nreg 50203 = ρ := by
    rwd [r₃, f₂.1, hc₁]
    grind
  -- the candidates
  obtain ⟨⟨ca1, ca2⟩, ⟨cb1, cb2⟩⟩ := cand_vertex C C.sideBeta hkm
  obtain ⟨c₄, k₄, e₄, hk₄, q121, r₄⟩ := auto candS_exec (P := P) c₃ e₃.wb_right _ q21 q23
    q20 hS
  have hE₄ := ((auto hE₁.frame f₂ e₂.wb_right).keep e₃.wb_right
      (auto exec_frameB e₃ (B := fun r => decide (50220 ≤ r ∧ r < 50224))).2.2.1
      fun r hr => r₃ r (ne_of_mem_of_not_mem hr (by decide))
        (ne_of_mem_of_not_mem hr (by decide)) (ne_of_mem_of_not_mem hr (by decide))
        (ne_of_mem_of_not_mem hr (by decide))).keep e₄.wb_right
    (exec_frameB e₄ (B := fun r => r == 50121) (by decide)).2.2.1
    fun r hr => r₄ r (ne_of_mem_of_not_mem hr (by decide))
  -- registers kept by the sector procedure
  have kS : ∀ {ca cb : Config}, FrameB Bsec ca cb → agreesOn r cb ca, 50200 ≤ r → r < 50230 → r ≠ 50210 →
      r ≠ 50211 → r ≠ 50212 := fun hf r h1 h2 h3 h4 h5 => hf.1 r (by interval_cases r <;> first | decide)
  obtain ⟨c', k', ex', hk', res⟩ := tryS_exec (K := 17000) (e := e) (hc := hc) (ρ := ρ)
      (i := candIdx C.m S k) (rest := .instr (.subN 50224 50222 50220) ;; candS 50224 ;; tryS
        (.ifLtN 50220 50054 noneS (.ifLtN 50054 50220 noneS
          (.instr (.copyN 50121 50222) ;; tryS noneS)))) c₄ hE₄
      (by grind) q121 ca1 hWn (by grind [walk_vtx_cand]) (by
    intro c₅ hE₅ f₅ hn₁
    have e₆ := Exec.subN (P := P) hE₅.wb 50224 50222 50220
    set c₆ := { c₅ with nreg := upd c₅.nreg 50224 (c₅.nreg 50222 - c₅.nreg 50220) }
      with hc₆
    have r₆ : keeps c₆ c₅ [50224] := by grind
    have v03 : c₅.nreg 50203 = ρ := by
      grind
    obtain ⟨c₇, k₇, e₇, hk₇, q121', r₇⟩ := auto candS_exec (P := P) (r := 50224) (j := 2 * C.m - k) c₆
      e₆.wb_right _
      _ _
      _ hS
    have hE₇ := (auto hE₅.frame (exec_frameB e₆ (B := fun r => r == 50224)
        (by decide)) e₆.wb_right).keep e₇.wb_right
      (exec_frameB e₇ (B := fun r => r == 50121) (by decide)).2.2.1
      fun r hr => r₇ r (ne_of_mem_of_not_mem hr (by decide))
    have t7 : keeps c₇ c₅ [50121, 50224] := fun r h1 h2 => by
      grind
    obtain ⟨c'', k'', ex'', hk'', res'⟩ := auto tryS_exec (K := 8500) (e := e) (hc := hc) (ρ := ρ)
        (i := candIdx C.m S (2 * C.m - k)) (rest := .ifLtN 50220 50054
        noneS (.ifLtN 50054 50220 noneS (.instr (.copyN 50121 50222) ;; tryS noneS))) c₇
        hE₇ _ q121' cb1 hWn
        (by grind [walk_vtx_cand]) (by
      intro c₈ hE₈ f₈ hn₂
      have u20 : c₈.nreg 50220 = k := by
        grind
      have noneS_exec : ∀ c₉ : Config, WordsBounded W c₉ →
          (k = C.topIdx → ¬ sideLeft C.model.W (2 * C.m + 6) 0
            (Visibility.rayPt (C.model.W.vtx (2 * C.m + 6)) (dirOf ρ) 1)) →
          runsEq P W noneS c₉ 1 c', ArrRes P C e hc ρ c' := fun c₉ hw₉ hn₃ =>
        ⟨_, 1, auto Exec.constN, rfl, (show ∀ c₉ : Config, c₉.nreg 50210 = 0 →
          (k = C.topIdx → ¬ sideLeft C.model.W (2 * C.m + 6) 0
            (Visibility.rayPt (C.model.W.vtx (2 * C.m + 6)) (dirOf ρ) 1)) →
          ArrRes P C e hc ρ c₉ by
          intro c₉ h10 hn₃
          refine ⟨by omega, by omega, fun _ => ?_⟩
          refine vertex_none C hP hkm hposx ?_
          intro i hi hic
          rw [neg_neg]
          rcases hic with rfl | rfl | ⟨rfl, hkT⟩
          all_goals grind) _ (by simp) hn₃⟩
      by_cases hk1 : c₈.nreg 50220 < c₈.nreg 50054
      · obtain ⟨c', k', ex, hk, r⟩ := noneS_exec c₈ hE₈.wb fun h => by
          rw [u20, hE₈.r54] at hk1; omega
        exact ⟨c', _, .ifLtN_true hk1 ex, by omega, r⟩
      by_cases hk2 : c₈.nreg 50054 < c₈.nreg 50220
      · obtain ⟨c', k', ex, hk, r⟩ := noneS_exec c₈ hE₈.wb fun h => by
          rw [u20, hE₈.r54] at hk2; omega
        exact ⟨c', _, .ifLtN_false hk1 (.ifLtN_true hk2 ex), by omega, r⟩
      have e₉ := Exec.copyN (P := P) hE₈.wb 50121 50222
      set c₉ := { c₈ with nreg := upd c₈.nreg 50121 (c₈.nreg 50222) } with hc₉
      obtain ⟨c', k', ex, hk, r⟩ := auto tryS_exec (K := 1) (rest := noneS)
        (ρ := ρ) c₉ (auto hE₈.frame (exec_frameB e₉ (B := fun r => r == 50121)
          (by decide)) e₉.wb_right)
        _ _ le_rfl hWn (by
          rw [walk_vtx_cand C le_rfl (C.sideIdx_two_m _), hposx, show k = C.topIdx by rw [u20, hE₈.r54] at hk1 hk2; omega]) (by
          intro c₁₀ hE₁₀ f₁₀ hn₃
          obtain ⟨c', k', ex, hk, r⟩ := noneS_exec c₁₀ hE₁₀.wb fun _ => hn₃
          grind)
      exact ⟨c', _, .ifLtN_false hk1 (.ifLtN_false hk2 (e₉ ;; ex)), by omega, r⟩)
    exact ⟨c'', _, e₆ ;; e₇ ;; ex'', by omega, res'⟩)
  refine ⟨c', _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; ex', by omega, res⟩


/-! ## The interior cases -/

theorem hgt_pos_of_param_pos {M : Model} (ht : 0 < M.param Q ⟨e, h⟩) :
    1 ≤ h := by
  grind [Model.param]

/-- The answer at the input position. -/
theorem found_here (hen : e < C.model.W.n)
    (h0 : 0 ≤ C.model.param P.sheared ⟨e, hc⟩) (h1 : C.model.param P.sheared ⟨e, hc⟩ < 1)
    (hhn : hc ≤ P.n) (hl : sideLeft C.model.W e (C.model.param P.sheared ⟨e, hc⟩)
      (Visibility.rayPt (C.model.pos P.sheared ⟨e, hc⟩) (dirOf ρ) 1))
 (q10 : c'.nreg 50210 = 1) (q11 : c'.nreg 50211 = e) (q12 : c'.nreg 50212 = hc) :
    ArrRes P C e hc ρ c' := by
  refine ⟨by omega, fun _ => ?_, by omega⟩
  rw [q11, q12]
  exact ⟨hen, ⟨h0, h1, hhn⟩, auto (arrival_iff _ _ hen h0 h1 _).2⟩

/-- The answer at a twin position. -/
theorem found_twin (hp' : p' < C.model.W.n)
    (hhn : hc ≤ P.n)
    (htw : sideLeft C.model.W p' (C.model.param P.sheared ⟨p', hc⟩)
      (Visibility.rayPt (C.model.pos P.sheared ⟨p', hc⟩) (dirOf ρ) 1) ∧
      C.model.pos P.sheared ⟨p', hc⟩ = C.model.pos P.sheared ⟨e, hc⟩ ∧
      0 < C.model.param P.sheared ⟨p', hc⟩ ∧ C.model.param P.sheared ⟨p', hc⟩ < 1)
 (q10 : c'.nreg 50210 = 1) (q11 : c'.nreg 50211 = p') (q12 : c'.nreg 50212 = hc) :
    ArrRes P C e hc ρ c' := by
  obtain ⟨hl, hpos, ht0, ht1⟩ := htw
  refine ⟨by omega, fun _ => ?_, by omega⟩
  rw [q11, q12]
  refine ⟨hp', ⟨ht0.le, ht1, hhn⟩, ?_⟩
  rw [← hpos]
  exact auto (arrival_iff _ _ hp' ht0.le ht1 _).2

theorem dirOf_cases' (ρ : ℕ) : dirOf ρ = 1 ∨ dirOf ρ = -1 := dirOf_cases ρ

section
variable (c : Config)

/-- The block `foundTop`. -/
theorem foundTop_exec (hw : WordsBounded W c)
    (h53 : c.nreg 50053 = m) (h81 : c.nreg 50081 = 6) (h02 : c.nreg 50202 = hc)
    (hmW : 2 * m + 7 ≤ W) :
    runsEq P W foundTop c 4 c',
      (c'.nreg 50210 = 1 ∧ c'.nreg 50211 = 2 * m + 6 ∧ c'.nreg 50212 = hc) := by
  exec_block
  all_goals grind

/-- **Inside an edge of the box block.** -/
theorem boxArr_exec
    (hE : CEnv P W H C c) (hP : C.P.Simple) (h01 : c.nreg 50201 = e)
    (h02 : c.nreg 50202 = hc) (h03 : c.nreg 50203 = ρ)
    (hd : c.nreg 10502 = dirCode C.model e) (he : e < 6)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) (ht1 : C.model.param P.sheared ⟨e, hc⟩ < 1)
    (hhn : hc ≤ P.n) (hWn : 2 * C.m + 7 ≤ W) :
    runs P W boxArr c 30 c', ArrRes P C e hc ρ c' := by
  have hn7 : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n _
  obtain_c₁_8
  by_cases h0 : c₁.nreg 50210 < c₁.nreg 50032
  · rw_p32
    have hne := ne_of_param_pos ht
    have hdir : dirCode C.model e ≠ 0 := by
      grind [dirCode]
    rw [chain_dirCode_small C he] at hdir
    by_cases h5 : c₁.nreg 50201 < c₁.nreg 50085
    · rwd [r₁, r₁, h01, hE.r85] at h5
      refine ⟨c₁, _, e₁ ;; auto .ifLtN_true _
        (.ifLtN_true (by rw [auto r₁, auto r₁, h01, hE.r85]; omega)
          (.skip w₁)), by omega, by omega, by omega, fun _ => ?_⟩
      grind [wall_none]
    · rwd [r₁, r₁, h01, hE.r85] at h5
      have he5 : e = 5 := by omega
      subst he5
      obtain ⟨c₂, k₂, e₂, hk₂, q⟩ := foundTop_exec (P := P) c₁ w₁
        (by rwd [r₁, hE.r53]) (by rwd [r₁, hE.r81])
        (by rwd [r₁, h02]) hWn
      obtain ⟨q10, q11, q12⟩ := q
      refine ⟨c₂, _, e₁ ;; auto .ifLtN_true _
        (.ifLtN_false (by rw [auto r₁, auto r₁, h01, hE.r85]; omega) e₂),
        by omega, found_twin (by omega) hhn ?_ q10 q11 q12⟩
      exact twin_left _ _ (hgt_pos_of_param_pos ht) (slit_twin' C).1 (slit_twin' C).2 ht ht1
        (dirOf_cases ρ) hn
  · have hl := b₁.2.1 (by have := b₁.1; omega)
    obtain ⟨c₂, k₂, e₂, hk₂, q11, q12, r₂⟩ : runsEq P W foundIn c₁ 2 c₂,
      c₂.nreg 50211 = e ∧ c₂.nreg 50212 = hc ∧ c₂.nreg 50210 = c₁.nreg 50210 := by
      exec_block
      grind
    exact ⟨c₂, _, e₁ ;; .ifLtN_false h0 e₂, by omega,
      auto found_here _ ht.le ht1 hhn hl (by rw [r₂]; have := b₁.1; omega)⟩

/-- The generic candidate computation `50121 := candIdx` with registers `rs` (`S`) and `rd`
(`2m - S`). -/
theorem candGen_exec (hw : WordsBounded W c)
    (hs : c.nreg rs = S) (hd : c.nreg rd = 2 * m - S) (hrj : c.nreg r = j)
    (hS : S ≤ 2 * m) (hmW : 2 * m ≤ W) :
    runs P W (.ifLtN r rs (.instr (.addN 50121 r rd)) (.instr (.subN 50121 r rs))) c 3 c',
      c'.nreg 50121 = candIdx m S j ∧ keeps c' c [50121] := by
  unfold candIdx
  by_cases h : j < S
  · refine_spec_ifLtN_true_7
    config_simp; rw [hrj, hd, ite_eq_left h]
  · refine_spec_ifLtN_false_5
    config_simp; rw [hrj, hs, ite_eq_right h]


/-- The block `found5`. -/
theorem found5_exec (hw : WordsBounded W c)
    (h02 : c.nreg 50202 = hc) (hW : 5 ≤ W) :
    runsEq P W found5 c 3 c', (c'.nreg 50210 = 1 ∧ c'.nreg 50211 = 5 ∧ c'.nreg 50212 = hc) := by
  exec_block
  all_goals grind

/-- The block `foundT`. -/
theorem foundT_exec (hw : WordsBounded W c)
    (h121 : c.nreg 50121 = i) (h81 : c.nreg 50081 = 6) (h02 : c.nreg 50202 = hc)
    (hW : i + 6 ≤ W) :
    runsEq P W foundT c 3 c',
      (c'.nreg 50210 = 1 ∧ c'.nreg 50211 = i + 6 ∧ c'.nreg 50212 = hc) := by
  exec_block
  all_goals grind

/-- The block `foundIn`. -/
theorem foundIn_exec (hw : WordsBounded W c) :
    runsEq P W foundIn c 2 c', c'.nreg 50211 = c.nreg 50201 ∧
      c'.nreg 50212 = c.nreg 50202 ∧ c'.nreg 50210 = c.nreg 50210 := by
  exec_block
  grind

/-- **Inside an edge of the tour or the up-slit edge.** -/
theorem intArr_exec
    (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e)
    (h02 : c.nreg 50202 = hc) (h03 : c.nreg 50203 = ρ)
    (hd : c.nreg 10502 = dirCode C.model e) (he6 : 6 ≤ e) (hen : e < 2 * C.m + 7)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) (ht1 : C.model.param P.sheared ⟨e, hc⟩ < 1)
    (hhn : hc ≤ P.n) (hWn : 2 * C.m + 7 ≤ W) :
    runs P W intArr c 60 c', ArrRes P C e hc ρ c' := by
  have hn7 : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n _
  have hm1 := C.one_le
  obtain_c₁_8
  have hE₁ := hE.keep w₁
    (exec_frameB e₁ (B := fun r => r == 50210) (by decide)).2.2.1
    fun r hr => r₁ r (ne_of_mem_of_not_mem hr (by decide))
  by_cases h0 : c₁.nreg 50210 < c₁.nreg 50032
  · rw_p32
    have hh := hgt_pos_of_param_pos ht
    -- the tour position of the edge
    have e₂ := Exec.subN (P := P) w₁ 50120 50201 50081
    set c₂ := { c₁ with nreg := upd c₁.nreg 50120 (c₁.nreg 50201 - c₁.nreg 50081) }
      with hc₂
    have hE₂ := hE₁.step e₂ (by decide)
    have q120 : c₂.nreg 50120 = e - 6 := by
      rw [hc₂]; simp only [upd_same]; rwd [r₁, h01, hE₁.r81]
    obtain ⟨c₃, k₃, e₃, hk₃, f₃, -, k58, k59, k89, k77⟩ := auto tvIdx_exec c₂
    have hE₃ := auto hE₂.frame f₃ e₃.wb_right
    have w₃ := e₃.wb_right
    have s₃ : c₃.nreg 50202 = hc := by
      grind
    have i₃ : c₃.nreg 50120 = e - 6 := by grind
    by_cases hlt : c₃.nreg 50120 < c₃.nreg 50058
    · rw [i₃, k58] at hlt
      set i := e - 6 with hi
      have hS := C.sideS_lt C.sideBeta
      set S := C.sideS C.sideBeta with hSdef
      have hjx :=
        (tour_mod hS hlt).symm
      rw [hjx] at k77
      have hjlt := Nat.mod_lt (S + i) (show 0 < 2 * C.m by omega)
      obtain ⟨c₄, k₄, e₄, hk₄, q⟩ : runsEq P W (block [.subN 50224 50058 50032, .subN 50224 50224 50077]) c₃ 2 c₄,
        (c₄.nreg 50224 = 2 * C.m - 1 - (S + i) % (2 * C.m) ∧
            keeps c₄ c₃ [50224]) := by
        exec_block <;> grind
      obtain ⟨q224, r₄⟩ := q
      obtain ⟨c₅, k₅, e₅, hk₅, q121, r₅⟩ := auto candGen_exec (P := P) (rs := 50059)
        (rd := 50089) c₄
        e₄.wb_right _ _
        q224 hS
      obtain ⟨tw1, tw2, tw3⟩ := tour_twin C hlt
      rw [← show tourTwin C i = candIdx C.m S (2 * C.m - 1 - (S + i) % (2 * C.m)) from rfl] at q121
      obtain ⟨c₆, k₆, e₆, hk₆, q10, q11, q12⟩ := auto foundT_exec (P := P) c₅ e₅.wb_right q121
        (by rwd [r₅, r₄, hE₃.r81])
        (by rwd [r₅, r₄, s₃])
      refine ⟨c₆, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; e₃ ;;
        auto .ifLtN_true _ (e₄ ;; e₅ ;; e₆)), by omega,
        found_twin (by omega) hhn ?_ q10 q11 q12⟩
      rw [show e = i + 6 by omega] at hn ht ht1 ⊢
      exact twin_left _ _ hh tw2 tw3 ht ht1 (dirOf_cases ρ) hn
    · rw [i₃, k58] at hlt
      have_he
      subst he'
      obtain ⟨c₄, k₄, e₄, hk₄, q10, q11, q12⟩ := auto found5_exec (P := P) c₃
      refine ⟨c₄, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; e₃ ;;
        auto .ifLtN_false), by omega,
        found_twin (by omega) hhn ?_ q10 q11 q12⟩
      exact twin_left _ _ hh (slit_twin C).1 (slit_twin C).2 ht ht1 (dirOf_cases ρ) hn
  · obtain ⟨c₂, k₂, e₂, hk₂, q11, q12, q10⟩ := foundIn_exec (P := P) c₁ w₁
    refine ⟨c₂, _, e₁ ;; .ifLtN_false h0 e₂, by omega,
      found_here (by omega) ht.le ht1 hhn (b₁.2.1 (by have := b₁.1; omega)) ?_ ?_ ?_⟩
    · rw [q10]; have := b₁.1; omega
    all_goals grind

end


/-! ## The contract -/

/-- The input condition of `arrivalPos`: that of `leftSec`, a simple host polygon, and the walk
indices within the word bound. -/
def ArrIn (P : Polygon) (W : ℕ) (C : Chain) (c : Config) : Prop :=
  LeftIn P W C c ∧ C.P.Simple ∧ 2 * C.m + 7 ≤ W

/-- The output condition of `arrivalPos`. -/
def ArrOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  ArrRes P C (c.nreg 50201) (c.nreg 50202) (c.nreg 50203) c'

/-- **Contract of `arrivalPos`** (at most `35000` steps): an arrival position of the point of
`(e, h)` for the ray arriving in direction `-dirOf ρ`, as a proper position, or the flag `0` if
there is none (`ArrRes`). -/
theorem arrivalPos_meets : Meets arrivalPos primBands (PrimPre ArrIn) (PrimPost ArrOut)
    (fun _ _ => 35000) := by
  refine prim_meets (by grind) wr_arrivalPos ?_
  intro P W H C c₀ c _hC hE ⟨⟨hen, ⟨hp0, hp1, hhn⟩, hy⟩, hP, hWn⟩ hinp
  have_i01
  have i03 := auto hinp 50203
  unfold ArrOut
  set e := c₀.nreg 50201 with he_def
  set hc := c₀.nreg 50202 with hc_def
  set σ := c₀.nreg 50203 with hσ_def
  set_M_2
  have hlen := hE.hlen
  have_e₁
  have q01 := auto g₂ 50201
  have q02 := auto g₂ 50202
  have q03 := auto g₂ 50203
  by_cases hsm : e < 6
  · -- the box block
    obtain ⟨c', k, ex, hk, b⟩ := auto boxArr_exec c₂ hE₂ hP q01 q02 q03 d₂ hsm (auto box_param_pos C)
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
  have lh : (SymPt.vtx (hc - 1)).Lt P.n := by grind [SymPt.Lt]
  have_ia₅
  obtain_c₆
  -- registers kept since `c₂`
  have g₇ : agreesOn r c₇ c₂, r = 50201 ∨ r = 50203 ∨ r = 10502 ∨ r = 50202 := by
    intro r hr
    rwd [f₇.1 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
      f₆.1 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide),
      r₅, f₄.1 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide), hc₃]
    simp only
    rwd [upd_other]
  have_b70
  rw_vtx
  · rw_r32
    · rw_r32_2
      obtain ⟨c', k, ex, hk, b⟩ := auto vtxArr_exec (hc := hc) c₇ hE₇ hP (by rw [g₇ _ (Or.inl rfl), q01])
        (by rwd [g₇, q03]) _ _ hWn
        (auto (param_eq_zero_iff _ _ _).2)
      exact_c
    · have_p71
      obtain_c_11
      exact_c_2
  · have_p70
    obtain_c_11
    exact_c_3
