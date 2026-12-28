module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimJun

/-!
# Sweep RAM primitives (WP-D2), part 13: `offCmp`

design-merge-v2 §9.6 item 6: the order of the offsets `off n g (key x)` of two proper positions
`x`, `y` of `chainModel C` from a walk vertex `g`.  The offset of a proper position is
`dOf n g x.edge + param x` (`off_key'`), so the order is lexicographic in the rotated edge index
and the parameter (`off_lt_iff`); on one non-horizontal edge the parameters compare like the
heights, in the direction of the edge (`Model.key_lt_key_iff_of_same_edge`), which is one
direction code (`dirAt`) and two sign-kernel height tests.  The height of a position is that of
vertex `h` of `Q` for the code `h + 1`, and that of the start vertex of its edge (a tour vertex)
for the code `0`.
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey WalkEmbed

@[expose] public section

/-! ## Mathematics -/

variable {g n p q W e h a b : ℕ} {x y : WPos} {P : Polygon} {H : Host} {C : Chain}

/-- **The offset of a proper position.** -/
theorem off_pos (M : Model) (Q : Polygon) (hg : g < M.W.n)
    (hx : x.edge < M.W.n) (h0 : 0 ≤ M.param Q x) (h1 : M.param Q x < 1) :
    off M.W.n g (M.key Q x) = dOf M.W.n g x.edge + M.param Q x :=
  off_key' hg hx h0 h1

theorem dOf_inj (hg : g < n) (hp : p < n) (hq : q < n) (h : dOf n g p = dOf n g q) :
    p = q := by
  rw [← add_dOf hg hp, ← add_dOf hg hq, h]

section
variable (M : Model) (Q : Polygon)

/-- **The order of the offsets** of two proper positions. -/
theorem off_lt_iff (hg : g < M.W.n)
    (hx : x.edge < M.W.n) (hx0 : 0 ≤ M.param Q x) (hx1 : M.param Q x < 1)
    (hy : y.edge < M.W.n) (hy0 : 0 ≤ M.param Q y) (hy1 : M.param Q y < 1) :
    off M.W.n g (M.key Q x) < off M.W.n g (M.key Q y) ↔
      dOf M.W.n g x.edge < dOf M.W.n g y.edge ∨
        (x.edge = y.edge ∧ M.param Q x < M.param Q y) := by
  rw [auto off_pos M Q, auto off_pos M Q]
  constructor
  · intro h
    rcases lt_trichotomy (dOf M.W.n g x.edge) (dOf M.W.n g y.edge) with h' | h' | h'
    · omega
    · grind [dOf_inj]
    · exfalso
      have : (dOf M.W.n g y.edge : ℝ) + 1 ≤ dOf M.W.n g x.edge := by exact_mod_cast h'
      linarith
  · rintro (h | ⟨h, h'⟩)
    · have : (dOf M.W.n g x.edge : ℝ) + 1 ≤ dOf M.W.n g y.edge := by exact_mod_cast h
      linarith
    grind

/-- The parameters of two positions on one edge compare like their keys. -/
theorem param_lt_iff_same_edge (he : x.edge = y.edge) :
    M.param Q x < M.param Q y ↔
      (dirCode M x.edge = 1 ∧ M.hgtY Q x < M.hgtY Q y) ∨
        (dirCode M x.edge = 2 ∧ M.hgtY Q y < M.hgtY Q x) := by
  by_cases hh : (M.wa x.edge).2 = (M.wb x.edge).2
  · grind [Model.param, dirCode]
  · have hk := Model.key_lt_key_iff_of_same_edge (Q := Q) he hh
    unfold Model.key at hk
    grind [dirCode]

end


/-! ## The machine -/

/-- The height of the position `(50201, 50202)` as a symbolic point in `50130`: the tour vertex
`e - 6` for the code `0`, the vertex `h - 1` of `Q` otherwise. -/
def yLoadX : Stmt :=
  .ifLtN 50202 50032 (.instr (.subN 50120 50201 50081) ;; tvLoad 50130)
    (block [.constN 50130 0, .subN 50131 50202 50032])

set_option hygiene false

local macro "refine_spec_ifLtN_false_5" : tactic => `(tactic| (
    refine spec_ifLtN_false (by rw [hh, hE.r32]; omega) ?_
    exec_block
    all_goals try omega
    refine ⟨by omega, ?_, fun r hr => ?_, fun r h1 h2 h3 => ?_, .vtx (h - 1), ⟨by config_simp,
      ?_⟩, by grind [SymPt.Lt], ?_⟩))

local macro "refine_c₂_2" : tactic => `(tactic| (
    refine ⟨c₂, _, .ifLtN_true (by rw [hh, hE.r32]; omega) (e₁.seq e₂), by omega, hE₂,
      fun r hr => ?_, fun r h1 h2 h3 => ?_, sp, isp, lsp, ?_⟩))

section
variable (c : Config) (hE : CEnv P W H C c)
include hE

theorem yLoadX_exec
    (he : c.nreg 50201 = e) (hh : c.nreg 50202 = h)
    (h0 : h = 0 → 6 ≤ e ∧ e < 2 * C.m + 7) (hhn : h ≤ P.n) :
    runs P W yLoadX c (27 * H.length + 45) c', CEnv P W H C c' ∧
      (agreesOn r c' c, (50200 ≤ r ∨ (10500 ≤ r ∧ r < 50000))) ∧
      (agreesOn r c' c, 50130 ≤ r → r < 50139 → (r < 50130 ∨ 50132 < r)) ∧
      ∃ s, c'.SymPtIn 50130 s ∧ s.Lt P.n ∧
        (s.eval P.sheared).2 = C.model.hgtY P.sheared ⟨e, h⟩ := by
  have hw := hE.wb
  unfold yLoadX
  by_cases hc : h < 1
  · have e₁ := Exec.subN (P := P) hw 50120 50201 50081
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sp, isp, lsp, vsp, -⟩ := auto tvLoad_exec _ (hE.step e₁ (by decide)) (i := e - 6)
      (by simp [he, hE.r81]) _ (dst := 50130)
    refine_c₂_2
    · rw [auto f₂.1 r]
      grind
    · rw [auto f₂.1 r]
      grind
    · rw [vsp, show h = 0 by omega, show e - 6 + 6 = e by omega]; rfl
  · refine_spec_ifLtN_false_5
    · exact hE.keep ‹_› rfl fun r hr => by
        simp_envRegs
        simp only [upd]; split_ifs <;> omega
    · simp_upd
    · simp_upd
    · config_simp; rw [hh, hE.r32]
    · obtain_h
      rfl

/-- The height of the position `(50203, 50204)` as a symbolic point in `50136`: the tour vertex
`e - 6` for the code `0`, the vertex `h - 1` of `Q` otherwise. -/
def yLoadY : Stmt :=
  .ifLtN 50204 50032 (.instr (.subN 50120 50203 50081) ;; tvLoad 50136)
    (block [.constN 50136 0, .subN 50137 50204 50032])

theorem yLoadY_exec
    (he : c.nreg 50203 = e) (hh : c.nreg 50204 = h)
    (h0 : h = 0 → 6 ≤ e ∧ e < 2 * C.m + 7) (hhn : h ≤ P.n) :
    runs P W yLoadY c (27 * H.length + 45) c', CEnv P W H C c' ∧
      (agreesOn r c' c, (50200 ≤ r ∨ (10500 ≤ r ∧ r < 50000))) ∧
      (agreesOn r c' c, 50130 ≤ r → r < 50139 → (r < 50136 ∨ 50138 < r)) ∧
      ∃ s, c'.SymPtIn 50136 s ∧ s.Lt P.n ∧
        (s.eval P.sheared).2 = C.model.hgtY P.sheared ⟨e, h⟩ := by
  have hw := hE.wb
  unfold yLoadY
  by_cases hc : h < 1
  · have e₁ := Exec.subN (P := P) hw 50120 50203 50081
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sp, isp, lsp, vsp, -⟩ := auto tvLoad_exec _ (hE.step e₁ (by decide)) (i := e - 6)
      (by simp [he, hE.r81]) _ (dst := 50136)
    refine_c₂_2
    · rw [auto f₂.1 r]
      grind
    · rw [auto f₂.1 r]
      grind
    · rw [vsp, show h = 0 by omega, show e - 6 + 6 = e by omega]; rfl
  · refine_spec_ifLtN_false_5
    · exact hE.keep ‹_› rfl fun r hr => by
        simp_envRegs
        simp only [upd]; split_ifs <;> omega
    · simp_upd
    · simp_upd
    · config_simp; rw [hh, hE.r32]
    · obtain_h
      rfl

end


/-- Output two bits. -/
def offOut (a b : ℕ) : Stmt := block [.constN 50210 a, .constN 50211 b]

/-- The height comparison on one walk edge: the two height bits, swapped for a descending edge. -/
def offHgt : Stmt :=
  yLoadX ;; yLoadY ;; kbit 50130 50136 50130 1 50150 ;;
    kbit 50136 50130 50136 1 50151 ;;
      .ifLtN 50032 10502 (block [.copyN 50210 50151, .copyN 50211 50150])
        (block [.copyN 50210 50150, .copyN 50211 50151])

/-- Both positions on one walk edge: its direction code, then `offHgt` unless horizontal. -/
def offSame : Stmt :=
  .instr (.copyN 50002 50201) ;; dirAt ;; .ifLtN 10502 50032 (offOut 0 0) offHgt

/-- The rotated edge indices `50142`, `50144` (with `50143 = n - g`). -/
def offHead : Stmt :=
  block [.addN 50140 50053 50053, .addN 50140 50140 50081, .addN 50140 50140 50032,
      .subN 50143 50140 50205] ;;
    candR 50201 50205 50143 50142 ;; candR 50203 50205 50143 50144

/-- **`offCmp`** (positions `(50201, 50202)`, `(50203, 50204)`, base vertex `50205`): the bits of
`off x < off y` (`50210`) and `off y < off x` (`50211`). -/
def offCore : Stmt :=
  offHead ;; .ifLtN 50142 50144 (offOut 1 0) (.ifLtN 50144 50142 (offOut 0 1) offSame)

/-- **The primitive `offCmp`.** -/
def offCmp : Stmt := pHead ;; offCore

theorem wr_offCmp : wr Bprim offCmp = true := by decide

/-- The machine offset of a walk vertex. -/
theorem dOf_eq (hg : g < n) (hp : p < n) :
    (if p < g then p + (n - g) else p - g) = dOf n g p := by
  unfold dOf
  split_ifs with h
  · rw [auto Nat.mod_eq_of_lt]; omega
  · rwd [show p + n - g = (p - g) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]

/-- The input condition of `offCmp`: two proper positions of the walk and a walk vertex; a
position with height code `0` is a vertex of the tour or of the up-slit edge (`6 ≤ e`); the walk
indices within the word bound. -/
def OffIn (P : Polygon) (W : ℕ) (C : Chain) (c : Config) : Prop :=
  c.nreg 50201 < C.model.W.n ∧ c.nreg 50203 < C.model.W.n ∧
    c.nreg 50205 < C.model.W.n ∧
    C.model.ProperPos P.sheared P.n ⟨c.nreg 50201, c.nreg 50202⟩ ∧
    C.model.ProperPos P.sheared P.n ⟨c.nreg 50203, c.nreg 50204⟩ ∧
    (c.nreg 50202 = 0 → 6 ≤ c.nreg 50201) ∧ (c.nreg 50204 = 0 → 6 ≤ c.nreg 50203) ∧
    2 * C.m + 7 ≤ W

/-- The output condition of `offCmp`. -/
def OffOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  let M := C.model
  let ox := off M.W.n (c.nreg 50205) (M.key P.sheared ⟨c.nreg 50201, c.nreg 50202⟩)
  let oy := off M.W.n (c.nreg 50205) (M.key P.sheared ⟨c.nreg 50203, c.nreg 50204⟩)
  BitIs c' 50210 (ox < oy) ∧ BitIs c' 50211 (oy < ox)

theorem offOut_exec (c : Config) (hw : WordsBounded W c)
    (ha : a ≤ 1) (hb : b ≤ 1) (hW : 1 ≤ W) {p q : Prop} (hp : a = 1 ↔ p) (hq : b = 1 ↔ q) :
    runsEq P W (offOut a b) c 2 c', BitIs c' 50210 p ∧ BitIs c' 50211 q := by
  exec_block
  all_goals grind [BitIs]

/-- **Contract of `offCmp`** (at most `11000` steps). -/
theorem offCmp_meets : Meets offCmp primBands (PrimPre OffIn) (PrimPost OffOut)
    (fun _ _ => 11000) := by
  refine prim_meets (by grind) wr_offCmp ?_
  intro P W H C c₀ c _hC hE ⟨hx, hy, hg, ⟨hx0, hx1, hxn⟩, ⟨hy0, hy1, hyn⟩, hx6, hy6, hWm⟩ hinp
  unfold OffOut
  dsimp only
  have_i01
  have i03 := auto hinp 50203
  have i04 := auto hinp 50204
  have i05 := auto hinp 50205
  set px := c₀.nreg 50201
  set qx := c₀.nreg 50202
  set py := c₀.nreg 50203
  set qy := c₀.nreg 50204
  set g := c₀.nreg 50205
  set M := C.model with hM
  have hn : M.W.n = 2 * C.m + 7 := C.sideWalk_n _
  have hlen := hE.hlen
  set x : WPos := ⟨px, qx⟩
  set y : WPos := ⟨py, qy⟩
  have hlt := off_lt_iff M P.sheared hg hx hx0 hx1 hy hy0 hy1
  have hgt := off_lt_iff M P.sheared hg hy hy0 hy1 hx hx0 hx1
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.addN 50140 50053 50053,
      .addN 50140 50140 50081, .addN 50140 50140 50032, .subN 50143 50140 50205]) c 4 c₁,
    (c₁.nreg 50140 = M.W.n ∧ c₁.nreg 50143 = M.W.n - g ∧
        keeps c₁ c [50140, 50143]) := by
    have hw := hE.wb
    exec_block
    all_goals try (config_simp; rw [hE.r53]; omega)
    all_goals try (config_simp; rw [hE.r53, hE.r81]; omega)
    all_goals try (config_simp; rw [hE.r53, hE.r81, hE.r32]; omega)
    refine ⟨rfl, ?_, ?_, by grind⟩
    · config_simp; rw [hE.r53, hE.r81, hE.r32, hn]; ring
    · config_simp; rw [hE.r53, hE.r81, hE.r32, hn, i05]; ring_nf
  obtain ⟨q40, q43, r₁⟩ := q
  obtain ⟨c₂, k₂, e₂, hk₂, v42, r₂⟩ := auto candR_exec (P := P) (j := 50201) (s := 50205) (d := 50143)
    (dst := 50142) c₁ e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, v44, r₃⟩ := auto candR_exec (P := P) (j := 50203) (s := 50205) (d := 50143)
    (dst := 50144) c₂ e₂.wb_right
  have d42 : c₃.nreg 50142 = dOf M.W.n g px := by
    grind [dOf_eq]
  have d44 : c₃.nreg 50144 = dOf M.W.n g py := by
    grind [dOf_eq]
  have eH : Exec P W offHead c c₃ (k₁ + (k₂ + k₃)) := e₁.seq (e₂.seq e₃)
  by_cases hd1 : c₃.nreg 50142 < c₃.nreg 50144
  · rw [d42, d44] at hd1
    obtain ⟨c₄, k₄, e₄, hk₄, b0, b1⟩ := auto offOut_exec (P := P) c₃ e₃.wb_right (b := 0)
      le_rfl _ _ (p := off M.W.n g (M.key P.sheared x) < off M.W.n g
        (M.key P.sheared y)) (q := off M.W.n g (M.key P.sheared y) < off M.W.n g (M.key P.sheared x))
    exact ⟨c₄, _, eH ;; auto .ifLtN_true,
      by omega, b0, b1⟩
  have t1 := hd1
  rw [d42, d44] at hd1
  by_cases hd2 : c₃.nreg 50144 < c₃.nreg 50142
  · rw [d42, d44] at hd2
    obtain ⟨c₄, k₄, e₄, hk₄, b0, b1⟩ := auto offOut_exec (P := P) c₃ e₃.wb_right (a := 0)
      _ le_rfl _ (p := off M.W.n g (M.key P.sheared x) < off M.W.n g
        (M.key P.sheared y)) (q := off M.W.n g (M.key P.sheared y) < off M.W.n g (M.key P.sheared x))
    exact ⟨c₄, _, eH ;; .ifLtN_false t1
      (auto .ifLtN_true), by omega, b0, b1⟩
  have t2 := hd2
  rw [d42, d44] at hd2
  -- the same walk edge
  have hpq : px = py := by grind
  rw [show off M.W.n g (M.key P.sheared x) < off M.W.n g (M.key P.sheared y) ↔
      M.param P.sheared x < M.param P.sheared y by
      grind, param_lt_iff_same_edge M P.sheared hpq, show off M.W.n g (M.key P.sheared y) < off M.W.n g (M.key P.sheared x) ↔
      M.param P.sheared y < M.param P.sheared x by
      grind, param_lt_iff_same_edge M P.sheared (x := y) (y := x) hpq.symm]
  simp only [x, y] at hpq ⊢
  rw [← hpq]
  -- the direction of the edge
  have e₄ := Exec.copyN (P := P) e₃.wb_right 50002 50201
  set c₄ := { c₃ with nreg := upd c₃.nreg 50002 (c₃.nreg 50201) } with hc₄
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, hE₅, d₅⟩ := auto dirAt_exec c₄ (((hE.keep e₁.wb_right
          (auto exec_frameB e₁ (B := fun r => r == 50140 || r == 50143)).2.2.1
          fun r hr => r₁ r (ne_of_mem_of_not_mem hr (by decide)) (ne_of_mem_of_not_mem hr (by decide))).keep e₃.wb_right
        (by rw [(exec_frameB e₃ (B := fun r => r == 50144) (by simp [candR, wr, wrOK])).2.2.1,
          (exec_frameB e₂ (B := fun r => r == 50142) (by simp [candR, wr, wrOK])).2.2.1])
        fun r hr => by rw [r₃ r (ne_of_mem_of_not_mem hr (by decide)),
          r₂ r (ne_of_mem_of_not_mem hr (by decide))]).frame (exec_frameB e₄ (B := fun r => r == 50002)
      (by decide)) e₄.wb_right (by decide)) (e := px)
  rw [← hM] at d₅
  have hdl := dirCode_le_two M px
  by_cases hd0 : c₅.nreg 10502 < c₅.nreg 50032
  · rw [hE₅.r32, d₅] at hd0
    obtain ⟨c₆, k₆, e₆, hk₆, b0, b1⟩ := offOut_exec (P := P) c₅ e₅.wb_right (a := 0) (b := 0)
      (by omega) (by omega) (by omega)
      (p := (dirCode M px = 1 ∧ M.hgtY P.sheared ⟨px, qx⟩ < M.hgtY P.sheared ⟨px, qy⟩) ∨
        (dirCode M px = 2 ∧ M.hgtY P.sheared ⟨px, qy⟩ < M.hgtY P.sheared ⟨px, qx⟩))
      (q := (dirCode M px = 1 ∧ M.hgtY P.sheared ⟨px, qy⟩ < M.hgtY P.sheared ⟨px, qx⟩) ∨
        (dirCode M px = 2 ∧ M.hgtY P.sheared ⟨px, qx⟩ < M.hgtY P.sheared ⟨px, qy⟩))
      (by omega) (by omega)
    exact ⟨c₆, _, eH ;; .ifLtN_false t1 (.ifLtN_false t2
      (e₄ ;; e₅ ;; .ifLtN_true (by rw [hE₅.r32, d₅]; omega) e₆)), by omega, b0, b1⟩
  have t3 := hd0
  rw [hE₅.r32, d₅] at hd0
  -- the heights
  obtain ⟨c₆, k₆, e₆, hk₆, hE₆, f6a, f6b, sx, ix, lx, vx⟩ := yLoadX_exec c₅ hE₅
    ((show ∀ r, 50200 ≤ r → r < 50210 → c₅.nreg r = c₀.nreg r by grind) 50201 (by norm_num) (by norm_num)) (by grind)
    (by grind) hxn
  obtain ⟨c₇, k₇, e₇, hk₇, hE₇, f7a, f7b, sy, iy, ly, vy⟩ := yLoadY_exec c₆ hE₆
    (e := px) (h := qy)
    (by grind)
    (by grind)
    (by grind) hyn
  have ix₇ : c₇.SymPtIn 50130 sx := symPtIn_of_eq ix (by grind)
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, b₈, t₈⟩ := kbit_exec (op := 1) (dst := 50150) hE.hG hE.hW c₇
    e₇.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lx ly lx
    ix₇ iy ix₇
  have iy₈ := symPtIn_keep iy f₈ (by grind)
  obtain ⟨c₉, k₉, e₉, hk₉, f₉, b₉⟩ := kbit_exec (op := 1) (dst := 50151) hE.hG hE.hW c₈
    e₈.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ly lx ly
    iy₈ (symPtIn_keep ix₇ f₈ (by grind)) iy₈
  have p10502 : c₉.nreg 10502 = dirCode M px := by
    rwd [f₉.1, f₈.1, f7a, f6a, d₅]
  have p32 := (auto hE₇.frame f₈ e₈.wb_right |>.frame f₉
    e₉.wb_right (by decide)).r32
  have B50 : BitIs c₉ 50150 (M.hgtY P.sheared ⟨px, qx⟩ < M.hgtY P.sheared ⟨px, qy⟩) := by
    have := BitIs.keep ⟨b₈, t₈⟩ f₉ (by decide)
    grind [SignTest]
  have B51 : BitIs c₉ 50151 (M.hgtY P.sheared ⟨px, qy⟩ < M.hgtY P.sheared ⟨px, qx⟩) := by
    grind [SignTest, BitIs]
  have w₉ := e₉.wb_right
  by_cases hd2' : c₉.nreg 50032 < c₉.nreg 10502
  · rw [p32, p10502] at hd2'
    have h2 : dirCode M px = 2 := by omega
    obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, q⟩ : runsEq P W (block [.copyN 50210 50151,
        .copyN 50211 50150]) c₉ 2 c₁₀,
      c₁₀.nreg 50210 = c₉.nreg 50151 ∧
        c₁₀.nreg 50211 = c₉.nreg 50150 := by
      exec_block; grind
    obtain ⟨q10, q11⟩ := q
    refine ⟨c₁₀, _, eH ;; .ifLtN_false t1 (.ifLtN_false t2
        (e₄ ;; e₅ ;; .ifLtN_false t3 (e₆.seq (e₇.seq (e₈.seq (e₉.seq (auto .ifLtN_true))))))), by omega, ?_, ?_⟩
    · refine (B51.of_eq q10).congr ?_; rw [h2]; simp
    · refine (B50.of_eq q11).congr ?_; rw [h2]; simp
  · rw [p32, p10502] at hd2'
    have h1 : dirCode M px = 1 := by omega
    obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, q⟩ : runsEq P W (block [.copyN 50210 50150,
        .copyN 50211 50151]) c₉ 2 c₁₀,
      c₁₀.nreg 50210 = c₉.nreg 50150 ∧
        c₁₀.nreg 50211 = c₉.nreg 50151 := by
      exec_block; grind
    obtain ⟨q10, q11⟩ := q
    refine ⟨c₁₀, _, eH ;; .ifLtN_false t1 (.ifLtN_false t2
        (e₄ ;; e₅ ;; .ifLtN_false t3 (e₆.seq (e₇.seq (e₈.seq (e₉.seq (auto .ifLtN_false))))))), by omega, ?_, ?_⟩
    · refine (B50.of_eq q10).congr ?_; rw [h1]; simp
    · refine (B51.of_eq q11).congr ?_; rw [h1]; simp
