module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTIntKey
public import Chazelle.Core.ShootCutOrig
public import Chazelle.Core.SweepPrimAbs

/-!
# WP-E, the candidate test on the RAM: abscissa records in the interior model

The running minimum of the shot wrapper compares two hits by abscissa with `absCmp`, which reads
**abscissa records** (`AbsRec`: kind `1` and a symbolic point with that abscissa).  In a chain
model `absKey` computes them; in the interior model of `Q` every walk position is a symbolic point
of `Q`:

* `⟨e, 0⟩` is the vertex `iIdx bit n e` of `Q`;
* `⟨e, h + 1⟩` is the point `onEdge E h` of the edge `E = iEdgeIdx bit n e` of `Q` carrying the
  walk edge `e` (`ShootCut.pos_eq_onEdge`).

`iRec a b` writes that record into `50210 … 50213` (`iRec_exec`), with the radius
`coordBound Q + 1`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim SignK

variable {bit n e h a b : ℕ} {c : Config}

variable {P : Polygon} {W : ℕ}

/-! ## Mathematics -/

/-- The index of the edge of `Q` carrying the edge `e` of the interior walk. -/
def iEdgeIdx (bit n e : ℕ) : ℕ := if bit = 1 then e else if e + 1 < n then n - 2 - e else n - 1

attribute [grind =] iEdgeIdx

/-- The symbolic point of the position `⟨e, h⟩` of the interior walk. -/
def iSym (bit n e h : ℕ) : SymPt :=
  if h = 0 then .vtx (iIdx bit n e) else .onEdge (iEdgeIdx bit n e) (h - 1)

section
variable (hn : 3 ≤ n) (he : e < n)
include hn he

theorem iSym_lt (hh : h ≤ n) : (iSym bit n e h).Lt n := by
  grind [iSym, SymPt.Lt]

/-- The walk edge `e` joins consecutive vertices of `Q`. -/
theorem iIdx_edgeOK :
    HostEdgeOK n (.vtx (iIdx bit n e)) (.vtx (iIdx bit n ((e + 1) % n))) := by
  simp only [HostEdgeOK, iIdx]
  rcases Nat.lt_or_ge (e + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs
    · left; rw [Nat.mod_eq_of_lt h1]
    · right; rw [auto Nat.mod_eq_of_lt]; omega
  · have : e + 1 = n := by omega
    rw [this, Nat.mod_self]
    split_ifs
    · left; rw [← this, Nat.mod_self]
    · right; rw [show n - 1 - 0 + 1 = n by omega, Nat.mod_self]; omega

theorem iIdx_ne :
    iIdx bit n e ≠ iIdx bit n ((e + 1) % n) := by
  unfold iIdx
  rcases Nat.lt_or_ge (e + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]; grind
  · rw [show e + 1 = n by omega, Nat.mod_self]; grind

/-- **The edge of `Q` carrying the walk edge** is `iEdgeIdx`. -/
theorem edgeOf_iIdx :
    ShootCut.edgeOf n (.vtx (iIdx bit n e)) (.vtx (iIdx bit n ((e + 1) % n))) = iEdgeIdx bit n e := by
  have hmod : (e + 1) % n = if e + 1 < n then e + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show e + 1 = n by omega, Nat.mod_self]
  by_cases hb : bit = 1
  · grind [ShootCut.edgeOf]
  · have hne : n - 1 - (e + 1) % n ≠ (n - 1 - e + 1) % n := by
      rw [hmod]
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; rw [auto ite_eq_left, show n - 1 - 0 + 1 = n by omega, Nat.mod_self]; omega
      · rwd [Nat.mod_eq_of_lt]; grind
    grind [ShootCut.edgeOf]

end

section
variable (hG : P.GoodEnv) (hbit : bit = 1 ↔ P.sheared.LeftInside)
include hG hbit

/-- **The point of a position of the interior walk** is its symbolic point. -/
theorem interior_pos_sym
    (he : e < P.n) :
    P.sheared.interiorModel.pos P.sheared ⟨e, h⟩ = (iSym bit P.n e h).eval P.sheared := by
  have_hn
  have hn3 := hG.1.1
  rcases h with _ | k
  · simp only [Model.pos, Model.param, iSym, ite_true, SymPt.eval, Geometry.lerp_zero]
    exact interior_wa hbit he
  · have hD := ShootCut.goodEnv_distinct hG
    have ha := interior_wa hbit he
    have hb := interior_wb hbit he
    have hi := iIdx_lt (bit := bit) he
    have hj := iIdx_lt (bit := bit) (Nat.mod_lt (e + 1) (show 0 < P.n by omega))
    have := auto ShootCut.pos_eq_onEdge P.sheared.interiorModel hD _ (h := k) (sp₁ := .vtx (iIdx bit P.n e)) (sp₂ := .vtx (iIdx bit P.n ((e + 1) % P.n)))
      ha hb (by grind [SymPt.Lt]) (by grind [SymPt.Lt])
      (by grind [iIdx_edgeOK])
      (by rw [ha, hb]; exact hD _ _ (by omega) (by omega) (iIdx_ne hn3 he))
    grind [edgeOf_iIdx, iSym]

/-- **The abscissa of a proper position of the interior walk** is below `coordBound Q + 1`. -/
theorem interior_abs_lt
    {x : WPos} (he : x.edge < P.n) (hp : P.sheared.interiorModel.ProperPos P.sheared P.n x) :
    |(P.sheared.interiorModel.pos P.sheared x).1| < P.sheared.coordBound + 1 := by
  have_hn
  have hi := iIdx_lt (bit := bit) he
  have hj := iIdx_lt (bit := bit) (Nat.mod_lt (x.edge + 1) (show 0 < P.n by
    omega))
  have b1 := auto Jordan.abs_fst_vtx_le_coordBound P.sheared (i := iIdx bit P.n x.edge)
  have b2 := auto Jordan.abs_fst_vtx_le_coordBound P.sheared (i := iIdx bit P.n ((x.edge + 1) % P.n))
  obtain ⟨t0, t1, -⟩ := hp
  simp only [Model.pos, Geometry.lerp_fst]
  rw [interior_wa hbit he, interior_wb hbit he]
  set t := P.sheared.interiorModel.param P.sheared x
  set u := (P.sheared.vtx (iIdx bit P.n x.edge)).1
  set v := (P.sheared.vtx (iIdx bit P.n ((x.edge + 1) % P.n))).1
  rw [show u + t * (v - u) = (1 - t) * u + t * v by ring]
  have h1 : |(1 - t) * u + t * v| ≤ (1 - t) * |u| + t * |v| := by
    calc |(1 - t) * u + t * v| ≤ |(1 - t) * u| + |t * v| := abs_add_le _ _
      _ = (1 - t) * |u| + t * |v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg t0]
  have h2 : (1 - t) * |u| + t * |v| ≤ P.sheared.coordBound := by
    nlinarith
  linarith

end

/-! ## The machine -/

/-- The edge index for the reversed orientation: `n - 2 - e`, or `n - 1` at the last edge. -/
def iNxt (a : ℕ) : Stmt :=
  .instr (.addN 50217 a 50216) ;;
    .ifLtN 50217 50215 (block [.subN 50212 50215 50217, .subN 50212 50212 50216])
      (.instr (.subN 50212 50215 50216))

/-- The index for the reversed orientation (`bit ≠ 1`). -/
def iFix (a b : ℕ) : Stmt :=
  .ifLtN 83022 b (iNxt a) (block [.subN 50212 50215 50216, .subN 50212 50212 a])

/-- **The abscissa record of an interior position** `(a, b)` into `50210 … 50213`. -/
def iRec (a b : ℕ) : Stmt :=
  block [.loadN 50214 83020, .inputSize 50215, .constN 50216 1, .constN 50210 1,
      .copyN 50212 a, .constN 50211 0] ;;
    .ifLtN 83022 b (block [.constN 50211 1, .subN 50213 b 50216]) .skip ;;
      .ifLtN 50214 50216 (iFix a b) (.ifLtN 50216 50214 (iFix a b) .skip)

/-- The registers written by `iRec`. -/
def BiR (r : ℕ) : Bool := decide (50210 ≤ r ∧ r < 50218)

attribute [grind =] BiR

theorem wr_iRec (a b : ℕ) : wr BiR (iRec a b) = true := by
  simp only [iRec, iFix, iNxt, wr, block, wrOK, BiR]
  decide

/-- The registers written by `iFix`. -/
def Bfx (r : ℕ) : Bool := r == 50212 || r == 50217

attribute [grind =] Bfx

set_option hygiene false

local macro "refine_ex" : tactic => `(tactic| (
    refine ⟨_, _, ex, by omega, ?_, exec_frameB ex (by
      simp only [iNxt, wr, block, wrOK, Bfx]; decide)⟩))

/-- **The reversed index**: `iFix` puts `n - 1 - e` (vertex) or `iEdgeIdx` (edge) into `50212`. -/
theorem iFix_exec (hw : WordsBounded W c) (hW : P.n + 3 ≤ W)
    (h15 : c.nreg 50215 = P.n) (h16 : c.nreg 50216 = 1) (h22 : c.nreg 83022 = 0)
    (ha : c.nreg a < P.n) (hab : a ≠ 50212 ∧ a ≠ 50217) :
    runs P W (iFix a b) c 6 c', c'.nreg 50212 = (if c.nreg b = 0 then P.n - 1 - c.nreg a
        else if c.nreg a + 1 < P.n then P.n - 2 - c.nreg a else P.n - 1) ∧
      FrameB Bfx c c' := by
  unfold iFix
  by_cases hb : c.nreg 83022 < c.nreg b
  · have e₁ := auto Exec.addN (P := P) hw 50217 a 50216
    set c₁ := { c with nreg := upd c.nreg 50217 (c.nreg a + c.nreg 50216) } with hc₁
    have v17 : c₁.nreg 50217 = c.nreg a + 1 := by grind
    have v15 : c₁.nreg 50215 = P.n := by grind
    have v16 : c₁.nreg 50216 = 1 := by grind
    by_cases hl : c₁.nreg 50217 < c₁.nreg 50215
    · obtain ⟨c', k, e, hk, v12, fr⟩ : runsEq P W (block [.subN 50212 50215 50217, .subN 50212 50212 50216]) c₁ 2 c',
      c'.nreg 50212 = c₁.nreg 50215 - c₁.nreg 50217 - c₁.nreg 50216 ∧
          FrameB Bfx c₁ c' := by
        have ea := Exec.subN (P := P) e₁.wb_right 50212 50215 50217
        have eb := Exec.subN (P := P) ea.wb_right 50212 50212 50216
        refine ⟨_, _, Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)), rfl,
          ?_, ?_⟩
        all_goals grind
      have ex : Exec P W (.ifLtN 83022 b (iNxt a) (block [.subN 50212 50215 50216,
          .subN 50212 50212 a])) c c' _ := .ifLtN_true hb (e₁ ;; .ifLtN_true hl e)
      refine ⟨c', _, ex, by omega, ?_, exec_frameB ex (by simp only [iNxt, wr, block, wrOK, Bfx]; decide)⟩
      rw [v12, v15, v17, v16, auto ite_eq_right, ite_eq_left (by rw [v17, v15] at hl; exact hl)]
      omega
    · have ex : Exec P W (.ifLtN 83022 b (iNxt a) (block [.subN 50212 50215 50216,
          .subN 50212 50212 a])) c _ _ := .ifLtN_true hb (e₁ ;; .ifLtN_false hl (Exec.subN (P := P) e₁.wb_right 50212 50215 50216))
      refine_ex
      simp only [upd_same]
      rw [v15, v16, auto ite_eq_right, ite_eq_right (by rw [v17, v15] at hl; exact hl)]
  · have ea := Exec.subN (P := P) hw 50212 50215 50216
    have eb := Exec.subN (P := P) ea.wb_right 50212 50212 a
    have ex : Exec P W (.ifLtN 83022 b (iNxt a) (block [.subN 50212 50215 50216,
        .subN 50212 50212 a])) c _ _ :=
      .ifLtN_false hb (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)))
    refine_ex
    simp only [upd_same, ite_eq_left (show c.nreg b = 0 by omega)]
    rw [upd_other _ _ _ hab.1, h15, h16]

/-- **The abscissa record of an interior position.** -/
theorem iRec_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hw : WordsBounded W c)
 (hbit : bit = 1 ↔ P.sheared.LeftInside)
    (hmd : c.nmem (c.nreg 83020) = bit) (h22 : c.nreg 83022 = 0)
    (ha8 : 80000 ≤ a ∧ a < 90000) (hb8 : 80000 ≤ b ∧ b < 90000)
    (hp : P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c.nreg a, c.nreg b⟩)
    (he : c.nreg a < P.n) :
    runs P W (iRec a b) c 20 c',
      AbsRec P c' 50210 (P.sheared.interiorModel.pos P.sheared ⟨c.nreg a, c.nreg b⟩).1
        (P.sheared.coordBound + 1) ∧ FrameB BiR c c' := by
  have hbn : c.nreg b ≤ P.n := hp.2.2
  set e := c.nreg a with he_def
  set h := c.nreg b with hh_def
  -- the head
  obtain ⟨c₁, k₁, e₁, hk₁, q14, q15, q16, q10, q12, q11, g₁, hm₁⟩ : runsEq P W (block [.loadN 50214 83020, .inputSize 50215, .constN 50216 1, .constN 50210 1,
        .copyN 50212 a, .constN 50211 0]) c 6 c₁,
    c₁.nreg 50214 = bit ∧
      c₁.nreg 50215 = P.n ∧ c₁.nreg 50216 = 1 ∧ c₁.nreg 50210 = 1 ∧ c₁.nreg 50212 = e ∧
      c₁.nreg 50211 = 0 ∧ (agreesOn r c₁ c, 80000 ≤ r → r < 90000) ∧
      c₁.nmem = c.nmem := by
    exec_block
    · omega
    · omega
    · omega
    · omega
    · refine ⟨rfl, ?_, by config_simp, by config_simp, by config_simp, ?_, by config_simp,
        fun r h1 h2 => ?_, rfl⟩
      · grind
      · grind
      · simp [upd, show r ≠ 50210 by omega, show r ≠ 50211 by omega, show r ≠ 50212 by omega,
          show r ≠ 50214 by omega, show r ≠ 50215 by omega, show r ≠ 50216 by omega]
  have ga := g₁ a ha8.1 ha8.2
  have gb := g₁ b hb8.1 hb8.2
  have g22 := auto g₁ 83022
  obtain ⟨c₂, k₂, e₂, hk₂, r10, r11, r13, r12, r14, r15, r16, g₂, F₂⟩ : runs P W (.ifLtN 83022 b (block [.constN 50211 1, .subN 50213 b 50216]) .skip) c₁ 3 c₂,
    c₂.nreg 50210 = 1 ∧ c₂.nreg 50211 = (if h = 0 then 0 else 1) ∧
      (h ≠ 0 → c₂.nreg 50213 = h - 1) ∧ c₂.nreg 50212 = e ∧ c₂.nreg 50214 = bit ∧
      c₂.nreg 50215 = P.n ∧ c₂.nreg 50216 = 1 ∧
      (agreesOn r c₂ c, 80000 ≤ r → r < 90000) ∧ FrameB BiR c₁ c₂ := by
    by_cases hb : c₁.nreg 83022 < c₁.nreg b
    · have ea := auto Exec.constN (P := P) e₁.wb_right 50211 1
      have eb := Exec.subN (P := P) ea.wb_right 50213 b 50216
      refine ⟨_, _, .ifLtN_true hb (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right))), by omega, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_,
        fun r h1 h2 => ?_, by grind⟩ <;> grind
    · refine ⟨c₁, _, .ifLtN_false hb (.skip e₁.wb_right), by omega, q10, by grind,
        by omega, q12, q14, q15, q16, g₁, FrameB.refl _ _⟩
  have ga2 := g₂ a ha8.1 ha8.2
  have hidx : runs P W (.ifLtN 50214 50216 (iFix a b) (.ifLtN 50216 50214 (iFix a b)
      .skip)) c₂ 10 c', c'.nreg 50212 = (if h = 0 then iIdx bit P.n e
        else iEdgeIdx bit P.n e) ∧ FrameB Bfx c₂ c' := by
    have fix := auto iFix_exec e₂.wb_right (a := a) (b := b) hW r15 r16 (by rw [auto g₂ 83022, h22])
      _
    rw [ga2, g₂ b hb8.1 hb8.2] at fix
    obtain ⟨c', k, ex, hk, v12, fr⟩ := fix
    have val : bit ≠ 1 → c'.nreg 50212 = (if h = 0 then iIdx bit P.n e
        else iEdgeIdx bit P.n e) := by grind
    by_cases g1 : c₂.nreg 50214 < c₂.nreg 50216
    · exact ⟨c', _, .ifLtN_true g1 ex, by omega, by omega, fr⟩
    by_cases g2 : c₂.nreg 50216 < c₂.nreg 50214
    · exact ⟨c', _, .ifLtN_false g1 (.ifLtN_true g2 ex), by omega,
        by omega, fr⟩
    · refine ⟨c₂, _, .ifLtN_false g1 (.ifLtN_false g2 (.skip e₂.wb_right)), by omega, ?_, FrameB.refl _ _⟩
      grind
  obtain ⟨c₃, k₃, e₃, hk₃, v12, F₃⟩ := hidx
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ?_,
    (exec_frameB e₁ (by simp only [wr, block, wrOK, BiR]; decide)).trans (F₂.trans (frameB_mono F₃ ((by grind))))⟩
  have hpos := interior_pos_sym hG hbit (h := h) he
  refine ⟨by
    have : 0 ≤ P.sheared.coordBound :=
      auto Finset.sum_nonneg
    linarith, Or.inr (Or.inr
    ⟨by grind, auto interior_abs_lt, iSym bit P.n e h, ?_,
      iSym_lt hG.1.1 he hbn, by grind⟩)⟩
  grind [iSym, Config.SymPtIn]
