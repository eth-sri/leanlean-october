module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepZipPieces

/-!
# Lemma 3.6 (WP-H), preprocessing part 10: one step of the zipper

For the spine position `x` (`110299`) and a side `d` (`true`: the start of the arc, `false`: its
end), `zipBody d` analyses the end of the arc, and if its key lies in the open halves of the tour
range, locates the mirror of the key, takes the arc just before (`d`) or after (`¬ d`) it, and
leaves the normalised pair with `x` (`110290 … 110292`).  `zipBody_exec`: its result is
`zipSk x` (`d`) or `zipEk x` (`¬ d`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {j x z w : ℕ}

/-- An end of the arc at a spine position: the start (`true`) or the end (`false`). -/
def endPos (N : NF) (d : Bool) (p : ℕ) : WPos :=
  if d then (N.arc (sj N p)).s else (N.arc (sj N p)).e

theorem key_endPos (C : Chain) (Q : Polygon) (N : NF) (d : Bool) (p : ℕ) :
    C.model.key Q (endPos N d p) =
      if d then sk C.model Q N p else ek C.model Q N p := by
  unfold endPos sk ek; grind

/-- The register holding the offset of the end in an arc record. -/
def offR (d : Bool) : ℕ := if d then 120011 else 110205

/-- **The environment of the zipper.** -/
structure ZEnv (P : Polygon) (W lo : ℕ) (C : Chain) (N : NF) (V : QV) (c : Config) : Prop where
  good : P.GoodEnv
  hW : 8 * P.n + 32 ≤ W
  CQ : C.P = P.sheared
  simple : C.P.Simple
  s_lt : C.s < P.n
  isNF : C.model.IsNF P.sheared N
  loc : Robust lo c.nmem fun m => LocMemOK P V m W C.model N ∧ m (V.NB + 4) = V.AB ∧
    m (V.NB + 6) = V.SB
  pk : PosK P.n C.s C.m (C.sideS C.sideBeta) (rT C) c
  rMD : c.nreg 120040 = V.MD
  rNB : c.nreg 120014 = V.NB
  rTB : c.nreg 120041 = V.TB
  rL : c.nreg 120042 = V.L
  rA : c.nreg 120030 = V.A
  rAB : c.nreg 120044 = V.AB
  rSB : c.nreg 120046 = V.SB
  r3 : c.nreg 110205 = 3

/-- The registers the zipper environment reads. -/
def ZKeep (r : ℕ) : Bool :=
  decide (120010 ≤ r ∧ r ≤ 120049) || decide (110050 ≤ r ∧ r ≤ 110054) || decide (r = 110205)

attribute [grind =] ZKeep

theorem ZEnv.stable {P : Polygon} {W lo : ℕ} {C : Chain} {N : NF} {V : QV} {c c' : Config}
    (h : ZEnv P W lo C N V c) (hr : agreesOn r c' c, ZKeep r = true)
    (hm : sameBelow lo c'.nmem c.nmem) : ZEnv P W lo C N V c' where
  good := h.good
  hW := h.hW
  CQ := h.CQ
  simple := h.simple
  s_lt := h.s_lt
  isNF := h.isNF
  loc := h.loc.transport hm
  pk := auto h.pk.congr
  rMD := by grind [rMD]
  rNB := by grind [rNB]
  rTB := by grind [rTB]
  rL := by grind [rL]
  rA := by grind [rA]
  rAB := by grind [rAB]
  rSB := by grind [rSB]
  r3 := by grind [r3]

section Facts

variable {P : Polygon} {W lo : ℕ} {C : Chain} {N : NF} {V : QV} {c : Config}

section
variable (h : ZEnv P W lo C N V c)
include h

theorem ZEnv.mem :
    LocMemOK P V c.nmem W C.model N ∧ c.nmem (V.NB + 4) = V.AB ∧
      c.nmem (V.NB + 6) = V.SB := h.loc.holds

theorem ZEnv.Qn : C.P.n = P.n := by
  rw [h.CQ]; exact shear_n _ _

end

theorem ZEnv.m_lt (h : ZEnv P W lo C N V c) : C.m < P.n := by
  have := C.m_lt; grind [Qn]

section
variable (h : ZEnv P W lo C N V c)
include h

theorem ZEnv.hD : C.P.DistinctHeights := by
  rw [h.CQ]; exact distinctHeights_of_goodEnv h.good

/-- The ends of an arc are proper walk positions on the walk. -/
theorem ZEnv.arcEnd (hj : j < N.arcs.length) (d : Bool) :
    let x := if d then (N.arc j).s else (N.arc j).e
    x.edge < 2 * C.m + 7 ∧ x.hgt ≤ C.P.n ∧ 0 ≤ C.model.param C.P x ∧
      C.model.param C.P x < 1 := by
  obtain_reg_2
  have hkey : ∀ w, C.model.ProperPos P.sheared P.sheared.n w →
      C.model.key P.sheared w < C.model.W.n → w.edge < 2 * C.m + 7 := by
    intro_w
    rw [walk_n C] at this
    exact_mod_cast this
  rw [h.CQ]
  cases d
  · exact ⟨hkey _ he harc.2.2.2.1, he.2.2, he.1, he.2.1⟩
  · exact ⟨hkey _ hs harc.2.1, hs.2.2, hs.1, hs.2.1⟩

end

end Facts

/-! ## The analysis of the end of the arc -/

/-- Copy the position and the offset, load the end, analyse it. -/
def prepS (d : Bool) : Stmt :=
  block [.copyN 110203 110299, .copyN 110204 (offR d)] ;; arcPosS ;; posA

/-- The registers written by `prepS`. -/
def BPR (r : ℕ) : Bool := decide (110100 ≤ r ∧ r ≤ 110108) || decide (110200 ≤ r ∧ r ≤ 110204)

attribute [grind =] BPR

theorem wr_prepS (d : Bool) : wr BPR (prepS d) = true := by cases d <;> decide

/-- The end of an arc read from memory. -/
theorem ZEnv.endPos_mem {P : Polygon} {W lo : ℕ} {C : Chain} {N : NF} {V : QV} {c : Config}
    (h : ZEnv P W lo C N V c) (hx : x < V.A) (d : Bool) :
    c.nmem (V.SB + x) = sj N x ∧ sj N x < V.A ∧
      c.nmem (V.AB + 5 * c.nmem (V.SB + x) + (if d then 1 else 3)) = (endPos N d x).edge ∧
      c.nmem (V.AB + 5 * c.nmem (V.SB + x) + (if d then 1 else 3) + 1) = (endPos N d x).hgt := by
  obtain ⟨hL, hAB, hSB⟩ := h.mem
  have hA := hL.A
  have hlen := NFLoc.seq_length h.isNF
  have hsq : c.nmem (V.SB + x) = sj N x := by
    rw [← hSB]; exact auto hL.nf.2.2.2.2.2.2.2.2.1 x
  have hjl : sj N x < V.A := by rw [hA]; exact auto NFLoc.seq_lt h.isNF
  obtain ⟨-, a1⟩ := auto hL.nf.2.2.2.2.2.2.1 (sj N x)
  grind [endPos]

set_option hygiene false

local macro "rw_if" : tactic => `(tactic| (
    rw [show (if d then (N.arc (sj N x)).s else (N.arc (sj N x)).e) = endPos N d x by
        unfold endPos; rfl] at hw7 hh hp0 hp1))

open Classical in
theorem prepS_exec {P : Polygon} {W lo : ℕ} {C : Chain} {N : NF} {V : QV} {c : Config}
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) (hx : c.nreg 110299 = x)
    (hxA : x < V.A) (d : Bool) :
    runs P W (prepS d) c 80 c', FrameB BPR c c' ∧
      c'.nreg 110204 = (if d then 1 else 3) ∧ c'.nreg 110203 = x ∧
      c'.nreg 110104 = (if InI C (C.model.key C.P (endPos N d x)) then 1 else 0) ∧
      (c'.nreg 110105, c'.nreg 110106) =
        ((mirPos C (endPos N d x).edge (endPos N d x).hgt).edge,
          (mirPos C (endPos N d x).edge (endPos N d x).hgt).hgt) := by
  obtain ⟨hL, -⟩ := h.mem
  obtain ⟨c₀, e₀, v03, v04, r₀⟩ : ∃ c₀, Exec P W (block [.copyN 110203 110299,
      .copyN 110204 (offR d)]) c c₀ 2 ∧ c₀.nreg 110203 = x ∧
      c₀.nreg 110204 = (if d then 1 else 3) ∧ FrameB BPR c c₀ := by
    suffices H : ∃ c₀ k, Exec P W (block [.copyN 110203 110299, .copyN 110204 (offR d)]) c c₀ k ∧
        k = 2 ∧ c₀.nreg 110203 = x ∧ c₀.nreg 110204 = (if d then 1 else 3) by
      obtain ⟨c₀, k, e, hk', a, b⟩ := H
      subst hk'
      exact ⟨c₀, e, a, b, exec_frameB e (by
          cases d <;> decide)⟩
    cases d
    · simp only [offR, Bool.false_eq_true, ite_false]
      exec_block
      refine ⟨rfl, ?_, ?_⟩ <;> config_simp
      · omega
      · exact h.r3
    · simp only [offR, ite_true]
      exec_block
      refine ⟨rfl, ?_, ?_⟩ <;> config_simp
      · omega
      · exact h.pk.one
  have h₀ : ZEnv P W lo C N V c₀ := by grind [ZEnv.stable]
  obtain ⟨hsq, hjl, hwv, hhv⟩ := h₀.endPos_mem hxA d
  have hTB := hL.TB_le
  have hSBl := hL.SB_le
  have hABl := hL.AB_le
  obtain ⟨-, hAB'⟩ := h.mem
  have hA := hL.A
  -- the load
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, v₁, v₁'⟩ := auto arcPosS_exec (P := P) e₀.wb_right h₀.rAB h₀.rSB h₀.pk.one
  rw [hwv] at v₁; rw [hhv] at v₁'
  have h₁ : ZEnv P W lo C N V c₁ := by grind [ZEnv.stable]
  -- the analysis
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, fl₂, rest₂⟩ := posA_exec (P := P) e₁.wb_right h₁.pk C.one_le h.m_lt h.s_lt (C.sideS_lt C.sideBeta)
    (rT_lt C) (by have := h.hW; omega)
  set w := (endPos N d x).edge
  set hc := (endPos N d x).hgt
  obtain ⟨hw7, hh, hp0, hp1⟩ := auto h₀.arcEnd (j := sj N x) _ d
  rw_if
  rw [v₁] at fl₂ rest₂
  obtain ⟨z₁, z₂, z₃⟩ := auto rest₂
  rw [v₁'] at z₂ z₃
  have hz : c₂.nreg 110103 = nz C w hc := by rw [z₂, ← nzN_eq, h.Qn]
  refine ⟨c₂, _, e₀ ;; e₁ ;; e₂, by omega, exec_frameB (e₀ ;; e₁ ;; e₂) (wr_prepS d), ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · rw [fl₂, hz]
    have hiff := inI_iff C h.hD (w := w) (hc := hc) hw7 hh ⟨hp0, hp1⟩
    rw [show C.model.key C.P (endPos N d x) = C.model.key C.P ⟨w, hc⟩ from rfl]
    grind [inTest]
  · rw [z₃, hz, mirN_eq]

/-! ## The located part -/

/-- Locate the mirror, test the end of the located arc, adjust, normalise. -/
def locS (d : Bool) : Stmt :=
  block [.copyN 110210 110105, .copyN 110211 110106, .copyN 50000 120040,
      .copyN 50001 120014, .copyN 50002 110105, .copyN 50003 110106] ;;
    myLoc ;; .instr (.copyN 110203 120170) ;; arcPosS ;;
      block [.copyN 110212 110100, .copyN 110100 110210] ;;
        posA ;; eqS ;; adjS d ;; normS

/-- The registers written by `locS`. -/
def BLS (r : ℕ) : Bool :=
  BL r || decide (110100 ≤ r ∧ r ≤ 110108) || decide (110200 ≤ r ∧ r ≤ 110204) ||
    decide (110210 ≤ r ∧ r ≤ 110215) ||
    decide (110290 ≤ r ∧ r ≤ 110292) || decide (50000 ≤ r ∧ r ≤ 50003)

attribute [grind =] BLS

theorem inTest_range {C : Chain} (h : inTest C z w) : 6 ≤ w ∧ w < 2 * C.m + 6 := by
  have := rT_lt C
  unfold inTest at h; grind

open Classical in
theorem locS_exec {P : Polygon} {W lo : ℕ} {C : Chain} {N : NF} {V : QV} {c : Config}
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) (hx : c.nreg 110299 = x)
    (hxA : x < V.A) (d : Bool) (ho : c.nreg 110204 = if d then 1 else 3)
    (hI : InI C (C.model.key C.P (endPos N d x)))
    (hmir : (c.nreg 110105, c.nreg 110106) =
        ((mirPos C (endPos N d x).edge (endPos N d x).hgt).edge,
          (mirPos C (endPos N d x).edge (endPos N d x).hgt).hgt)) :
    runs P W (locS d) c (5500 * (V.L + 1) + 300) c', FrameB BLS c c' ∧
      ∃ q, q < V.A ∧ ((N.F C.model P.sheared).Nonempty →
        (if d then Before C P.sheared N q (mk C (C.model.key P.sheared (endPos N d x)))
          else After C P.sheared N q (mk C (C.model.key P.sheared (endPos N d x))))) ∧
      (normP x q = none → c'.nreg 110290 = 0) ∧
      ∀ z, normP x q = some z → c'.nreg 110290 = 1 ∧ c'.nreg 110291 = z.1 ∧ c'.nreg 110292 = z.2 := by
  obtain ⟨hL, hAB', hSB'⟩ := h.mem
  have hQ := h.CQ
  have hD := h.hD
  have hA := hL.A
  set w := (endPos N d x).edge with hwdef
  set hc := (endPos N d x).hgt with hcdef
  set Y := mirPos C w hc with hYdef
  -- the end and its mirror
  obtain ⟨hsq, hjl, -⟩ := h.endPos_mem hxA d
  obtain ⟨hw7, hh, hp0, hp1⟩ := auto h.arcEnd (j := sj N x) _ d
  rw_if
  rw [show C.model.key C.P (endPos N d x) = C.model.key C.P ⟨w, hc⟩ from rfl] at hI
  have hrange := inTest_range ((inI_iff C hD (w := w) hw7 hh ⟨hp0, hp1⟩).1 hI)
  obtain ⟨hYk, hYp0, hYp1, hYh, hY6, hY7, -⟩ := mir_key C hD hrange.1 hrange.2 hh ⟨hp0, hp1⟩
  have hYnz := nz_mir C hD hrange.1 hrange.2 hh ⟨hp0, hp1⟩
  rw [← hYdef] at hYk hYp0 hYp1 hYh hY6 hY7 hYnz
  simp only [Prod.mk.injEq] at hmir
  obtain ⟨m5, m6⟩ := hmir
  -- 1. the copies
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, mm₁, -⟩ : runsEq P W (block [.copyN 110210 110105,
      .copyN 110211 110106, .copyN 50000 120040, .copyN 50001 120014, .copyN 50002 110105,
      .copyN 50003 110106]) c 6 c₁,
    c₁.nreg = upd (upd (upd (upd (upd (upd c.nreg 110210 Y.edge) 110211 Y.hgt) 50000 V.MD)
        50001 V.NB) 50002 Y.edge) 50003 Y.hgt ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    grind [ZEnv.rNB, ZEnv.rMD]
  have R₁ : agreesOn r c₁ c, r ≠ 110210 → r ≠ 110211 → (r < 50000 ∨ 50003 < r) :=
    fun r a b c' => by rw [n₁]; grind
  have h₁ : ZEnv P W lo C N V c₁ := by grind [ZEnv.stable]
  have hTB := hL.TB_le
  have hPW := h.hW
  have_hQn
  have hnW := walk_n C
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hq₂, loc1, loc2⟩ := auto myLoc_exec arcCover
    e₁.wb_right ⟨h.good, by omega, by rw [n₁]; config_simp; have := hL.md_le; omega,
      by rw [n₁, mm₁]; exact hL.chwf, C.model,
      by rw [n₁, mm₁]; exact hL.md, by rw [n₁]; grind⟩
    h.good _ (by rw [n₁, mm₁]; exact hL.md) hL.good
    (by rw [n₁, mm₁]; exact hL.nf) h.isNF (by rw [n₁]; grind [Core.Model.ProperPos, Model.param]) hL.st
    (by grind [ZEnv.rTB])
    (by grind [ZEnv.rL]) h₁.pk.zero h₁.pk.one
    (by rw [mm₁]; exact hL.tab) (by rw [← hA]; exact hL.A_lt)
    (by rw [n₁]; exact hL.NB_le) (by rw [n₁, mm₁]; config_simp; rw [← hA]; exact hL.AB_le)
    (by rw [n₁, mm₁]; config_simp; rw [← hA]; exact hL.SB_le) hTB
  have g50 : c₁.nreg 50002 = Y.edge ∧ c₁.nreg 50003 = Y.hgt := by
    rw [n₁]; grind
  rw [g50.1, g50.2] at loc1 loc2
  obtain ⟨q0, hq0d⟩ : ∃ q0, c₂.nreg 120170 = q0 := by grind
  rw [hq0d] at hq₂ loc1 loc2
  have hq0A : q0 < V.A := by omega
  have R₂ := f₂.1
  have h₂ : ZEnv P W lo C N V c₂ := by grind [ZEnv.stable]
  have e₃ := Exec.copyN (P := P) e₂.wb_right 110203 120170
  set c₃ := { c₂ with nreg := upd c₂.nreg 110203 (c₂.nreg 120170) } with hc₃
  have R₃ : keeps c₃ c₂ [110203] := by grind
  have h₃ : ZEnv P W lo C N V c₃ := auto h₂.stable
  obtain ⟨hsq', hjl', hwv', hhv'⟩ := h.endPos_mem hq0A d
  obtain ⟨hL₃, -⟩ := h₃.mem
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, v₄, v₄'⟩ := auto arcPosS_exec (P := P) e₃.wb_right (o := if d then 1 else 3) h₃.rAB h₃.rSB h₃.pk.one
    _ hq0A _ _
    _
    (by have := hL₃.SB_le; grind)
    (by have := hL₃.AB_le; grind)
  rw [show c₃.nmem = c.nmem from (f₂.2.2.1.trans mm₁), hwv'] at v₄
  rw [show c₃.nmem = c.nmem from (f₂.2.2.1.trans mm₁), hhv'] at v₄'
  set w2 := (endPos N d q0).edge
  set hc2 := (endPos N d q0).hgt
  have h₄ : ZEnv P W lo C N V c₄ := auto h₃.stable
  -- 5. the copies
  have y210 : c₄.nreg 110210 = Y.edge := by
    rwd [f₄.1, R₃, R₂, n₁]; config_simp
  obtain ⟨c₅, k₅, e₅, hk₅, n₅⟩ : runsEq P W (block [.copyN 110212 110100,
      .copyN 110100 110210]) c₄ 2 c₅,
    c₅.nreg = upd (upd c₄.nreg 110212 w2) 110100 Y.edge := by
    have w₄ := e₄.wb_right
    exec_block
    grind
  have hm₅ :=
    (auto exec_frameB e₅ (B := fun r => decide (r = 110212 ∨ r = 110100))).2.2.1
  have R₅ : keeps c₅ c₄ [110212, 110100] := fun r a b => by
    rw [n₅, auto upd_other, auto upd_other]
  have h₅ : ZEnv P W lo C N V c₅ := auto h₄.stable
  -- 6. the normalised code of the end at the mirror's walk edge
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, -, rest₆⟩ := auto posA_exec (P := P) e₅.wb_right h₅.pk C.one_le h.m_lt h.s_lt (C.sideS_lt C.sideBeta) (rT_lt C)
  have x101 : c₅.nreg 110101 = hc2 := by grind
  rw [show c₅.nreg 110100 = Y.edge by rw [n₅]; config_simp, x101] at rest₆
  obtain ⟨-, z₆, -⟩ := rest₆ hY7
  obtain ⟨c₇, k₇, e₇, hk₇, f₇, v₇⟩ := auto eqS_exec (P := P) e₆.wb_right
  have x210 : c₆.nreg 110210 = Y.edge := by
    rwd [f₆.1, R₅, y210]
  have x211 : c₆.nreg 110211 = Y.hgt := by
    rwd [f₆.1, R₅, show c₄.nreg 110211 = Y.hgt by
        rwd [f₄.1, R₃, R₂, n₁]; config_simp]
  rw [show c₆.nreg 110212 = w2 by rwd [f₆.1, n₅]; config_simp, x210, show c₆.nreg 110103 = nz C Y.edge hc2 by rw [z₆, ← nzN_eq, h.Qn], x211] at v₇
  -- 8. the adjusted arc
  have g170 : c₇.nreg 120170 = q0 := by
    grind
  have h₇ := auto h₅.stable fun r hr => by
      rw [auto f₇.1 r,
        auto f₆.1 r]
  have hAW : V.A + 1 ≤ W := by
    have a := hL.SB_le; have c' := hL.A_lt
    rcases Nat.eq_zero_or_pos V.L with h0 | h0
    all_goals grind
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, v₈⟩ := auto adjS_exec (P := P) e₇.wb_right d h₇.pk.one h₇.pk.zero h₇.rA
  rw [g170, v₇] at v₈
  -- 9. the normalised pair
  have x299 : c₈.nreg 110299 = x := by
    grind
  set q := adjN d V.A q0 (if w2 = Y.edge ∧ nz C Y.edge hc2 = Y.hgt then 1 else 0) with hqdef
  have hqA : q < V.A := by
    rw [hqdef]; unfold adjN
    split_ifs <;> first | exact predP_lt hq0A | exact succP_lt hq0A | omega
  obtain ⟨c₉, k₉, e₉, hk₉, f₉, n₉, s₉⟩ := auto normS_exec (P := P) e₈.wb_right (by rwd [f₈.1]; exact h₇.pk.one)
  rw [x299, v₈] at n₉ s₉
  refine ⟨c₉, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉, by omega, ?_, q, hqA, fun hne => ?_, n₉, s₉⟩
  · -- the frame
    refine (exec_frameB e₁ (by decide)).trans ((FrameB.mono f₂ fun r hr => by grind).trans ((exec_frameB e₃ (by decide)).trans
      ((FrameB.mono f₄ fun r hr => ?_).trans ((exec_frameB e₅ (by decide)).trans ((FrameB.mono f₆ fun r hr => ?_).trans
      ((FrameB.mono f₇ fun r hr => ?_).trans ((FrameB.mono f₈ fun r hr => ?_).trans
      (FrameB.mono f₉ fun r hr => ?_))))))))
    all_goals
      simp only [BPA, Bool.or_eq_true, decide_eq_true_eq] at hr
      simp only [BLS, Bool.or_eq_true, decide_eq_true_eq]
      omega
  · -- the semantics
    have hN := h.isNF
    have hP := h.simple
    have hkY : C.model.key P.sheared ⟨Y.edge, Y.hgt⟩ =
        mk C (C.model.key P.sheared (endPos N d x)) := by
      have := hYk; rw [hQ] at this; omega
    rw [hkY] at loc1 loc2
    have hkeq : C.model.key P.sheared (endPos N d q0) =
        mk C (C.model.key P.sheared (endPos N d x)) ↔
        (w2 = Y.edge ∧ nz C Y.edge hc2 = Y.hgt) := by
      obtain ⟨hw72, hh2, hp02, hp12⟩ := auto h.arcEnd (j := sj N q0) _ d
      rw [show (if d then (N.arc (sj N q0)).s else (N.arc (sj N q0)).e) = endPos N d q0 by
          unfold endPos; rfl] at hw72 hh2 hp02 hp12
      have := key_eq_iff C hD (w2 := w2) hY6 hY7 hYh
        hh2 ⟨hYp0, hYp1⟩ ⟨hp02, hp12⟩
      rw [hYnz] at this
      rw [← hkY, ← this, hQ]
    have hl1 : ¬ C.model.IsCut (N.F C.model P.sheared)
        (mk C (C.model.key P.sheared (endPos N d x))) →
        sideInArc (sk C.model P.sheared N q0) (ek C.model P.sheared N q0)
          (mk C (C.model.key P.sheared (endPos N d x))) := fun hc' => by
      rcases loc1 hc' with h0 | h0
      · exact absurd h0 (Set.nonempty_iff_ne_empty.1 hne)
      · exact h0
    cases d
    · -- the end: the arc just after
      simp only [Bool.false_eq_true, ite_false]
      have := auto after_of_loc
      rw [show ek C.model P.sheared N q0 = C.model.key P.sheared (endPos N false q0) by
          rfl] at this
      convert this using 1
      rw [hqdef]; unfold adjN
      by_cases he : C.model.key P.sheared (endPos N false q0) =
          mk C (C.model.key P.sheared (endPos N false x))
      · grind
      · rw [ite_eq_right he, ite_eq_right fun h' => he (hkeq.2 h')]; simp
    · simp only [ite_true]
      have := auto before_of_loc
      rw [show sk C.model P.sheared N q0 = C.model.key P.sheared (endPos N true q0) by
          rfl] at this
      convert this using 1
      rw [hqdef]; unfold adjN
      by_cases he : C.model.key P.sheared (endPos N true q0) =
          mk C (C.model.key P.sheared (endPos N true x))
      · grind
      · rw [ite_eq_right he, ite_eq_right fun h' => he (hkeq.2 h')]; simp
