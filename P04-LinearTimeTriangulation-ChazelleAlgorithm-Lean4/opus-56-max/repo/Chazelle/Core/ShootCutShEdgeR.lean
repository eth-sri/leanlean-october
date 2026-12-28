module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShLoad

/-!
# WP-G, part 44: the ray-shooter on one segment of a walk edge (`edgeH`)

`edgeH` answers the segment from the walk position `U` (`140263`, `140264`) to the walk position
`V` (`140265`, `140266`) on the walk edge `140262`: it loads the point records of `U` and `V`,
compares heights and abscissae with the origin, and follows the decision tree `edgeSel`,
loading the record of the position `X = (140262, h + 1)` at the height of the origin when the
height of the origin is strictly between those of `U` and `V`.  The answer is a **candidate**
(`CandAt`) in `140220 … 140226`: flag, abscissa record, walk position.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK SweepPrim

@[expose] public section

variable {S : Set Point} {A e h dst : ℕ} {x xU xV : ℝ}

/-- **A candidate answer** at `b` for the set `S`: flag `b`, abscissa record `b + 1 …`, walk
position `b + 5`, `b + 6` of the hit point. -/
def CandAt (P : Polygon) (C : Chain) (c : Config) (b : ℕ) (S : Set Point) (z : Point) (σ : ℝ) :
    Prop :=
  c.nreg b ≤ 1 ∧ (c.nreg b ≠ 1 → NoHit S z σ) ∧
    (c.nreg b = 1 → ∃ x, AbsRec P c (b + 1) x C.radius ∧ FirstHit S z σ (σ * (x - z.1)) ∧
      C.model.ProperPos P.sheared P.n ⟨c.nreg (b + 5), c.nreg (b + 6)⟩ ∧
      c.nreg (b + 5) < C.model.W.n ∧
      C.model.pos P.sheared ⟨c.nreg (b + 5), c.nreg (b + 6)⟩ = (x, z.2))

theorem FrameB.wk {B B' : ℕ → Bool} {c c' : Config} (h : FrameB B c c')
    (hB : ∀ r, B r = true → B' r = true) : FrameB B' c c' :=
  by grind

/-- The registers written by the segment machine. -/
def Bedge (r : ℕ) : Bool :=
  Bprim r || decide (50200 ≤ r ∧ r < 50203) || decide (140220 ≤ r ∧ r < 140227) ||
    decide (140262 ≤ r ∧ r < 140330)

attribute [grind =] Bedge

theorem Bedge_env (r : ℕ) (h : envR r) : Bedge r = false := by
  grind

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

/-! ## Leaves -/

/-- No candidate. -/
def cand0 : Stmt := .instr (.constN 140220 0)

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem cand0_exec (h : NoHit S z σ) :
    runsEq P W cand0 c 1 c', CandAt P C c' 140220 S z σ ∧
      FrameB Bedge c c' := by
  refine ⟨_, _, auto Exec.constN hw 140220 0, rfl,
    ⟨by simp, fun _ => h, by grind⟩, by grind⟩

/-- The candidate from the record at `A` and the position in `e`, `h`. -/
def candFrom (A e h : ℕ) : Stmt :=
  block (copies [(140221, A), (140222, A + 1), (140223, A + 2), (140224, A + 3),
    (140225, e), (140226, h)]) ;; .instr (.constN 140220 1)

theorem candFrom_exec (hW1 : 1 ≤ W)
    (hA : A + 4 ≤ 140221 ∨ 140227 ≤ A) (he : e < 140221 ∨ 140227 ≤ e)
    (hh : h < 140221 ∨ 140227 ≤ h)
    (hx : AbsRec P c A x C.radius) (hF : FirstHit S z σ (σ * (x - z.1)))
    (hp : C.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hen : c.nreg e < C.model.W.n)
    (hpos : C.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩ = (x, z.2)) :
    runsEq P W (candFrom A e h) c 7 c', CandAt P C c' 140220 S z σ ∧
      FrameB Bedge c c' := by
  obtain ⟨c₁, e₁, v₁, k₁, rr₁, m₁, rm₁, o₁⟩ := copies_exec (P := P) [(140221, A),
    (140222, A + 1), (140223, A + 2), (140224, A + 3), (140225, e), (140226, h)] c hw
    (by simp; omega) (by simp)
  simp_mem_cons_2
  obtain ⟨w1⟩ := v₁
  have e₂ := Exec.constN (P := P) e₁.wb_right 140220 1 hW1
  set c₂ := { c₁ with nreg := upd c₁.nreg 140220 1 } with hc₂
  refine ⟨c₂, _, e₁ ;; e₂, rfl, ⟨by grind, by grind, fun _ =>
    ⟨x, auto absRec_copy', hF,
      by grind⟩⟩, ?_⟩
  refine ⟨fun r hr => ?_, by grind, by
    omega, by omega,
    by omega⟩
  simp only [Bedge, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
  rw [auto (show ∀ r, r ≠ 140220 → c₂.nreg r = c₁.nreg r by grind) r, k₁ r (by simp; omega)]

end

/-! ## Ahead of the origin -/

/-- The bit "the point of the record at `A` is ahead of the origin". -/
def aheadT (A dst : ℕ) : Stmt := .ifLtN 140241 K1 (xLess A 140230 dst) (xLess 140230 A dst)

set_option hygiene false

local macro "refine_c_3" : tactic => `(tactic| (
    refine ⟨c', _, .ifLtN_true hs ex, by omega, bt.congr ?_, f⟩
    rw [show σ = -1 by
        rcases E.hσ with h | h
        · have := E.sig.2.2 h; rw [E.k1] at hs; omega
        omega]; grind))

local macro "refine_c_4" : tactic => `(tactic| (
    refine ⟨c', _, .ifLtN_false hs ex, by omega, bt.congr ?_, f⟩
    rw [E.sig.2.1 (by rw [E.k1] at hs; have := E.sig.1; omega)]; grind))

section
variable (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
include hw E

theorem aheadT_exec
    (hA : 10500 ≤ A) (hdst : 10500 ≤ dst) (hx : AbsRec P c A x C.radius)
    (hne : x ≠ z.1) :
    runs P W (aheadT A dst) c 252 c', BitIs c' dst (0 < σ * (x - z.1)) ∧
      FrameB (Bkb dst) c c' := by
  have_hW_2
  unfold aheadT
  by_cases hs : c.nreg 140241 < c.nreg K1
  · obtain ⟨c', k, ex, hk, bt, f⟩ := auto xLess_exec E.hG hW c hw hA _ hdst E.k1 (AbsRec.weak hx)
      E.ox (Or.inl hne)
    refine_c_3
  · obtain ⟨c', k, ex, hk, bt, f⟩ := auto xLess_exec E.hG hW c hw _ hA hdst E.k1 E.ox
      (AbsRec.weak hx)
    refine_c_4

/-- The bit "`V` is nearer than `U`" (the negation of `σ U.1 ≤ σ V.1`). -/
def nearT (dst : ℕ) : Stmt := .ifLtN 140241 K1 (xLess 140270 140281 dst) (xLess 140281 140270 dst)

theorem nearT_exec
    (hdst : 10500 ≤ dst) (hU : AbsRec P c 140270 xU C.radius)
    (hV : AbsRec P c 140281 xV C.radius) :
    runs P W (nearT dst) c 252 c', BitIs c' dst (¬ σ * xU ≤ σ * xV) ∧
      FrameB (Bkb dst) c c' := by
  have_hW_2
  unfold nearT
  by_cases hs : c.nreg 140241 < c.nreg K1
  · obtain ⟨c', k, ex, hk, bt, f⟩ := auto xLess_exec E.hG hW c hw _ _ hdst E.k1
      (AbsRec.weak hU) (AbsRec.weak hV) (by grind [AbsRec])
    refine_c_3
  · obtain ⟨c', k, ex, hk, bt, f⟩ := auto xLess_exec E.hG hW c hw _ _ hdst E.k1
      (AbsRec.weak hV) (AbsRec.weak hU) (by grind [AbsRec])
    refine_c_4
