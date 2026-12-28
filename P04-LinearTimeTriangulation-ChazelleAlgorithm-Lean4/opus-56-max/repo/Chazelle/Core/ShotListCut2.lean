module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListCut
public import Chazelle.Core.ShotListFrame

/-!
# Shooting at a list of arcs with holes, part 4: the cutting block

`cutB R ℓ`: the eight key comparisons (`kltSeq`), the correction of `a < b` by `offCmp` for two
interior positions of one edge (`offB`), the six tests of `cutK` (compiled formulas, `formB`)
and the selection (`selB`).  `cutB_exec`: the pieces of the arc of level `ℓ` outside its hole
(`cut1`), or the arc itself when the hole is absent, in the registers of the next level.
-/

namespace Chazelle.Core.ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## The math of the bits -/

variable {Q P : Polygon} {n uw uk kw xa ax R i W ℓ d r : ℕ} {u w k x a ka kb kx ky : ℝ}
  {c c' : Config} {H : Host} {C : Chain}

/-- A vertex position is normalised. -/
theorem normPos_vtx (M : Model) (Q : Polygon) (n x : ℕ) : NormPos M Q n ⟨x, 0⟩ := by
  grind [NormPos, Core.Model.ProperPos, Model.param]

theorem key_vtx (M : Model) (Q : Polygon) (x : ℕ) : M.key Q ⟨x, 0⟩ = x := by
  simp [Model.key, Model.param]

/-- **Lexicographic comparison of normalised positions** (not both inside one edge). -/
theorem lexLt_iff_key {M : Model} {u v : WPos} (hu : NormPos M Q n u)
    (hv : NormPos M Q n v) (hne : ¬ (u.edge = v.edge ∧ 0 < u.hgt ∧ 0 < v.hgt)) :
    LexLt u.edge (ibv u.hgt) v.edge (ibv v.hgt) ↔ M.key Q u < M.key Q v := by
  rw [auto key_lt_iff]; rfl

/-- The test `sideInArc` as a formula of three comparison bits. -/
def siaF (uw uk kw : ℕ) : BF :=
  .or (.and (.and (.var uw) (.var uk)) (.var kw)) (.and (.not (.var uw)) (.or (.var uk) (.var kw)))

theorem siaF_size (uw uk kw : ℕ) : (siaF uw uk kw).size = 12 := rfl

/-- The test `x = a` from the two comparison bits. -/
def eqF (xa ax : ℕ) : BF := .and (.not (.var xa)) (.not (.var ax))

theorem eqF_size (xa ax : ℕ) : (eqF xa ax).size = 5 := rfl

theorem siaF_eval (h1 : BitIs c uw (u < w))
    (h2 : BitIs c uk (u < k)) (h3 : BitIs c kw (k < w)) :
    (siaF uw uk kw).eval (fun r => decide (c.nreg r = 1)) = true ↔ sideInArc u w k := by
  grind [sideInArc, siaF, BF.eval, BitIs]

theorem eqF_eval (h1 : BitIs c xa (x < a))
    (h2 : BitIs c ax (a < x)) :
    (eqF xa ax).eval (fun r => decide (c.nreg r = 1)) = true ↔ x = a := by
  grind [eqF, BF.eval, BitIs]

/-! ## The blocks -/

/-- The arc registers of level `ℓ`: `rL R ℓ … rL R ℓ + 3`. -/
def rL (R ℓ : ℕ) : ℕ := R + 40 + 10 * ℓ

/-- The eight comparisons of level `ℓ`: `a < b`, `a < x`, `x < a`, `a < y`, `y < b`, `x < b`,
`x < y`, `y < x` into `R + 100 … R + 107`. -/
def cmpList (R ℓ : ℕ) : List Cmp :=
  let L := rL R ℓ
  let hx := R + 10 + 2 * ℓ
  let hy := R + 11 + 2 * ℓ
  let z := R + 30
  [(L, L + 1, L + 2, L + 3, R + 100), (L, L + 1, hx, z, R + 101), (hx, z, L, L + 1, R + 102),
    (L, L + 1, hy, z, R + 103), (hy, z, L + 2, L + 3, R + 104), (hx, z, L + 2, L + 3, R + 105),
    (hx, z, hy, z, R + 106), (hy, z, hx, z, R + 107)]

/-- `a < b` by `offCmp` when `a`, `b` are interior positions of one edge. -/
def offCall (R ℓ : ℕ) : Stmt :=
  let L := rL R ℓ
  .seq (block [.copyN 50200 (R + 34), .copyN 50201 L, .copyN 50202 (L + 1), .copyN 50203 (L + 2),
      .copyN 50204 (L + 3), .copyN 50205 (R + 30)])
    (offCmp ;; block [.copyN (R + 100) 50210])

/-- The correction of the bit `a < b`. -/
def offB (R ℓ : ℕ) : Stmt :=
  let L := rL R ℓ
  .ifLtN L (L + 2) .skip (.ifLtN (L + 2) L .skip
    (.ifLtN (R + 30) (L + 1) (.ifLtN (R + 30) (L + 3) (offCall R ℓ) .skip) .skip))

/-- The six tests of `cutK` into `R + 120`, `R + 140`, …, `R + 220`. -/
def formB (R : ℕ) : Stmt :=
  (siaF (R + 106) (R + 102) (R + 103)).compile (R + 120) ;;
    (siaF (R + 100) (R + 103) (R + 104)).compile (R + 140) ;;
      (siaF (R + 104) (R + 107) (R + 105)).compile (R + 160) ;;
        (siaF (R + 100) (R + 101) (R + 105)).compile (R + 180) ;;
          (siaF (R + 105) (R + 106) (R + 104)).compile (R + 200) ;;
            (eqF (R + 102) (R + 101)).compile (R + 220)

/-- **The cutting block of level `ℓ`.** -/
def cutB (R ℓ : ℕ) : Stmt :=
  let L := rL R ℓ
  .seq (kltSeq (R + 30) (cmpList R ℓ)) (offB R ℓ ;; formB R ;;
    selB L (R + 10 + 2 * ℓ) (R + 11 + 2 * ℓ) (R + 30) (L + 10) (L + 4) (L + 8) (R + 30 + ℓ)
      (R + 9) (R + 120) (R + 140) (R + 160) (R + 180) (R + 200) (R + 220))


/-! ## Execution: the correction of `a < b` -/

/-- **The caller's register block** `R … R + 299` lies in one band, which is neither band `0`
(the allocator) nor a band of the kernels or the oracles (`oracleBands`). -/
def RegsOK (R : ℕ) : Prop :=
  R % 10000 + 300 ≤ 10000 ∧ R / 10000 ≠ 0 ∧ R / 10000 ≠ 1 ∧ R / 10000 ≠ 3 ∧ R / 10000 ≠ 4 ∧
    R / 10000 ≠ 5 ∧ R / 10000 ≠ 6 ∧ R / 10000 ≠ 12 ∧ R / 10000 ≠ 13 ∧ R / 10000 ≠ 14 ∧
    R / 10000 ≠ 15

attribute [grind =] rL RegsOK

theorem bprim_R (hR : RegsOK R) (hi : i < 300) : Bprim (R + i) = false := by
  grind

/-- The registers written by `offB`. -/
def Boff (R : ℕ) (r : ℕ) : Bool := r == R + 100 || Bprim r || decide (50200 ≤ r ∧ r < 50210)

attribute [grind =] Boff

theorem wr_offCmp' (R : ℕ) : wr (Boff R) offCmp = true :=
  auto wr_mono wr_offCmp

theorem wr_offCall (R ℓ : ℕ) : wr (Boff R) (offCall R ℓ) = true := by
  simp [offCall, wr, block, wrOK, Boff, wr_offCmp' R]

theorem wr_offB (R ℓ : ℕ) : wr (Boff R) (offB R ℓ) = true := by
  grind [wr_offCall, wr, offB]

/-- Loading the inputs of `offCmp`. -/
theorem offLoad_exec (c : Config) (hw : WordsBounded W c) (cd L z : ℕ)
    (hLr : L + 4 ≤ 50200 ∨ 50206 ≤ L)
    (hz : z < 50200 ∨ 50206 ≤ z) :
    runsEq P W (block [.copyN 50200 cd, .copyN 50201 L, .copyN 50202 (L + 1), .copyN 50203 (L + 2),
        .copyN 50204 (L + 3), .copyN 50205 z]) c 6 c₁,
      c₁.nreg 50200 = c.nreg cd ∧ c₁.nreg 50201 = c.nreg L ∧
      c₁.nreg 50202 = c.nreg (L + 1) ∧ c₁.nreg 50203 = c.nreg (L + 2) ∧
      c₁.nreg 50204 = c.nreg (L + 3) ∧ c₁.nreg 50205 = c.nreg z ∧
      (agreesOn r c₁ c, ¬ (50200 ≤ r ∧ r < 50206)) ∧ c₁.nmem = c.nmem ∧
      c₁.nreg ALLOC = c.nreg ALLOC := by
  exec_block
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, ?_⟩ <;> (try unfold ALLOC) <;> rsimp

set_option hygiene false

local macro "exact_c_15" : tactic => `(tactic| (
    exact ⟨c, _, ex, by omega, by grind, exec_frameB ex wk⟩))

/-- **The correction of `a < b`**: afterwards the bit `R + 100` is the key order of `a`, `b`. -/
theorem offB_exec (hR : RegsOK R) (hℓ : ℓ ≤ 2) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hHW : hostWords P.n ≤ W)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg (R + 34)))
    (hC : ChainDescAt c.nmem (c.nreg (R + 34)) P.sheared H C) (hm : 2 * C.m + 7 ≤ W)
    (hroom : c.nreg ALLOC + 11000 ≤ W) (hz : c.nreg (R + 30) = 0)
    (ha : NormPos C.model P.sheared P.n (c.posR (rL R ℓ, rL R ℓ + 1)))
    (hb : NormPos C.model P.sheared P.n (c.posR (rL R ℓ + 2, rL R ℓ + 3)))
    (hae : c.nreg (rL R ℓ) < C.model.W.n) (hbe : c.nreg (rL R ℓ + 2) < C.model.W.n)
    (hbit : BitIs c (R + 100) (LexLt (c.nreg (rL R ℓ)) (ibv (c.nreg (rL R ℓ + 1)))
      (c.nreg (rL R ℓ + 2)) (ibv (c.nreg (rL R ℓ + 3))))) :
    runs P W (offB R ℓ) c 11100 c',
      BitIs c' (R + 100) (C.model.key P.sheared (c.posR (rL R ℓ, rL R ℓ + 1)) <
        C.model.key P.sheared (c.posR (rL R ℓ + 2, rL R ℓ + 3))) ∧
      FrameB (Boff R) c c' := by
  set L := rL R ℓ with hL
  set M := C.model with hM
  have_hne_of
  have wk := wr_offB R ℓ
  unfold offB
  simp only
  by_cases h1 : c.nreg L < c.nreg (L + 2)
  · have ex : Exec P W (offB R ℓ) c c _ := .ifLtN_true h1 (.skip hw)
    exact_c_15
  by_cases h2 : c.nreg (L + 2) < c.nreg L
  · have ex : Exec P W (offB R ℓ) c c _ := .ifLtN_false h1 (.ifLtN_true h2 (.skip hw))
    exact_c_15
  by_cases h3 : c.nreg (R + 30) < c.nreg (L + 1)
  swap
  · have ex : Exec P W (offB R ℓ) c c _ :=
      .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_false h3 (.skip hw)))
    exact_c_15
  by_cases h4 : c.nreg (R + 30) < c.nreg (L + 3)
  swap
  · have ex : Exec P W (offB R ℓ) c c _ :=
      .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_true h3 (.ifLtN_false h4 (.skip hw))))
    exact_c_15
  -- two interior positions of one edge: `offCmp`
  obtain ⟨c₁, k₁, e₁, hk₁, p1, p2, p3, p4, p5, p6, pr, pm, pal⟩ :=
    auto offLoad_exec (P := P) c hw (R + 34) L (R + 30)
  rw [hz] at p6
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, -⟩ := auto offCmp_meets P W c₁ e₁.wb_right
    ⟨hG, hHW, by grind, H, C, by rwa [pm, p1],
      by grind, by grind, by grind,
      by rw [p2, p3]; exact ha.1, by rw [p4, p5]; exact hb.1,
      by omega, by omega, hm⟩
  replace hk₂ : k₂ ≤ 11000 := hk₂
  obtain ⟨o1, -⟩ := post₂ H C (by rwa [pm, p1])
  have e₃ := Exec.copyN (P := P) e₂.wb_right (R + 100) 50210
  have ex : Exec P W (offB R ℓ) c _ _ :=
    .ifLtN_false h1 (.ifLtN_false h2 (.ifLtN_true h3 (.ifLtN_true h4
      (e₁ ;; e₂ ;; Exec.block_cons e₃ (Exec.block_nil e₃.wb_right)))))
  refine ⟨_, _, ex, by omega, ⟨?_, ?_⟩, exec_frameB ex wk⟩
  · simp only [upd_same]; exact o1.1
  · simp only [upd_same]
    rw [o1.2, p2, p3, p4, p5, p6]
    have kx := ha.1.1
    have ky := hb.1.1
    simp only [Config.posR] at kx ky ⊢
    rw [Nat.cast_zero]
    exact (key_lt_iff_off kx ky).symm


/-! ## Execution: the six tests -/

/-- A compiled `sideInArc` test. -/
theorem siaF_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
 (h1 : uw < d) (h2 : uk < d) (h3 : kw < d)
    (b1 : BitIs c uw (u < w)) (b2 : BitIs c uk (u < k)) (b3 : BitIs c kw (k < w)) :
    runs P W ((siaF uw uk kw).compile d) c 48 c',
      BitIs c' d (sideInArc u w k) ∧ FrameB ((siaF uw uk kw).wset d) c c' := by
  obtain ⟨c'⟩ := BF.compile_exec (P := P) hW (siaF uw uk kw) d c hw
    ⟨⟨⟨⟨h1, b1.1⟩, ⟨h2, b2.1⟩⟩, ⟨h3, b3.1⟩⟩, ⟨⟨h1, b1.1⟩, ⟨⟨h2, b2.1⟩, ⟨h3, b3.1⟩⟩⟩⟩
  grind [siaF_eval, siaF_size, BitIs]

/-- The compiled test `x = a`. -/
theorem eqF_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
 (h1 : xa < d) (h2 : ax < d) (b1 : BitIs c xa (x < a))
    (b2 : BitIs c ax (a < x)) :
    runs P W ((eqF xa ax).compile d) c 20 c', BitIs c' d (x = a) ∧
      FrameB ((eqF xa ax).wset d) c c' := by
  obtain ⟨c'⟩ := BF.compile_exec (P := P) hW (eqF xa ax) d c hw
    ⟨⟨h1, b1.1⟩, ⟨h2, b2.1⟩⟩
  grind [eqF_size, eqF_eval, BitIs]

/-- The registers written by `formB`. -/
def Bform (R : ℕ) (r : ℕ) : Bool := decide (R + 120 ≤ r ∧ r < R + 240)

attribute [grind =] Bform

theorem bitIs_keep {B : ℕ → Bool} {p : Prop} (h : BitIs c r p)
    (hf : FrameB B c c') (hr : B r = false) : BitIs c' r p := h.of_eq (hf.1 r hr)

theorem wset_lt {f : BF} (h : r < d) : f.wset d r = false := by
  grind

/-- **The six tests of `cutK`** from the eight comparison bits. -/
theorem formB_exec (R : ℕ) (c : Config) (hw : WordsBounded W c)
    (hW : 2 ≤ W)
    (bab : BitIs c (R + 100) (ka < kb)) (bax : BitIs c (R + 101) (ka < kx))
    (bxa : BitIs c (R + 102) (kx < ka)) (bay : BitIs c (R + 103) (ka < ky))
    (byb : BitIs c (R + 104) (ky < kb)) (bxb : BitIs c (R + 105) (kx < kb))
    (bxy : BitIs c (R + 106) (kx < ky)) (byx : BitIs c (R + 107) (ky < kx)) :
    runs P W (formB R) c 300 c',
      BitIs c' (R + 120) (sideInArc kx ky ka) ∧ BitIs c' (R + 140) (sideInArc ka kb ky) ∧
      BitIs c' (R + 160) (sideInArc ky kb kx) ∧ BitIs c' (R + 180) (sideInArc ka kb kx) ∧
      BitIs c' (R + 200) (sideInArc kx kb ky) ∧ BitIs c' (R + 220) (kx = ka) ∧
      FrameB (Bform R) c c' := by
  have kp : ∀ {B : ℕ → Bool} {cc cc' : Config} {r : ℕ} {p : Prop}, BitIs cc r p →
      FrameB B cc cc' → B r = false → BitIs cc' r p := bitIs_keep
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, f₁⟩ := siaF_exec (P := P) c hw hW (d := R + 120)
    (by omega) (by omega) (by omega) bxy bxa bay
  have k1 := fun {r : ℕ} {p : Prop} (h : BitIs c r p) hr =>
    kp h f₁ (wset_lt hr)
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, f₂⟩ := siaF_exec (P := P) c₁ e₁.wb_right hW (d := R + 140)
    (by omega) (by omega) (by omega) (k1 bab (by omega)) (k1 bay (by omega)) (k1 byb (by omega))
  have k2 := fun {r : ℕ} {p : Prop} (h : BitIs c₁ r p) hr =>
    kp h f₂ (wset_lt hr)
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, f₃⟩ := siaF_exec (P := P) c₂ e₂.wb_right hW (d := R + 160)
    (by omega) (by omega) (by omega) (k2 (k1 byb (by omega)) (by omega))
    (k2 (k1 byx (by omega)) (by omega)) (k2 (k1 bxb (by omega)) (by omega))
  have k3 := fun {r : ℕ} {p : Prop} (h : BitIs c₂ r p) hr =>
    kp h f₃ (wset_lt hr)
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, f₄⟩ := siaF_exec (P := P) c₃ e₃.wb_right hW (d := R + 180)
    (by omega) (by omega) (by omega) (k3 (k2 (k1 bab (by omega)) (by omega)) (by omega))
    (k3 (k2 (k1 bax (by omega)) (by omega)) (by omega))
    (k3 (k2 (k1 bxb (by omega)) (by omega)) (by omega))
  have k4 := fun {r : ℕ} {p : Prop} (h : BitIs c₃ r p) hr =>
    kp h f₄ (wset_lt hr)
  obtain ⟨c₅, k₅, e₅, hk₅, v₅, f₅⟩ := siaF_exec (P := P) c₄ e₄.wb_right hW (d := R + 200)
    (by omega) (by omega) (by omega)
    (k4 (k3 (k2 (k1 bxb (by omega)) (by omega)) (by omega)) (by omega))
    (k4 (k3 (k2 (k1 bxy (by omega)) (by omega)) (by omega)) (by omega))
    (k4 (k3 (k2 (k1 byb (by omega)) (by omega)) (by omega)) (by omega))
  have k5 := fun {r : ℕ} {p : Prop} (h : BitIs c₄ r p) hr =>
    kp h f₅ (wset_lt hr)
  obtain ⟨c₆, k₆, e₆, hk₆, v₆, f₆⟩ := eqF_exec (P := P) c₅ e₅.wb_right hW (d := R + 220)
    (by omega) (by omega)
    (k5 (k4 (k3 (k2 (k1 bxa (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    (k5 (k4 (k3 (k2 (k1 bax (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
  have k6 := fun {r : ℕ} {p : Prop} (h : BitIs c₅ r p) hr =>
    kp h f₆ (wset_lt hr)
  have fz : ∀ {f : BF} {d : ℕ} {cc cc' : Config}, FrameB (f.wset d) cc cc' → R + 120 ≤ d →
      d + f.size < R + 240 → FrameB (Bform R) cc cc' := fun h h1 h2 => (show ∀ {B : ℕ → Bool} {cc cc' : Config}, FrameB B cc cc' →
      (∀ r, B r = true → R + 120 ≤ r ∧ r < R + 240) → FrameB (Bform R) cc cc' by grind) h fun r hr => by
    grind
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega,
    k6 (k5 (k4 (k3 (k2 v₁ (by omega)) (by omega)) (by omega)) (by omega)) (by omega),
    k6 (k5 (k4 (k3 v₂ (by omega)) (by omega)) (by omega)) (by omega),
    k6 (k5 (k4 v₃ (by omega)) (by omega)) (by omega), k6 (k5 v₄ (by omega)) (by omega),
    k6 v₅ (by omega), v₆, ?_⟩
  exact (fz f₁ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₂ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₃ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₄ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₅ (by omega) (by rw [siaF_size]; omega)).trans
    (fz f₆ (by omega) (by rw [eqF_size]; omega))))))


/-! ## The cutting block -/

/-- The registers written by `cutB`. -/
def Bcut (R ℓ : ℕ) (r : ℕ) : Bool :=
  Bouts (cmpList R ℓ) r || Boff R r || Bform R r || decide (rL R ℓ + 4 ≤ r ∧ r < rL R ℓ + 14)

attribute [grind =] Bcut

/-- The pieces of the arc of level `ℓ`: `cut1` if the hole is present, else the arc. -/
noncomputable def levPieces (M : Model) (Q : Polygon) (hp : Prop) [Decidable hp] (a b : WPos)
    (x y : ℕ) : List (WPos × WPos) :=
  if hp then cut1 (M.key Q) a b ⟨x, 0⟩ ⟨y, 0⟩ else [(a, b)]

theorem cmpList_ok (hℓ : ℓ ≤ 2) : CmpOK (R + 30) (cmpList R ℓ) := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · simp only [cmpOuts, cmpList, rL, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    omega
  · simp [cmpOuts, cmpList]
  · simp only [cmpList, rL, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [cmpOuts, cmpList, rL, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      omega

/-- **The cutting block of level `ℓ`**: the pieces `levPieces` in the registers of the next
level (`rL R ℓ + 10 …`, `rL R ℓ + 4 …`, their number in `rL R ℓ + 8`). -/
theorem cutB_exec (hR : RegsOK R) (hℓ : ℓ ≤ 2) (c : Config)
    (hw : WordsBounded W c) (hW : 2 ≤ W) (hG : P.GoodEnv) (hHW : hostWords P.n ≤ W)
 (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg (R + 34)))
    (hC : ChainDescAt c.nmem (c.nreg (R + 34)) P.sheared H C) (hm : 2 * C.m + 7 ≤ W)
    (hroom : c.nreg ALLOC + 11000 ≤ W) (hz : c.nreg (R + 30) = 0)
    (ha : NormPos C.model P.sheared P.n (c.posR (rL R ℓ, rL R ℓ + 1)))
    (hb : NormPos C.model P.sheared P.n (c.posR (rL R ℓ + 2, rL R ℓ + 3)))
    (hae : c.nreg (rL R ℓ) < C.model.W.n)
    (hbe : c.nreg (rL R ℓ + 2) < C.model.W.n) :
    runs P W (cutB R ℓ) c 11500 c', PiecesAt c' (rL R ℓ + 10) (rL R ℓ + 4) (rL R ℓ + 8)
        (levPieces C.model P.sheared (c.nreg (R + 30 + ℓ) < c.nreg (R + 9))
          (c.posR (rL R ℓ, rL R ℓ + 1)) (c.posR (rL R ℓ + 2, rL R ℓ + 3))
          (c.nreg (R + 10 + 2 * ℓ)) (c.nreg (R + 11 + 2 * ℓ))) ∧
      FrameB (Bcut R ℓ) c c' := by
  set L := rL R ℓ with hL
  have hLd : L = R + 40 + 10 * ℓ := rfl
  set M := C.model with hM
  set Q := P.sheared
  set_a
  have_hX
  have in₁ : agreesOn r c₁ c, (r < R + 100 ∨ R + 108 ≤ r) := fun r hr =>
    f₁.1 r (by
      simp only [Bouts, cmpOuts, cmpList, List.map_cons, List.map_nil, List.contains_eq_mem,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not, not_or]
      omega)
  have_mem
  rw_hz
  have_gL0
  have_hA1
  have_pa
  obtain ⟨c₂, k₂, e₂, hk₂, kab, f₂⟩ := auto offB_exec hR hℓ c₁ e₁.wb_right hG hHW _ (by rwa [f₁.2.2.1, auto in₁ (R + 34)]) hm
    _ (by rw [auto in₁ (R + 30), hz])
  rw [pa, pb] at kab
  have in₂ := f₂.1
  have o₂ : ∀ r, (R + 100 < r ∧ r < R + 300) → Boff R r = false := fun r hr => by
    have := auto bprim_R hR (i := r - R)
    rw [show R + (r - R) = r by omega] at this
    grind
  have ks := fun {r : ℕ} {p : Prop} (h : BitIs c₁ r p) hr =>
    bitIs_keep h f₂ (o₂ r hr)
  -- the six tests
  obtain ⟨c₃, k₃, e₃, hk₃, t1, t2, t3, t4, t5, t6, f₃⟩ := auto formB_exec (P := P) R c₂ e₂.wb_right
    hW kab (auto ks ⟨bax.1, bax.2.trans (vtx _ _ ha hX (Or.inr rfl))⟩) _ (auto ks ⟨bay.1, bay.2.trans (vtx _ _ ha hY (Or.inr rfl))⟩) _
    (auto ks ⟨bxb.1, bxb.2.trans (vtx _ _ hX hb (Or.inl rfl))⟩)
  -- registers of `c` read by the selection
  have gsel : agreesOn r c₃ c, (r < R + 100 ∧ bandOf r = bandOf r) → ¬ (50200 ≤ r ∧ r < 50210) →
      Bprim r = false := fun r hr h5 hp => by
    grind
  have gR : ∀ i, i < 100 → c₃.nreg (R + i) = c.nreg (R + i) := fun i hi => by
    have hp := auto bprim_R hR (i := i)
    grind
  have_gR
  · -- the pieces
    rw_selPos
    have hp3 : (c₃.nreg (R + 30 + ℓ) < c₃.nreg (R + 9)) ↔ (c.nreg (R + 30 + ℓ) < c.nreg (R + 9)) := by
      rwd [gR', gR']
    unfold levPieces
    by_cases hp : c.nreg (R + 30 + ℓ) < c.nreg (R + 9)
    · rw_nreg
      omega
    · rw_nreg_2
  · -- the frame
    have_f₄
