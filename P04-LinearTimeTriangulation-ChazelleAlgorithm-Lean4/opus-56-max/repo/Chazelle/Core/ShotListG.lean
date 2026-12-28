module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListMain

/-!
# The model-generic shot list, part 1: the operation contracts and the context

`ShotListG` generalises the sweep's wrapper `ShotList.shotList` (shoot a horizontal ray at a
list of arcs with at most three vertex holes, keep the first hit) from chain models to **any**
model with a descriptor (`ModelDescAt`), in particular the interior model of `Q` (finding E7-B).
The two places where the chain wrapper uses chain primitives become parameters:

* a **key comparison** `kc a b d e` (`KeyG`): the bit `50210` is the key order of the positions
  `(a, b)` and `(d, e)` (registers of the caller's block), for two positions inside walk edges
  (height codes positive); it replaces `offCmp` in the cutting block;
* an **abscissa comparison** `xc a b d e` (`XG`): the bit `50210` is the order of the
  abscissae of the points of two positions at one height; it replaces `absKey`/`absCmp` in the
  running minimum.

Both run under the caller's **environment** `E` (a predicate on configurations that survives
the wrapper's frames, `Stable`) and the wrapper's constants (`KCtx`), write only registers of the
oracle bands other than the allocator (`OpW`), and leave the memory unchanged (`FrameB`).  The
calling convention of the chain wrapper is kept: the constants `R + 30 = 0`, `R + 31 = 1`, the
address `R + 34` of the word after the model descriptor, so `offCmp` behind a block of copies is
a key comparison of a chain model.

This file: the contracts, the shooting context `ShotCtxG` (and its frame lemma) and the running
minimum `BestG` (the hit position only; no abscissa record).
-/

namespace Chazelle.Core.ShotListG

open Machine Programs SignK SweepPrim ShotList
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## The contracts of the operations -/

variable {P : Polygon} {m m' : ℕ → ℕ} {D E E' W R k i r : ℕ} {M : Model} {Bo : Finset ℕ}
  {c c' : Config} {B : ℕ → Bool}

/-- A register of the caller's block `R … R + 299`. -/
def InB (R r : ℕ) : Prop := R ≤ r ∧ r < R + 300

attribute [grind =] InB

/-- **The write set of an operation**: registers of the oracle bands other than the allocator. -/
def OpW (B : ℕ → Bool) : Prop := ∀ r, B r = true → bandOf r ∈ oracleBands ∧ r ≠ ALLOC

/-- **An environment stable under the wrapper's frames**: writes in the oracle bands and in the
registers `R + 9 … R + 299`, memory changes at or above the allocator, a larger allocator. -/
def Stable (Bo : Finset ℕ) (W R : ℕ) (E : Config → Prop) : Prop :=
  ∀ c c' k, E c → WordsBounded W c' →
    FrameR Bo (fun r => R + 9 ≤ r ∧ r < R + 300) c c' k → E c'

/-- **The facts an operation may use**: the environment, the machine, the model descriptor at
`R` and the wrapper's constants. -/
def KCtx (P : Polygon) (W : ℕ) (M : Model) (R : ℕ) (E : Config → Prop) (c : Config) : Prop :=
  E c ∧ P.GoodEnv ∧ hostWords P.n ≤ W ∧ ModelDescAt c.nmem (c.nreg R) P.sheared M ∧
    ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg R) ∧ c.nreg (R + 30) = 0 ∧
    c.nreg (R + 31) = 1 ∧ c.nreg (R + 34) = c.nreg R + 1

/-- **Contract of a key comparison** (at most `K` steps, writes `Bk`): for two positions inside
walk edges, the bit `50210` is the key order. -/
def KeyG (P : Polygon) (W : ℕ) (M : Model) (R : ℕ) (E : Config → Prop)
    (kc : ℕ → ℕ → ℕ → ℕ → Stmt) (Bk : ℕ → Bool) (K : ℕ) : Prop :=
  ∀ a b d e, InB R a → InB R b → InB R d → InB R e → ∀ c, WordsBounded W c →
    KCtx P W M R E c →
    M.ProperPos P.sheared P.n ⟨c.nreg a, c.nreg b⟩ → c.nreg a < M.W.n → 0 < c.nreg b →
    M.ProperPos P.sheared P.n ⟨c.nreg d, c.nreg e⟩ → c.nreg d < M.W.n → 0 < c.nreg e →
    c.nreg ALLOC + K ≤ W →
    runs P W (kc a b d e) c K c',
      BitIs c' 50210 (M.key P.sheared ⟨c.nreg a, c.nreg b⟩ < M.key P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      FrameB Bk c c'

/-- **Contract of an abscissa comparison** (at most `K` steps, writes `Bx`): for two positions
whose points lie at one admissible height (`Y`), the bit `50210` is the order of their
abscissae. -/
def XG (P : Polygon) (W : ℕ) (M : Model) (R : ℕ) (E : Config → Prop) (Y : ℝ → Prop)
    (xc : ℕ → ℕ → ℕ → ℕ → Stmt) (Bx : ℕ → Bool) (K : ℕ) : Prop :=
  ∀ a b d e, InB R a → InB R b → InB R d → InB R e → ∀ c, WordsBounded W c →
    KCtx P W M R E c →
    M.ProperPos P.sheared P.n ⟨c.nreg a, c.nreg b⟩ → c.nreg a < M.W.n →
    M.ProperPos P.sheared P.n ⟨c.nreg d, c.nreg e⟩ → c.nreg d < M.W.n →
    (M.pos P.sheared ⟨c.nreg a, c.nreg b⟩).2 = (M.pos P.sheared ⟨c.nreg d, c.nreg e⟩).2 →
    Y (M.pos P.sheared ⟨c.nreg a, c.nreg b⟩).2 → c.nreg ALLOC + K ≤ W →
    runs P W (xc a b d e) c K c', BitIs c' 50210 ((M.pos P.sheared ⟨c.nreg a, c.nreg b⟩).1 <
        (M.pos P.sheared ⟨c.nreg d, c.nreg e⟩).1) ∧
      FrameB Bx c c'

/-! ## Descriptors survive memory changes above the allocator -/

section
variable (hwf : ModelDescWF P E m D) (hMD : ModelDescAt m D P.sheared M)
include hwf hMD

/-- **A well-formed model descriptor** below `E` survives a change of the memory at or above `E`
(and a larger bound), for both kinds of models. -/
theorem modelDescG_keep
    (he : sameBelow E m' m) (hE : E ≤ E') :
    ModelDescWF P E' m' D ∧ ModelDescAt m' D P.sheared M := by
  rcases hMD with ⟨h0, H, C, hC, rfl⟩ | ⟨h1, hbit, rfl⟩
  · obtain ⟨w'⟩ := auto modelDesc_keep
    grind [ModelDescAt]
  grind [ModelDescAt, ModelDescWF]

/-! ## Host regularity of the descriptor (spec amendment G10) -/

/-- **The host of a chain descriptor at `D + 1` is regular** (the shooter's precondition since
amendment G10). -/
def HReg (P : Polygon) (m : ℕ → ℕ) (D : ℕ) : Prop :=
  m D = 0 → ∀ H C, ChainDescAt m (D + 1) P.sheared H C → HostRegular P.sheared.n H

/-- Host regularity survives a change of the memory at or above the bound of a well-formed
descriptor. -/
theorem hreg_keep
    (h : HReg P m D)
    (he : sameBelow E m' m) : HReg P m' D := by
  intro_h0
  · obtain_hEb_2
    have := NFLoc.hostAt_unique (by rw [← show m' (D + 1) = m (D + 1) by grind]; exact hC.1) (hostAt_agree hC₀.1 hEb he)
    subst this
    exact h h0' H C₀ hC₀
  omega

end

/-! ## The shooting context -/

/-- **The shooting context** at `R` for the model `M`: the facts of the operations (`KCtx`), the
shooter's context `X` with room for the weight bound, the model admitted by `Ok`, the direction
bit. -/
def ShotCtxG (P : Polygon) (W : ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop) (R : ℕ)
    (M : Model) (E : Config → Prop) (c : Config) : Prop :=
  KCtx P W M R E c ∧ X.holds P c.nmem (c.nreg (R + 8)) (c.nreg ALLOC) ∧
    c.nreg (R + 7) ≤ X.cap P c.nmem (c.nreg (R + 8)) ∧ Ok P M ∧
    BitIs c (R + 35) (c.nreg (R + 6) = 1) ∧ HReg P c.nmem (c.nreg R)

/-- **The shooting context survives** a frame of the oracle bands and the registers
`R + 9 … R + 299` that keeps the registers `R … R + 8` and `R + 30 … R + 35`. -/
theorem ShotCtxG.frame {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hXl : X.CapLocal) {E : Config → Prop}
    (hS : Stable Bo W R E)
 {Wr : ℕ → Prop} (h : ShotCtxG P W X Ok R M E c)
    (hw' : WordsBounded W c') (hf : FrameR Bo Wr c c' k)
    (hWr : ∀ r, Wr r → R + 9 ≤ r ∧ r < R + 300)
    (hr : ∀ i, (i ≤ 8 ∨ (30 ≤ i ∧ i ≤ 35)) → c'.nreg (R + i) = c.nreg (R + i)) :
    ShotCtxG P W X Ok R M E c' := by
  obtain ⟨⟨hE, hG, hHW, hMD, hmwf, h30⟩, hX, hcap, hOk, hσ, hreg⟩ := h
  have hf' := hf.mono le_rfl hWr le_rfl
  obtain ⟨-, -, hmem, -, -, hA, -⟩ := hf
  have r0 : c'.nreg R = c.nreg R := by simpa using auto hr 0
  obtain ⟨mw'⟩ := auto modelDescG_keep
  refine ⟨⟨auto hS c c' k, hG, hHW, by grind⟩, ?_, ?_, hOk,
    ⟨by rwd [hr]; exact hσ.1,
      by rwd [hr, hr]; exact hσ.2⟩,
    by grind [hreg_keep]⟩
  · rwd [hr]
    exact X.mono P _ _ _ _ hA (auto X.local_ P _ _ _ _ _ hX)
  · rw [auto hr 8, auto hr 7, auto hXl P c.nmem c'.nmem]
    omega

/-- A register of the caller's block is outside a band set avoiding the block's band. -/
theorem band_RB (hR : RegsOK R) (hRB : bandOf R ∉ Bo)
    (hi : i < 300) : bandOf (R + i) ∉ Bo := by
  grind

section
variable (hB : OpW B)
include hB

/-- A register of the caller's block is not written by an operation. -/
theorem opW_R (hR : RegsOK R) (h1 : R ≤ r)
    (h2 : r < R + 300) : B r = false := by
  cases hb : B r
  · rfl
  · have := (hB r hb).1
    have h' := band_R hR (i := r - R) (by omega)
    rw [show R + (r - R) = r by omega] at h'
    grind

/-- The allocator is not written by an operation. -/
theorem opW_alloc : B ALLOC = false := by
  cases hb : B ALLOC
  · rfl
  · exact absurd rfl (hB _ hb).2

end

/-! ## The running minimum -/

/-- **The running minimum** at `R` describes the first hit of the ray from `z` in direction `σ`
on `S` in the model `M` (the hit position in `R + 21`, `R + 22`). -/
def BestG (P : Polygon) (M : Model) (R : ℕ) (c : Config) (S : Set Point) (z : Point) (σ : ℝ) :
    Prop :=
  c.nreg (R + 20) ≤ 1 ∧
    (c.nreg (R + 20) = 1 → ∃ t, FirstHit S z σ t ∧
      M.ProperPos P.sheared P.n ⟨c.nreg (R + 21), c.nreg (R + 22)⟩ ∧
      c.nreg (R + 21) < M.W.n ∧
      M.pos P.sheared ⟨c.nreg (R + 21), c.nreg (R + 22)⟩ = rayPt z σ t) ∧
    (c.nreg (R + 20) ≠ 1 → NoHit S z σ)

/-- The running minimum depends only on its registers. -/
theorem BestG.congr {S : Set Point} {z : Point}
    {σ : ℝ} (h : BestG P M R c S z σ) (e0 : c'.nreg (R + 20) = c.nreg (R + 20))
    (e1 : c'.nreg (R + 21) = c.nreg (R + 21)) (e2 : c'.nreg (R + 22) = c.nreg (R + 22)) :
    BestG P M R c' S z σ := by
  grind [BestG]
