module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListTop

/-!
# Shooting at a list of arcs with holes (shared with WP-E): the contract

`shotList sh R` shoots the horizontal ray from an origin at a list of arcs of a chain model, with
the walk edges through the origin removed ("holes"), using the ray shooter `sh`, and reports the
first hit.  It is shared by the sweep (WP-D) and the restoration (WP-E): both shoot from walk
points into the arcs of a region.

## Registers (a block `R … R + 299` in one band of the caller, `RegsOK R`)

| register | content |
|---|---|
| `R` | model descriptor of the chain model (kind `0`, the chain descriptor at `R + 1`) |
| `R + 1`, `R + 2` | base `AB` and number `K` of the arcs: four words each (start edge, start height code, end edge, end height code) |
| `R + 3 … R + 5` | the origin (an `Origin`, `OriginIn`) |
| `R + 6` | the direction code (`dirOf`) |
| `R + 7`, `R + 8` | the weight bound `γ` and the context handle of the shooter |
| `R + 9` | the number `H ≤ 3` of holes |
| `R + 10 … R + 15` | the holes: pairs of walk vertices `(x, y)`, the open key interval `(x, y)` |
| `R + 20` | output: `1` iff there is a hit |
| `R + 21`, `R + 22` | output: the hit position |

Registers `R + 16 … R + 299` are scratch; the oracle bands may change (the shooter, the
primitives).  The arcs are read below the allocator; nothing is allocated except by the shooter.

## Contract (`shotList_meets`)

Precondition (`ShotPre`): the shooter's context with room for `γ`, a well-formed chain model
descriptor, arcs with good ends (`PieceOK`: normalised positions — height code `0` exactly for
parameter `0` — in range, each a walk vertex or an inner point) of weight `≤ γ`, proper holes in
range, the origin as for `ShooterOK` with `|y| < radius`, and **every position of the origin's
point inside an arc lies in an open hole** (`avoid`).

Postcondition (`ShotPost`): there is a set `A` with `loSet ⊆ A ⊆ hiSet` (the arcs outside the
closed holes, the arcs) such that the flag and the hit describe the first hit of the ray on `A`
(`FirstHit`, proper hit position in range) or its absence (`NoHit`).

Cost `(K + 1) · (16 F γ + 500000)`, bands `insert (bandOf R) oracleBands`.  The shooter is
required (`ShooterOK`, which bounds the edge of its hits since amendment G9).
-/

namespace Chazelle.Core.ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## The program -/

variable {P : Polygon} {W R r : ℕ}

/-- A block of constants `dst := v`. -/
def consts (l : List (ℕ × ℕ)) : List Instr := l.map fun p => .constN p.1 p.2

/-- The constants of the wrapper. -/
def initConsts (R : ℕ) : List (ℕ × ℕ) :=
  [(R + 30, 0), (R + 31, 1), (R + 32, 2), (R + 33, 3), (R + 20, 0), (R + 28, 0), (R + 37, 4)]

/-- Constants, the chain descriptor address, the output flag, the arc counter and pointer. -/
def shInit (R : ℕ) : Stmt :=
  block (copies [(R + 36, R + 1), (R + 34, R)]) ;;
    block (consts (initConsts R)) ;; .instr (.addN (R + 34) (R + 34) (R + 31)) ;;
      .ifLtN (R + 6) (R + 31) (.instr (.constN (R + 35) 0))
        (.ifLtN (R + 31) (R + 6) (.instr (.constN (R + 35) 0)) (.instr (.constN (R + 35) 1)))

/-- Load the current arc into the registers of level `0`. -/
def loadArc (R : ℕ) : Stmt :=
  block [.loadN (R + 40) (R + 36), .addN (R + 38) (R + 36) (R + 31), .loadN (R + 41) (R + 38),
    .addN (R + 38) (R + 38) (R + 31), .loadN (R + 42) (R + 38), .addN (R + 38) (R + 38) (R + 31),
    .loadN (R + 43) (R + 38)]

/-- Advance to the next arc. -/
def stepArc (R : ℕ) : Stmt := block [.addN (R + 28) (R + 28) (R + 31), .addN (R + 36) (R + 36) (R + 37)]

/-- **The wrapper**: shoot at every arc, cut by the holes, and keep the first hit. -/
def shotList (sh : Stmt) (R : ℕ) : Stmt :=
  shInit R ;; .whileLtN (R + 28) (R + 2) (loadArc R ;; levF sh R 3 0 ;; stepArc R)

/-! ## The contract -/

/-- **The origin avoids the arcs outside the holes**: every position of the origin's point with
a key in an arc lies in an open hole. -/
def Avoid (M : Model) (Q : Polygon) (m : ℕ → ℕ) (A K : ℕ) (hs : List (WPos × WPos)) (z : Point) :
    Prop :=
  ∀ p, ∀ t, p < M.W.n → 0 ≤ t → t ≤ 1 → Geometry.lerp (M.wa p) (M.wb p) t = z →
    ∀ j < K, CIn (M.key Q (arcAt m A j).1) (M.key Q (arcAt m A j).2) (p + t) →
      ∃ g ∈ hs, sideInArc (M.key Q g.1) (M.key Q g.2) (p + t)

/-- **The precondition of the wrapper.** -/
def ShotPre (X : MemCtx) (Ok : Polygon → Model → Prop) (R : ℕ) (P : Polygon) (W : ℕ)
    (c : Config) : Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧
    X.holds P c.nmem (c.nreg (R + 8)) (c.nreg ALLOC) ∧
    c.nreg (R + 7) ≤ X.cap P c.nmem (c.nreg (R + 8)) ∧
    ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg R) ∧ c.nmem (c.nreg R) = 0 ∧
    c.nreg (R + 1) + 4 * c.nreg (R + 2) ≤ c.nreg ALLOC ∧ c.nreg (R + 9) ≤ 3 ∧
    ∃ H C, ChainDescAt c.nmem (c.nreg R + 1) P.sheared H C ∧
      (∀ H', HostAt c.nmem (c.nmem (c.nreg R + 1)) H' → HostRegular P.n H') ∧
      Ok P C.model ∧ 2 * C.m + 7 ≤ W ∧
      (∀ j < c.nreg (R + 2), PieceOK C.model P.sheared P.n (arcAt c.nmem (c.nreg (R + 1)) j) ∧
        C.model.arcWt (C.model.key P.sheared (arcAt c.nmem (c.nreg (R + 1)) j).1)
          (C.model.key P.sheared (arcAt c.nmem (c.nreg (R + 1)) j).2) ≤ c.nreg (R + 7)) ∧
      (∀ j < c.nreg (R + 9), c.nreg (R + 10 + 2 * j) < C.model.W.n ∧
        c.nreg (R + 11 + 2 * j) < C.model.W.n ∧
        c.nreg (R + 10 + 2 * j) ≠ c.nreg (R + 11 + 2 * j)) ∧
      ∃ o, c.OriginIn (R + 3) o ∧ o.Lt P.n C.model ∧
        ((∃ q, o = .walk ⟨q, 0⟩) ∨ (C.model.InnerPt (o.eval C.model P.sheared) ∧
          ∀ x, o = .walk x → C.model.ProperPos P.sheared P.n x)) ∧
        |(o.eval C.model P.sheared).2| < C.radius ∧
        Avoid C.model P.sheared c.nmem (c.nreg (R + 1)) (c.nreg (R + 2)) (holeList c R)
          (o.eval C.model P.sheared)

/-- **The postcondition of the wrapper.** -/
def ShotPost (R : ℕ) (P : Polygon) (c c' : Config) : Prop :=
  ∀ (M : Model) (o : Origin), ModelDescAt c.nmem (c.nreg R) P.sheared M → c.OriginIn (R + 3) o →
    c'.nreg (R + 20) ≤ 1 ∧
    ∃ A : Set Point,
      loSet M P.sheared c.nmem (c.nreg (R + 1)) (c.nreg (R + 2)) (holeList c R) ⊆ A ∧
      A ⊆ hiSet M P.sheared c.nmem (c.nreg (R + 1)) (c.nreg (R + 2)) ∧
      (c'.nreg (R + 20) = 1 → ∃ t, FirstHit A (o.eval M P.sheared) (dirOf (c.nreg (R + 6))) t ∧
        M.ProperPos P.sheared P.n ⟨c'.nreg (R + 21), c'.nreg (R + 22)⟩ ∧
        c'.nreg (R + 21) < M.W.n ∧
        M.pos P.sheared ⟨c'.nreg (R + 21), c'.nreg (R + 22)⟩ =
          rayPt (o.eval M P.sheared) (dirOf (c.nreg (R + 6))) t) ∧
      (c'.nreg (R + 20) ≠ 1 → NoHit A (o.eval M P.sheared) (dirOf (c.nreg (R + 6))))

/-- The cost of the wrapper. -/
def shotCost (Fg K : ℕ) : ℕ := (K + 1) * (16 * Fg + 500000)


/-! ## Execution of the blocks -/

/-- The block `R + 20 … R + 39`. -/
def Bmid (R : ℕ) (r : ℕ) : Bool := decide (R + 20 ≤ r ∧ r < R + 40)

attribute [grind =] shotCost Bmid

/-- **A block of constants** with distinct targets. -/
theorem consts_exec {P : Polygon} {W : ℕ} : ∀ (l : List (ℕ × ℕ)) (c : Config), WordsBounded W c →
    (∀ p ∈ l, p.2 ≤ W) → (l.map Prod.fst).Nodup →
    ∃ c', Exec P W (block (consts l)) c c' l.length ∧ (∀ p ∈ l, c'.nreg p.1 = p.2) ∧
      FrameB (fun r => (l.map Prod.fst).contains r) c c'
  | [], c, hw, _, _ => ⟨c, Exec.block_nil hw, by simp, FrameB.refl _ _⟩
  | (a, v) :: l, c, hw, hv, hnd => by
    have e₁ := Exec.constN (P := P) hw a v (hv _ (List.mem_cons_self))
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨c', e, h1⟩ := consts_exec l _ e₁.wb_right
      (by grind) hnd'.2
    refine ⟨c', Exec.block_cons e₁ e, by grind, ?_⟩
    all_goals grind

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- **The initialisation.** -/
theorem shInit_exec
    (hW : 4 ≤ W) (hD : c.nreg R + 1 ≤ W) :
    runs P W (shInit R) c 20 c',
      c'.nreg (R + 30) = 0 ∧ c'.nreg (R + 31) = 1 ∧ c'.nreg (R + 32) = 2 ∧
      c'.nreg (R + 33) = 3 ∧ c'.nreg (R + 34) = c.nreg R + 1 ∧ c'.nreg (R + 20) = 0 ∧
      c'.nreg (R + 28) = 0 ∧ c'.nreg (R + 36) = c.nreg (R + 1) ∧ c'.nreg (R + 37) = 4 ∧
      BitIs c' (R + 35) (c.nreg (R + 6) = 1) ∧ FrameB (Bmid R) c c' := by
  obtain ⟨c₁, e₁, v₁, f₁⟩ := auto copies_run (P := P) [(R + 36, R + 1), (R + 34, R)] c hw
    _
    (by simp)
  simp_mem_cons_2
  obtain ⟨a36, a34⟩ := v₁
  obtain ⟨c₂, e₂, v₂, f₂⟩ := consts_exec (P := P) (initConsts R) c₁ e₁.wb_right
    (by simp only [initConsts, List.mem_cons, List.not_mem_nil, or_false]
        grind)
    (by simp [initConsts])
  simp only [initConsts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₂
  obtain ⟨b30⟩ := v₂
  have c34 : c₂.nreg (R + 34) = c.nreg R := by rw [f₂.1 _ (by simp [initConsts]), a34]
  have c36 : c₂.nreg (R + 36) = c.nreg (R + 1) := by rw [f₂.1 _ (by simp [initConsts]), a36]
  have e₃ := auto Exec.addN (P := P) e₂.wb_right (R + 34) (R + 34) (R + 31)
  set c₃ := { c₂ with nreg := upd c₂.nreg (R + 34) (c₂.nreg (R + 34) + c₂.nreg (R + 31)) }
    with hc₃
  have k3 : agreesOn r c₃ c₂, r ≠ R + 34 := by grind
  have d34 : c₃.nreg (R + 34) = c.nreg R + 1 := by grind
  have F₃ : FrameB (Bmid R) c c₃ :=
    ((frameB_mono f₁ fun r hr => by simp at hr; simp [Bmid]; omega).trans
      (frameB_mono f₂ fun r hr => by simp [initConsts] at hr; simp [Bmid]; omega)).trans
      (auto frameB_mono (exec_frameB e₃ (show wr (Bone (R + 34)) _ = true by simp [wr, wrOK, Bone])))
  have fin : ∀ v, v ≤ 1 → (v = 1 ↔ c.nreg (R + 6) = 1) → runsEq P W (.instr (.constN (R + 35) v)) c₃ 1 c',
    c'.nreg (R + 30) = 0 ∧
      c'.nreg (R + 31) = 1 ∧ c'.nreg (R + 32) = 2 ∧ c'.nreg (R + 33) = 3 ∧
      c'.nreg (R + 34) = c.nreg R + 1 ∧ c'.nreg (R + 20) = 0 ∧ c'.nreg (R + 28) = 0 ∧
      c'.nreg (R + 36) = c.nreg (R + 1) ∧ c'.nreg (R + 37) = 4 ∧
      BitIs c' (R + 35) (c.nreg (R + 6) = 1) ∧ FrameB (Bmid R) c₃ c' := fun v hv hb => by
    have e := auto Exec.constN (P := P) e₃.wb_right (R + 35) v
    refine ⟨_, 1, e, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩,
      exec_frameB e (by simp [wr, wrOK, Bmid])⟩ <;> simp only [upd_same] <;> grind
  unfold shInit
  by_cases g1 : c₃.nreg (R + 6) < c₃.nreg (R + 31)
  · obtain ⟨c', k, e, hk, rest⟩ := auto fin 0
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; .ifLtN_true g1 e, by simp [initConsts]; omega,
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.2.1,
      F₃.trans rest.2.2.2.2.2.2.2.2.2.2⟩
  by_cases g2 : c₃.nreg (R + 31) < c₃.nreg (R + 6)
  · obtain ⟨c', k, e, hk, rest⟩ := auto fin 0
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; .ifLtN_false g1 (.ifLtN_true g2 e),
      by simp [initConsts]; omega, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
      rest.2.2.2.2.2.1, rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.1, F₃.trans rest.2.2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨c', k, e, hk, rest⟩ := auto fin 1
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; .ifLtN_false g1 (.ifLtN_false g2 e),
      by simp [initConsts]; omega, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1,
      rest.2.2.2.2.2.1, rest.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.1, rest.2.2.2.2.2.2.2.2.1,
      rest.2.2.2.2.2.2.2.2.2.1, F₃.trans rest.2.2.2.2.2.2.2.2.2.2⟩


/-- **Loading the current arc.** -/
theorem loadArc_exec
    (h31 : c.nreg (R + 31) = 1) (hA : c.nreg (R + 36) + 3 ≤ W) :
    runsEq P W (loadArc R) c 7 c', c'.pieceR (R + 40) = arcAt c.nmem (c.nreg (R + 36)) 0 ∧
      FrameB (fun r => decide (R + 38 ≤ r ∧ r < R + 44)) c c' := by
  set a := c.nreg (R + 36)
  have e₁ := Exec.loadN (P := P) hw (R + 40) (R + 36)
  set c₁ := { c with nreg := upd c.nreg (R + 40) (c.nmem a) } with hc₁
  have e₂ := auto Exec.addN (P := P) e₁.wb_right (R + 38) (R + 36) (R + 31)
  set c₂ := { c₁ with nreg := upd c₁.nreg (R + 38) (c₁.nreg (R + 36) + c₁.nreg (R + 31)) }
    with hc₂
  have r₂ : agreesOn r c₂ c₁, r ≠ R + 38 := by grind
  have v₂ : c₂.nreg (R + 38) = a + 1 := by
    grind
  have e₃ := Exec.loadN (P := P) e₂.wb_right (R + 41) (R + 38)
  set c₃ := { c₂ with nreg := upd c₂.nreg (R + 41) (c₂.nmem (c₂.nreg (R + 38))) } with hc₃
  have e₄ := auto Exec.addN (P := P) e₃.wb_right (R + 38) (R + 38) (R + 31)
  set c₄ := { c₃ with nreg := upd c₃.nreg (R + 38) (c₃.nreg (R + 38) + c₃.nreg (R + 31)) }
    with hc₄
  have v₄ : c₄.nreg (R + 38) = a + 2 := by
    grind
  have e₅ := Exec.loadN (P := P) e₄.wb_right (R + 42) (R + 38)
  set c₅ := { c₄ with nreg := upd c₄.nreg (R + 42) (c₄.nmem (c₄.nreg (R + 38))) } with hc₅
  have e₆ := auto Exec.addN (P := P) e₅.wb_right (R + 38) (R + 38) (R + 31)
  set c₆ := { c₅ with nreg := upd c₅.nreg (R + 38) (c₅.nreg (R + 38) + c₅.nreg (R + 31)) }
    with hc₆
  have e₇ := Exec.loadN (P := P) e₆.wb_right (R + 43) (R + 38)
  set c₇ := { c₆ with nreg := upd c₆.nreg (R + 43) (c₆.nmem (c₆.nreg (R + 38))) } with hc₇
  have ex : Exec P W (loadArc R) c c₇ 7 := by
    exact Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_cons e₃ (Exec.block_cons e₄
      (Exec.block_cons e₅ (Exec.block_cons e₆ (Exec.block_cons e₇ (Exec.block_nil e₇.wb_right)))))))
  refine ⟨c₇, 7, ex, rfl, ?_, exec_frameB ex (by simp [loadArc, wr, block, wrOK])⟩
  simp only [Config.pieceR, Config.posR, arcAt, Nat.mul_zero, Nat.add_zero, Prod.mk.injEq, WPos.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rwd [show ∀ r, r ≠ R + 43 → c₇.nreg r = c₆.nreg r by grind, show ∀ r, r ≠ R + 38 → c₆.nreg r = c₅.nreg r by grind, show ∀ r, r ≠ R + 42 → c₅.nreg r = c₄.nreg r by grind, show ∀ r, r ≠ R + 38 → c₄.nreg r = c₃.nreg r by grind, show ∀ r, r ≠ R + 41 → c₃.nreg r = c₂.nreg r by grind,
      r₂, hc₁]; simp
  all_goals grind

/-- **Advancing to the next arc.** -/
theorem stepArc_exec
    (h31 : c.nreg (R + 31) = 1) (h37 : c.nreg (R + 37) = 4) (hj : c.nreg (R + 28) + 1 ≤ W)
    (hA : c.nreg (R + 36) + 4 ≤ W) :
    runsEq P W (stepArc R) c 2 c', c'.nreg (R + 28) = c.nreg (R + 28) + 1 ∧
      c'.nreg (R + 36) = c.nreg (R + 36) + 4 ∧
      FrameB (fun r => r == R + 28 || r == R + 36) c c' := by
  have e₁ := auto Exec.addN (P := P) hw (R + 28) (R + 28) (R + 31)
  set c₁ := { c with nreg := upd c.nreg (R + 28) (c.nreg (R + 28) + c.nreg (R + 31)) }
    with hc₁
  have e₂ := auto Exec.addN (P := P) e₁.wb_right (R + 36) (R + 36) (R + 37)
  set c₂ := { c₁ with nreg := upd c₁.nreg (R + 36) (c₁.nreg (R + 36) + c₁.nreg (R + 37)) }
    with hc₂
  have ex : Exec P W (stepArc R) c c₂ 2 := by
    exact Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_nil e₂.wb_right))
  grind

end


/-! ## Facts for the main theorem -/

/-- An origin is determined by its registers. -/
theorem originIn_unique {c : Config} {o o' : Origin} (h : c.OriginIn r o)
    (h' : c.OriginIn r o') : o = o' := by
  cases o with
  | sym p =>
    cases o' with
    | sym p' =>
      cases p with
      | vtx i =>
        cases p' with
        | vtx i' => have := h.2.symm.trans h'.2; grind
        | onEdge e k => exact absurd (h.1.symm.trans h'.1) (by simp)
      | onEdge e k =>
        cases p' with
        | vtx i' => exact absurd (h.1.symm.trans h'.1) (by simp)
        | onEdge e' k' =>
          have e1 := h.2.1.symm.trans h'.2.1
          have e2 := h.2.2.symm.trans h'.2.2
          grind
    | walk x =>
      cases p with
      | vtx i => exact absurd (h.1.symm.trans h'.1) (by simp)
      | onEdge e k => exact absurd (h.1.symm.trans h'.1) (by simp)
  | walk x =>
    cases o' with
    | sym p' =>
      cases p' with
      | vtx i => exact absurd (h.1.symm.trans h'.1) (by simp)
      | onEdge e k => exact absurd (h.1.symm.trans h'.1) (by simp)
    | walk x' =>
      obtain ⟨e⟩ := x
      obtain ⟨e'⟩ := x'
      have e1 := h.2.1.symm.trans h'.2.1
      have e2 := h.2.2.symm.trans h'.2.2
      grind

/-- Registers of the caller's block have its band. -/
theorem band_block (hR : RegsOK R) (h1 : R ≤ r) (h2 : r < R + 300) :
    bandOf r = bandOf R := by
  grind
