module

public import Chazelle.Auto
public import Chazelle.Core.OracleRamNode

/-!
# Lemma 3.6 (WP-H), RAM part 6: the scan of the nodes of `D*`

`dstarS` scans the nodes `DL[i]`, `i < nD` (the list of the nodes of `D*` built by the
preprocessing), with `nodeScanS`.  Loop counter `120100`, scratch `120101`.  Main result:
`dstarS_exec`: the best hit is updated with the points `nodePts` of all listed nodes, at cost
`dstarCost` (the sum of the costs of the listed nodes, plus constants).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

variable {P : Polygon} {W : ℕ} {C : Chain} {V : QV} {z : Point} {c₀ c : Config} {S : Set Point}

/-- One node of the list. -/
def dstarBody : Stmt :=
  block [.addN 120101 120034 120100, .loadN 120090 120101] ;;
    nodeScanS ;; .instr (.addN 120100 120100 120011)

/-- **The scan of the nodes of `D*`.** -/
def dstarS : Stmt := .instr (.constN 120100 0) ;; .whileLtN 120100 120035 dstarBody

/-- The registers written by `dstarS`. -/
def BD (r : ℕ) : Bool := BN r || decide (r = 120090) || decide (120100 ≤ r ∧ r ≤ 120101)

attribute [grind =] BD

theorem BD_const (r : ℕ) (h1 : 120010 ≤ r) (h2 : r ≤ 120049) : BD r = false := by
  grind

/-- The cost of the listed nodes from the `i`-th on. -/
def dstarCostFrom (m : ℕ → ℕ) (V : QV) (i : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico i V.nD, (nodeCost m V (m (V.DL + t)) + 6)

/-- **The cost of the scan of `D*`.** -/
def dstarCost (m : ℕ → ℕ) (V : QV) : ℕ := dstarCostFrom m V 0 + 4

/-- The points of the listed nodes before the `i`-th. -/
def dstarPts (m : ℕ → ℕ) (V : QV) (C : Chain) (i : ℕ) : Set Point :=
  {x | ∃ t, t < i ∧ x ∈ nodePts m V C (m (V.DL + t))}

/-- **The invariant of the loop of `dstarS`.** -/
structure DInv (P : Polygon) (W : ℕ) (C : Chain) (V : QV) (z : Point) (c₀ : Config)
    (S : Set Point) (c : Config) : Prop where
  wb : WordsBounded W c
  q : QConst P V c
  b : BestOK P.n V.s V.m c
  i_le : c.nreg 120100 ≤ V.nD
  hit : Sweep.FirstHitOpt (S ∪ dstarPts c₀.nmem V C (c.nreg 120100)) z (sgnOf V.σb)
    (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))
  fr : FrameB BD c₀ c

section
variable (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) (hs : SemOK P C V z)
include hG hW hs

theorem dstarBody_inv
    (hm : QMem V c₀.nmem W) (hDL : V.DL + V.nD ≤ W) (h : DInv P W C V z c₀ S c)
    (ht : c.nreg 120100 < c.nreg 120035) :
    ∃ c' k, Exec P W dstarBody c c' k ∧ DInv P W C V z c₀ S c' ∧
      dstarCostFrom c₀.nmem V (c'.nreg 120100) + k + 2 ≤ dstarCostFrom c₀.nmem V (c.nreg 120100) := by
  set i := c.nreg 120100 with hi_def
  have hin : i < V.nD := by rw [h.q.nD] at ht; omega
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.addN 120101 120034 120100, .loadN 120090 120101]) c 2 c₁,
    (c₁.nreg 120090 = c₀.nmem (V.DL + i) ∧ keeps c₁ c [120101, 120090] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    have hw := h.wb
    exec_block
    · rw [h.q.DL]; omega
    · refine ⟨rfl, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rw [h.q.DL, h.fr.2.2.1]
      · upd_solve
  obtain ⟨x90, r₁, m₁, -⟩ := v₁
  have hq₁ : QConst P V c₁ := auto h.q.congr
  have hm₁ := m₁.trans h.fr.2.2.1
  -- 2. scan it
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂, hit₂⟩ := auto nodeScan_exec hG hW hs c₁ e₁.wb_right hq₁ (by
      unfold BestOK
      rwd [r₁, r₁,
        r₁]
      exact h.b)
    _ (S := S ∪ dstarPts c₀.nmem V C i) (by rw [show bestOf c₁ = bestOf c by
                                                         grind [bestOf]]; exact h.hit)
  rw [x90, hm₁] at hk₂ hit₂
  have hq₂ := hq₁.frame f₂ BN_const
  -- 3. next
  have x100 : c₂.nreg 120100 = i := by grind
  obtain ⟨c₃, e₃, v₃, r₃⟩ := add_exec (P := P) e₂.wb_right 120100 120100 120011
    (by rw [x100, hq₂.one]; omega)
  rw [x100, hq₂.one] at v₃
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, auto hq₂.congr, ?_, by omega, ?_,
    h.fr.trans (exec_frameB (e₁ ;; e₂ ;; e₃) (by decide))⟩, ?_⟩
  · grind [BestOK]
  · rw [show bestOf c₃ = bestOf c₂ by
        grind [bestOf], v₃]
    have e : dstarPts c₀.nmem V C (i + 1) =
        dstarPts c₀.nmem V C i ∪ nodePts c₀.nmem V C (c₀.nmem (V.DL + i)) := by
      ext x
      simp only [dstarPts, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · grind
      · rintro (⟨t, ht, hx⟩ | hx)
        · grind
        · exact ⟨i, by omega, hx⟩
    grind
  · rw [v₃]
    unfold dstarCostFrom
    rw [Finset.sum_eq_sum_Ico_succ_bot hin]
    omega

/-- **The scan of the nodes of `D*`.** -/
theorem dstarS_exec
    (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hb : BestOK P.n V.s V.m c) (hm : QMem V c.nmem W) (hDL : V.DL + V.nD ≤ W)
    (hS : Sweep.FirstHitOpt S z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))) :
    runs P W dstarS c (dstarCost c.nmem V) c', FrameB BD c c' ∧
      BestOK P.n V.s V.m c' ∧
      Sweep.FirstHitOpt (S ∪ dstarPts c.nmem V C V.nD) z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) := by
  obtain ⟨c₁, e₁, v₁, r₁⟩ := auto const_exec (P := P) hw 120100 0
  obtain ⟨c₂, k₂, e₂, I₂, hex, hk₂⟩ := Exec.whileLtN_potential
    (DInv P W C V z c S) (fun d => dstarCostFrom c.nmem V (d.nreg 120100)) (fun _ h => h.wb)
    (fun d hd ht => auto dstarBody_inv) (by
      refine ⟨e₁.wb_right, auto hq.congr, ?_, by omega, ?_, ?_⟩
      · grind [BestOK]
      · rw [show bestOf c₁ = bestOf c by
            grind [bestOf], v₁, show dstarPts c.nmem V C 0 = ∅ by grind [dstarPts], Set.union_empty]; omega
      · exact auto FrameB.mono (exec_frameB e₁ (B := fun r => decide (r = 120100)) (by decide)))
  refine ⟨c₂, _, e₁ ;; e₂, ?_, I₂.fr, I₂.b, by rw [← show c₂.nreg 120100 = V.nD by
                                                     have := I₂.i_le; rw [I₂.q.nD] at hex; omega]; exact I₂.hit⟩
  grind [dstarCost]
