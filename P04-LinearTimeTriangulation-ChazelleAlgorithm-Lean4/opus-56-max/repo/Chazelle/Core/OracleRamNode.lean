module

public import Chazelle.Auto
public import Chazelle.Core.OracleRamArc

/-!
# Lemma 3.6 (WP-H), RAM part 5: the scan of one node

`nodeScanS` scans the node `v` (register `120090`, a spine position of the normal form; nodes
`v ≥ A` are padding and scan nothing): it reads the arc `j₀ = seq[v]`, its region `r`, the
number `na` and the start `ls` of the arc list of `r`, and runs `arcScan` on the arcs
`list[ls + t]`, `t < na`.

The memory quantities are named by functions of the memory (`arcSe`, `nodeNa`, …); `nodePts` is
the set of points scanned for a node.  `QMem` collects the facts about the memory that keep the
scan in range.  Main result: `nodeScan_exec` (cost `nodeCost` + a constant).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

/-! ## Memory quantities -/

section Mem
variable (m : ℕ → ℕ) (V : QV)

/-- The start edge of arc record `j`. -/
def arcSe (j : ℕ) : ℕ := m (V.AB + 5 * j + 1)
/-- The end edge of arc record `j`. -/
def arcEe (j : ℕ) : ℕ := m (V.AB + 5 * j + 3)
/-- The spine position of arc record `j`. -/
def arcPos (j : ℕ) : ℕ := m (V.POS + j)
/-- The number of scanned walk edges of arc record `j`, minus one. -/
def arcLenM (j : ℕ) : ℕ := lenOf V.A (2 * V.m + 7) (arcSe m V j) (arcEe m V j) (arcPos m V j)
/-- The arc record of node `v`. -/
def nodeArc0 (v : ℕ) : ℕ := m (V.SB + v)
/-- The region of node `v`. -/
def nodeReg (v : ℕ) : ℕ := m (V.AB + 5 * nodeArc0 m V v)
/-- The number of arcs of the region of node `v`. -/
def nodeNa (v : ℕ) : ℕ := m (V.RB + 5 * nodeReg m V v)
/-- The start of the arc list of the region of node `v`. -/
def nodeLs (v : ℕ) : ℕ := m (V.RB + 5 * nodeReg m V v + 1)
/-- The `t`-th arc record of the region of node `v`. -/
def nodeArc (v t : ℕ) : ℕ := m (V.LB + nodeLs m V v + t)

/-- The points scanned for arc record `j`. -/
def arcPts (C : Chain) (j : ℕ) : Set Point :=
  scanned C (2 * V.m + 7) (arcSe m V j) (arcLenM m V j + 1)

/-- **The points scanned for node `v`.** -/
def nodePts (C : Chain) (v : ℕ) : Set Point :=
  {x | v < V.A ∧ ∃ t, t < nodeNa m V v ∧ x ∈ arcPts m V C (nodeArc m V v t)}

/-- The cost of the arcs of node `v` from the `t`-th on. -/
def nodeCostFrom (v t : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico t (nodeNa m V v), (1132 * (arcLenM m V (nodeArc m V v i) + 1) + 40)

/-- **The cost of the scan of node `v`.** -/
def nodeCost (v : ℕ) : ℕ := if v < V.A then nodeCostFrom m V v 0 + 40 else 40

end Mem

/-- **The memory facts** that keep the scans in range (word bound `W`). -/
structure QMem (V : QV) (m : ℕ → ℕ) (W : ℕ) : Prop where
  A_le : V.A ≤ W
  arc : ∀ j, j < V.A → arcSe m V j < 2 * V.m + 7 ∧ arcEe m V j < 2 * V.m + 7 ∧
    arcPos m V j < V.A ∧ V.AB + 5 * j + 3 ≤ W ∧ V.POS + j ≤ W
  node : ∀ v, v < V.A → V.SB + v ≤ W ∧ nodeArc0 m V v < V.A ∧
    V.RB + 5 * nodeReg m V v + 1 ≤ W ∧ V.LB + nodeLs m V v ≤ W ∧
    ∀ t, t < nodeNa m V v → nodeArc m V v t < V.A ∧ V.LB + nodeLs m V v + t ≤ W

/-! ## The program -/

/-- `rd := rb + 5 · rs`. -/
def t5 (rd rs rb : ℕ) : Stmt := block [.addN rd rs rs, .addN rd rd rd, .addN rd rd rs, .addN rd rd rb]

/-- Read the region of node `v` and its arc list. -/
def nodeHead : Stmt :=
  block [.addN 120091 120046 120090, .loadN 120092 120091] ;;
    t5 120093 120092 120044 ;; .instr (.loadN 120094 120093) ;;
      t5 120095 120094 120045 ;; block [.loadN 120096 120095, .addN 120095 120095 120011,
        .loadN 120097 120095, .addN 120097 120097 120047, .constN 120098 0]

/-- One arc of the region. -/
def nodeBody : Stmt :=
  block [.addN 120099 120097 120098, .loadN 120080 120099] ;;
    arcScan ;; .instr (.addN 120098 120098 120011)

/-- **The scan of node `v`** (register `120090`). -/
def nodeScanS : Stmt :=
  .ifLtN 120090 120030 (nodeHead ;; .whileLtN 120098 120096 nodeBody) .skip

/-- The registers written by `nodeScanS`. -/
def BN (r : ℕ) : Bool := BA r || decide (r = 120080) || decide (120091 ≤ r ∧ r ≤ 120099)

attribute [grind =] BN

theorem BN_const (r : ℕ) (h1 : 120010 ≤ r) (h2 : r ≤ 120049) : BN r = false := by
  grind

/-! ## Execution -/

theorem t5_exec {P : Polygon} {W : ℕ} {rd rs rb : ℕ} (h1 : rd ≠ rs) (h2 : rd ≠ rb) (c : Config)
    (hw : WordsBounded W c) (h : c.nreg rb + 5 * c.nreg rs ≤ W) :
    ∃ c', Exec P W (t5 rd rs rb) c c' 4 ∧ c'.nreg rd = c.nreg rb + 5 * c.nreg rs ∧
      keeps c' c [rd] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold t5
  obtain ⟨c'⟩ : runsEq P W (block [.addN rd rs rs, .addN rd rd rd,
      .addN rd rd rs, .addN rd rd rb]) c 4 c',
    (c'.nreg rd = c.nreg rb + 5 * c.nreg rs ∧
        keeps c' c [rd] ∧ c'.nmem = c.nmem ∧ sameRest c' c) := by
    exec_block
    all_goals grind
  grind

/-- **The invariant of the loop of `nodeScanS`.** -/
structure NInv (P : Polygon) (W : ℕ) (C : Chain) (V : QV) (z : Point) (c₀ : Config)
    (S : Set Point) (v : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  q : QConst P V c
  b : BestOK P.n V.s V.m c
  rv : c.nreg 120090 = v
  na : c.nreg 120096 = nodeNa c₀.nmem V v
  ls : c.nreg 120097 = V.LB + nodeLs c₀.nmem V v
  t_le : c.nreg 120098 ≤ nodeNa c₀.nmem V v
  hit : Sweep.FirstHitOpt (S ∪ {x | ∃ t, t < c.nreg 120098 ∧
      x ∈ arcPts c₀.nmem V C (nodeArc c₀.nmem V v t)}) z (sgnOf V.σb)
    (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))
  fr : FrameB BN c₀ c

theorem nodeCostFrom_succ (m : ℕ → ℕ) (V : QV) {v t : ℕ} (ht : t < nodeNa m V v) :
    nodeCostFrom m V v t = (1132 * (arcLenM m V (nodeArc m V v t) + 1) + 40) +
      nodeCostFrom m V v (t + 1) := by
  unfold nodeCostFrom
  rw [Finset.sum_eq_sum_Ico_succ_bot ht]

theorem nodeBody_inv {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W) {C : Chain}
    {V : QV} {z : Point} (hs : SemOK P C V z) {c₀ : Config} {S : Set Point} {v : ℕ}
    (hvA : v < V.A) (hm : QMem V c₀.nmem W) {c : Config} (h : NInv P W C V z c₀ S v c)
    (ht : c.nreg 120098 < c.nreg 120096) :
    ∃ c' k, Exec P W nodeBody c c' k ∧ NInv P W C V z c₀ S v c' ∧
      nodeCostFrom c₀.nmem V v (c'.nreg 120098) + k + 2 ≤
        nodeCostFrom c₀.nmem V v (c.nreg 120098) := by
  set t := c.nreg 120098 with ht_def
  have htn : t < nodeNa c₀.nmem V v := by grind [NInv.na]
  have hmem := h.fr.2.2.1
  obtain ⟨hSB, hj0, hRB, hLB, hlist⟩ := hm.node v hvA
  obtain ⟨hjA, hLBt⟩ := hlist t htn
  set j := nodeArc c₀.nmem V v t with hj_def
  obtain ⟨hsen, heen, hpA, haddr⟩ := hm.arc j hjA
  -- 1. read the arc
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.addN 120099 120097 120098, .loadN 120080 120099]) c 2 c₁,
    (c₁.nreg 120080 = j ∧ keeps c₁ c [120099, 120080] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    have hw := h.wb
    exec_block
    all_goals grind [nodeArc, NInv.ls]
  obtain ⟨x80, r₁, m₁, -⟩ := v₁
  have hq₁ : QConst P V c₁ := auto h.q.congr
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂, hit₂⟩ := auto arcScan_exec hG hW hs c₁ e₁.wb_right hq₁ (by
      unfold BestOK
      rwd [r₁, r₁,
        r₁]
      exact h.b)
    (by grind [arcSe]) (by grind [arcEe]) (by grind [arcPos]) hsen heen hpA
    _ _
    (S := S ∪ {x | ∃ t', t' < t ∧ x ∈ arcPts c₀.nmem V C (nodeArc c₀.nmem V v t')})
    (by rw [show bestOf c₁ = bestOf c by
            grind [bestOf]]; exact h.hit)
  have hq₂ := hq₁.frame f₂ BA_const
  -- 3. next
  have x98 : c₂.nreg 120098 = t := by grind
  have hW98 : t + 1 ≤ W := by
    have := h.wb.1 120096; omega
  obtain ⟨c₃, e₃, v₃, r₃⟩ := add_exec (P := P) e₂.wb_right 120098 120098 120011
    (by rw [x98, hq₂.one]; omega)
  rw [x98, hq₂.one] at v₃
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, auto hq₂.congr, ?_, ?_, ?_, ?_,
    ?_, ?_, h.fr.trans (exec_frameB (e₁ ;; e₂ ;; e₃) (by decide))⟩, ?_⟩
  · grind [BestOK]
  · grind [NInv.rv]
  · grind [NInv.na]
  · grind [NInv.ls]
  · omega
  · rw [show bestOf c₃ = bestOf c₂ by
        grind [bestOf], v₃, show {x | ∃ t', t' < t + 1 ∧ x ∈ arcPts c₀.nmem V C (nodeArc c₀.nmem V v t')} =
        {x | ∃ t', t' < t ∧ x ∈ arcPts c₀.nmem V C (nodeArc c₀.nmem V v t')} ∪
          arcPts c₀.nmem V C j by
        ext x
        grind, ← Set.union_assoc]
    exact hit₂
  grind [arcLenM, nodeCostFrom_succ]

/-- **The scan of node `v`** (register `120090`). -/
theorem nodeScan_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
    {C : Chain} {V : QV} {z : Point} (hs : SemOK P C V z) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hb : BestOK P.n V.s V.m c) (hm : QMem V c.nmem W) {S : Set Point}
    (hS : Sweep.FirstHitOpt S z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))) :
    runs P W nodeScanS c (nodeCost c.nmem V (c.nreg 120090)) c',
      FrameB BN c c' ∧ BestOK P.n V.s V.m c' ∧
      Sweep.FirstHitOpt (S ∪ nodePts c.nmem V C (c.nreg 120090)) z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) := by
  set v := c.nreg 120090 with hv_def
  by_cases hvA : v < V.A
  swap
  · refine ⟨c, _, .ifLtN_false (by rw [hq.A]; omega) (.skip hw), by
      grind [nodeCost],
      FrameB.refl _ _, hb, ?_⟩
    rw [show nodePts c.nmem V C v = ∅ by
        grind [nodePts], Set.union_empty]; omega
  obtain ⟨hSB, hj0, hRB⟩ := hm.node v hvA
  obtain ⟨-, -, -, haddr0, -⟩ := hm.arc _ hj0
  -- 1. the head
  obtain ⟨c₁, e₁, v₁⟩ : ∃ c₁, Exec P W (block [.addN 120091 120046 120090, .loadN 120092 120091])
      c c₁ 2 ∧ (c₁.nreg 120092 = nodeArc0 c.nmem V v ∧
        keeps c₁ c [120091, 120092] ∧ c₁.nmem = c.nmem ∧
        sameRest c₁ c) := by
    obtain ⟨c₁⟩ : runsEq P W (block [.addN 120091 120046 120090,
        .loadN 120092 120091]) c 2 c₁, (c₁.nreg 120092 = nodeArc0 c.nmem V v ∧
        keeps c₁ c [120091, 120092] ∧ c₁.nmem = c.nmem ∧
        sameRest c₁ c) := by
      exec_block
      · rw [hq.SB]; omega
      · refine ⟨rfl, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
        · config_simp; rw [hq.SB]; rfl
        · upd_solve
    grind
  obtain ⟨x92, r₁, m₁, -⟩ := v₁
  obtain ⟨c₂, e₂, v₂, r₂, m₂⟩ := auto t5_exec (P := P) (rd := 120093) (rs := 120092)
    (rb := 120044) _ _ c₁ e₁.wb_right (by rw [x92, auto r₁, hq.AB]; omega)
  rwd [x92, r₁, hq.AB] at v₂
  have e₃ := Exec.loadN e₂.wb_right 120094 120093 (P := P)
  set c₃ := { c₂ with nreg := upd c₂.nreg 120094 (c₂.nmem (c₂.nreg 120093)) } with hc₃
  have x94 : c₃.nreg 120094 = nodeReg c.nmem V v := by
    grind [nodeReg]
  have r₃ : keeps c₃ c₂ [120094] := by grind
  obtain ⟨c₄, e₄, v₄, r₄, m₄⟩ := auto t5_exec (P := P) (rd := 120095) (rs := 120094)
    (rb := 120045) _ _ c₃ e₃.wb_right (by rw [x94, auto r₃, auto r₂, auto r₁, hq.RB]; omega)
  rwd [x94, r₃, r₂, r₁, hq.RB] at v₄
  obtain ⟨c₅, k₅, e₅, hk₅, v₅⟩ : runsEq P W (block [.loadN 120096 120095,
      .addN 120095 120095 120011, .loadN 120097 120095, .addN 120097 120097 120047,
      .constN 120098 0]) c₄ 5 c₅,
    (c₅.nreg 120096 = nodeNa c.nmem V v ∧ c₅.nreg 120097 = V.LB + nodeLs c.nmem V v ∧
        c₅.nreg 120098 = 0 ∧
        keeps c₅ c₄ [120095, 120096, 120097, 120098] ∧
        c₅.nmem = c₄.nmem ∧ sameRest c₅ c₄) := by
    have hq4 : c₄.nreg 120011 = 1 := by
      rwd [r₄, r₃, r₂, r₁,
        hq.one]
    have hq47 : c₄.nreg 120047 = V.LB := by
      rwd [r₄, r₃, r₂, r₁,
        hq.LB]
    have w₄ := e₄.wb_right
    exec_block
    all_goals grind [nodeNa, nodeLs]
  obtain ⟨x96, x97, x98, -⟩ := v₅
  -- the frame of the head
  have fh := auto exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅) (B := fun r => decide (120091 ≤ r ∧ r ≤ 120098))
  have R₅ : agreesOn r c₅ c, (r < 120091 ∨ 120098 < r) := by grind
  obtain ⟨c₆, k₆, e₆, I₆, hex, hk₆⟩ := Exec.whileLtN_potential
    (NInv P W C V z c S v) (fun d => nodeCostFrom c.nmem V v (d.nreg 120098)) (fun _ h => h.wb)
    (fun d hd ht => auto nodeBody_inv) (by
      refine ⟨e₅.wb_right, auto hq.congr, ?_, by grind, x96, x97,
        by omega, ?_, FrameB.mono fh fun r hr => ?_⟩
      · grind [BestOK]
      · rw [show bestOf c₅ = bestOf c by
            grind [bestOf], x98, show {x | ∃ t, t < 0 ∧ x ∈ arcPts c.nmem V C (nodeArc c.nmem V v t)} = ∅ by
            grind, Set.union_empty]; omega
      · grind)
  have ht6 : c₆.nreg 120098 = nodeNa c.nmem V v := by
    have := I₆.t_le; rw [I₆.na] at hex; omega
  refine ⟨c₆, _, .ifLtN_true (by rw [hq.A]; omega) ((e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅) ;; e₆), ?_, I₆.fr, I₆.b, ?_⟩
  all_goals grind [nodePts, NInv.hit, nodeCost]
