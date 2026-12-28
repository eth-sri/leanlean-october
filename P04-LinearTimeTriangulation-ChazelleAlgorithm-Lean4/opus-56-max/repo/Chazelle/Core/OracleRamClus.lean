module

public import Chazelle.Auto
public import Chazelle.Core.OracleRamList

/-!
# Lemma 3.6 (WP-H), RAM part 7: the scan of a cluster

`clusS` scans the cluster of the node `c` (register `120110`): all nodes `u < μ` with the label
of `c`.  The preprocessing stores the nodes sorted by label (`ORD`) and the position of each node
in that order (`RK`); the nodes with the label `l` of `c` form a block of `ORD` around `RK[c]`:
the program walks left from `RK[c]` to the start of the block, then scans the block with
`nodeScanS`.

Registers `120110 … 120118`.  Main result: `clusS_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ

@[expose] public section

/-! ## The order of the nodes by label -/

section Ord
variable (m : ℕ → ℕ) (V : QV)

/-- The label of node `u`. -/
def lab (u : ℕ) : ℕ := m (V.LAB + u)

/-- The node at position `i` of the order. -/
def ordAt (i : ℕ) : ℕ := m (V.ORD + i)

/-- The position of node `u` in the order. -/
def rkOf (u : ℕ) : ℕ := m (V.RK + u)

end Ord

/-- **The order by label in memory.** -/
structure OrdOK (m : ℕ → ℕ) (V : QV) (W : ℕ) : Prop where
  μ_le : V.μ ≤ W
  lt : ∀ i, i < V.μ → ordAt m V i < V.μ
  inj : ∀ i j, i < V.μ → j < V.μ → ordAt m V i = ordAt m V j → i = j
  rk : ∀ u, u < V.μ → rkOf m V u < V.μ ∧ ordAt m V (rkOf m V u) = u
  sorted : ∀ i j, i ≤ j → j < V.μ → lab m V (ordAt m V i) ≤ lab m V (ordAt m V j)
  ORD_le : V.ORD + V.μ ≤ W
  RK_le : V.RK + V.μ ≤ W
  LAB_le : V.LAB + V.μ ≤ W

/-- The points of the nodes with label `l`. -/
def clusPts (m : ℕ → ℕ) (V : QV) (C : Chain) (l : ℕ) : Set Point :=
  {x | ∃ u, u < V.μ ∧ lab m V u = l ∧ x ∈ nodePts m V C u}

/-- The number of nodes with label `l`. -/
noncomputable def clusSize (m : ℕ → ℕ) (V : QV) (l : ℕ) : ℕ :=
  ((Finset.range V.μ).filter fun u => lab m V u = l).card

/-! ## The program -/

/-- Read the label and the position of `c`. -/
def clusHead : Stmt := block [.addN 120111 120033 120110, .loadN 120112 120111,
  .addN 120111 120037 120110, .loadN 120113 120111, .constN 120114 1]

/-- One step left: move to `i - 1` if its node has the label, else stop. -/
def leftBody : Stmt :=
  .ifLtN 120012 120113
    (block [.subN 120115 120113 120011, .addN 120116 120036 120115, .loadN 120117 120116,
        .addN 120116 120033 120117, .loadN 120118 120116] ;;
      ifEq 120118 120112 (.instr (.copyN 120113 120115)) (.instr (.constN 120114 0)))
    (.instr (.constN 120114 0))

/-- One step right: scan the node at `i` if it has the label, else stop. -/
def fwdBody : Stmt :=
  .ifLtN 120113 120049
    (block [.addN 120116 120036 120113, .loadN 120090 120116, .addN 120116 120033 120090,
        .loadN 120118 120116] ;;
      ifEq 120118 120112 (nodeScanS ;; .instr (.addN 120113 120113 120011))
        (.instr (.constN 120114 0)))
    (.instr (.constN 120114 0))

/-- **The scan of the cluster of node `c`** (register `120110`). -/
def clusS : Stmt :=
  clusHead ;; .whileLtN 120012 120114 leftBody ;;
    .instr (.constN 120114 1) ;; .whileLtN 120012 120114 fwdBody

/-- The registers written by `clusS`. -/
def BC (r : ℕ) : Bool := BN r || decide (r = 120090) || decide (120111 ≤ r ∧ r ≤ 120118)

attribute [grind =] BC

theorem BC_const (r : ℕ) (h1 : 120010 ≤ r) (h2 : r ≤ 120049) : BC r = false := by
  grind

/-! ## The block of a label -/

section Block
variable {m : ℕ → ℕ} {V : QV} {W : ℕ}

/-- Left of the start of the block, the labels are different. -/
theorem lab_ne_left (hO : OrdOK m V W) {lo l : ℕ} (hlo : lo < V.μ) (hl : lab m V (ordAt m V lo) = l)
    (hstop : lo = 0 ∨ lab m V (ordAt m V (lo - 1)) ≠ l) {j : ℕ} (hj : j < lo) :
    lab m V (ordAt m V j) ≠ l := by
  rcases hstop with h | h
  · omega
  · have h1 := auto hO.sorted (lo - 1) lo
    have h2 := auto hO.sorted j (lo - 1)
    omega

/-- Right of the end of the block, the labels are different. -/
theorem lab_ne_right (hO : OrdOK m V W) {j' hi l : ℕ} (hj' : j' < hi)
    (hl : lab m V (ordAt m V j') = l) (hstop : hi = V.μ ∨ lab m V (ordAt m V hi) ≠ l) {j : ℕ}
    (hj : hi ≤ j) (hjμ : j < V.μ) : lab m V (ordAt m V j) ≠ l := by
  rcases hstop with h | h
  · omega
  · have h1 := auto hO.sorted j' hi
    have h2 := hO.sorted hi j hj hjμ
    omega

/-- The number of positions with label `l` from `i` on. -/
noncomputable def cntFrom (m : ℕ → ℕ) (V : QV) (l i : ℕ) : ℕ :=
  ((Finset.Ico i V.μ).filter fun j => lab m V (ordAt m V j) = l).card

/-- The number of positions with label `l` before `i`. -/
noncomputable def cntBelow (m : ℕ → ℕ) (V : QV) (l i : ℕ) : ℕ :=
  ((Finset.range i).filter fun j => lab m V (ordAt m V j) = l).card

theorem cntFrom_succ {l i : ℕ} (hi : i < V.μ) (hl : lab m V (ordAt m V i) = l) :
    cntFrom m V l i = cntFrom m V l (i + 1) + 1 := by
  unfold cntFrom
  have e : (Finset.Ico i V.μ).filter (fun j => lab m V (ordAt m V j) = l) =
      insert i ((Finset.Ico (i + 1) V.μ).filter fun j => lab m V (ordAt m V j) = l) := by
    grind
  grind

theorem cntBelow_pred {l i : ℕ} (hi : 0 < i) (hl : lab m V (ordAt m V (i - 1)) = l) :
    cntBelow m V l i = cntBelow m V l (i - 1) + 1 := by
  unfold cntBelow
  rw [show Finset.range i = insert (i - 1) (Finset.range (i - 1)) by
      grind, Finset.filter_insert, ite_eq_left hl, Finset.card_insert_of_notMem (by simp)]

/-- The positions with label `l` correspond to the nodes with label `l`. -/
theorem card_positions (hO : OrdOK m V W) (l : ℕ) :
    ((Finset.range V.μ).filter fun j => lab m V (ordAt m V j) = l).card = clusSize m V l := by
  unfold clusSize
  rw [← Finset.card_image_of_injOn
    fun i hi j hj h => auto hO.inj i j]
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hl⟩, rfl⟩; exact ⟨hO.lt i hi, hl⟩
  · rintro ⟨hu, hl⟩
    exact ⟨rkOf m V u, ⟨(hO.rk u hu).1, by rw [(hO.rk u hu).2]; omega⟩, (hO.rk u hu).2⟩

theorem cntFrom_le (l i : ℕ) : cntFrom m V l i ≤
    ((Finset.range V.μ).filter fun j => lab m V (ordAt m V j) = l).card := by
  apply Finset.card_le_card
  grind

theorem cntBelow_le (l i : ℕ) (hi : i ≤ V.μ) : cntBelow m V l i ≤
    ((Finset.range V.μ).filter fun j => lab m V (ordAt m V j) = l).card := by
  apply Finset.card_le_card
  grind

end Block

/-! ## The left walk -/

/-- **The invariant of the left walk.** -/
structure LInv (P : Polygon) (W : ℕ) (V : QV) (c₀ : Config) (l r0 : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  fr : FrameB (fun r => decide (120113 ≤ r ∧ r ≤ 120118)) c₀ c
  rl : c.nreg 120112 = l
  f_le : c.nreg 120114 ≤ 1
  i_le : c.nreg 120113 ≤ r0
  blk : ∀ j, c.nreg 120113 ≤ j → j ≤ r0 → lab c₀.nmem V (ordAt c₀.nmem V j) = l
  stop : c.nreg 120114 = 0 → c.nreg 120113 = 0 ∨
    lab c₀.nmem V (ordAt c₀.nmem V (c.nreg 120113 - 1)) ≠ l

theorem leftBody_inv {P : Polygon} {W : ℕ} {V : QV} {c₀ : Config} {l r0 : ℕ}
    (hq : QConst P V c₀) (hO : OrdOK c₀.nmem V W) (hr0 : r0 < V.μ) {c : Config}
    (h : LInv P W V c₀ l r0 c) (ht : c.nreg 120012 < c.nreg 120114) :
    ∃ c' k, Exec P W leftBody c c' k ∧ LInv P W V c₀ l r0 c' ∧
      13 * (cntBelow c₀.nmem V l (c'.nreg 120113) + c'.nreg 120114) + k + 2 ≤
        13 * (cntBelow c₀.nmem V l (c.nreg 120113) + c.nreg 120114) := by
  have hq' := auto hq.frame h.fr
  have hmem := h.fr.2.2.1
  have hf1 : c.nreg 120114 = 1 := by grind [LInv.f_le]
  have hw := h.wb
  by_cases hi0 : 0 < (c.nreg 120113)
  swap
  · -- at the left end
    obtain ⟨c₁, e₁, v₁⟩ := auto const_exec (P := P) hw 120114 0
    refine ⟨c₁, _, auto .ifLtN_false, ⟨e₁.wb_right, h.fr.trans (auto FrameB.mono (exec_frameB e₁ (B := fun r => decide (r = 120114))
        (by decide))), ?_, ?_, ?_,
      ?_, ?_⟩, ?_⟩
    all_goals grind [LInv.rl, LInv.blk]
  have hir := h.i_le
  have hu : ordAt c₀.nmem V ((c.nreg 120113) - 1) < V.μ := auto hO.lt
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.subN 120115 120113 120011,
      .addN 120116 120036 120115, .loadN 120117 120116, .addN 120116 120033 120117,
      .loadN 120118 120116]) c 5 c₁,
    (c₁.nreg 120115 = (c.nreg 120113) - 1 ∧ c₁.nreg 120118 = lab c₀.nmem V (ordAt c₀.nmem V ((c.nreg 120113) - 1)) ∧
        (agreesOn r c₁ c, r < 120115 ∨ 120118 < r) ∧ c₁.nmem = c.nmem ∧
        sameRest c₁ c) := by
    have hORD := hO.ORD_le
    have hLAB := hO.LAB_le
    exec_block
    · config_simp; rw [hq'.ORD, hq'.one]; omega
    · config_simp; rw [hq'.ORD, hq'.one, hq'.LAB, hmem]
      grind [ordAt]
    · refine ⟨rfl, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rw [hq'.one]
      · config_simp; rw [hq'.ORD, hq'.one, hq'.LAB, hmem]; rfl
      · upd_solve
  obtain ⟨x115⟩ := v₁
  have w₁ := e₁.wb_right
  have fr₁ : FrameB (fun r => decide (120113 ≤ r ∧ r ≤ 120118)) c c₁ :=
    (by grind)
  by_cases heq : lab c₀.nmem V (ordAt c₀.nmem V ((c.nreg 120113) - 1)) = l
  · -- move left
    have hq12 : c₁.nreg 120118 = c₁.nreg 120112 := by
      grind [LInv.rl]
    obtain ⟨c₂, e₂, v₂⟩ := copy_exec (P := P) w₁ 120113 120115
    refine ⟨c₂, _, auto .ifLtN_true _ (e₁ ;; ifEq_eq_exec hq12 e₂),
      ⟨e₂.wb_right, h.fr.trans (fr₁.trans (auto FrameB.mono (exec_frameB e₂ (B := fun r => decide (r = 120113))
        (by decide)))), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals grind [cntBelow_pred, LInv.blk]
  · -- stop
    have hq12 : c₁.nreg 120118 ≠ c₁.nreg 120112 := by
      grind [LInv.rl]
    obtain ⟨c₂, e₂, v₂⟩ := const_exec w₁ 120114 0 (by omega)
    obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec hq12 e₂
    refine ⟨c₂, _, auto .ifLtN_true _ (e₁ ;; ex'),
      ⟨e₂.wb_right, h.fr.trans (fr₁.trans (auto FrameB.mono (exec_frameB e₂ (B := fun r => decide (r = 120114))
        (by decide)))), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals grind [LInv.rl, LInv.blk]

/-! ## The forward walk -/

/-- **The invariant of the forward walk.** -/
structure FInv (P : Polygon) (W : ℕ) (C : Chain) (V : QV) (z : Point) (c₀ : Config)
    (S : Set Point) (l lo : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  q : QConst P V c
  b : BestOK P.n V.s V.m c
  fr : FrameB BC c₀ c
  rl : c.nreg 120112 = l
  f_le : c.nreg 120114 ≤ 1
  lo_le : lo ≤ c.nreg 120113
  i_le : c.nreg 120113 ≤ V.μ
  blk : ∀ j, lo ≤ j → j < c.nreg 120113 → lab c₀.nmem V (ordAt c₀.nmem V j) = l
  stop : c.nreg 120114 = 0 → c.nreg 120113 = V.μ ∨
    lab c₀.nmem V (ordAt c₀.nmem V (c.nreg 120113)) ≠ l
  hit : Sweep.FirstHitOpt (S ∪ {x | ∃ j, lo ≤ j ∧ j < c.nreg 120113 ∧
      x ∈ nodePts c₀.nmem V C (ordAt c₀.nmem V j)}) z (sgnOf V.σb)
    (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))

theorem fwdBody_inv {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
    {C : Chain} {V : QV} {z : Point} (hs : SemOK P C V z) {c₀ : Config} {S : Set Point}
    {l lo NC : ℕ} (hm : QMem V c₀.nmem W) (hO : OrdOK c₀.nmem V W)
    (hNC : ∀ u, u < V.μ → nodeCost c₀.nmem V u ≤ NC) {c : Config}
    (h : FInv P W C V z c₀ S l lo c) (ht : c.nreg 120012 < c.nreg 120114) :
    ∃ c' k, Exec P W fwdBody c c' k ∧ FInv P W C V z c₀ S l lo c' ∧
      (NC + 60) * cntFrom c₀.nmem V l (c'.nreg 120113) + 60 * c'.nreg 120114 + k + 2 ≤
        (NC + 60) * cntFrom c₀.nmem V l (c.nreg 120113) + 60 * c.nreg 120114 := by
  have hmem := h.fr.2.2.1
  have hf1 : c.nreg 120114 = 1 := by grind [FInv.f_le]
  have hw := h.wb
  have fconst : ∀ c₂ (e₂ : Exec P W (.instr (.constN 120114 0)) c c₂ 1),
      FrameB BC c c₂ := fun c₂ e₂ => auto FrameB.mono (exec_frameB e₂ (B := fun r => decide (r = 120114))
        (by decide))
  by_cases hiμ : c.nreg 120113 < V.μ
  swap
  · obtain ⟨c₁, e₁, v₁, r₁⟩ := auto const_exec (P := P) hw 120114 0
    have f₁ := fconst c₁ e₁
    refine ⟨c₁, _, .ifLtN_false (by rw [h.q.μ]; omega) e₁, ⟨e₁.wb_right, h.q.frame f₁ BC_const,
      ?_, h.fr.trans f₁, by grind [FInv.rl], by omega,
      by rwd [r₁]; exact h.lo_le, by rwd [r₁]; exact h.i_le,
      by grind [FInv.blk], fun _ => by
        left; rwd [r₁]; have := h.i_le; omega, ?_⟩, ?_⟩
    · unfold BestOK
      rwd [r₁, r₁, r₁]; exact h.b
    · rwd [show bestOf c₁ = bestOf c by
          grind [bestOf], r₁]; exact h.hit
    grind
  have hu := hO.lt _ hiμ
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.addN 120116 120036 120113,
      .loadN 120090 120116, .addN 120116 120033 120090, .loadN 120118 120116]) c 4 c₁,
    (c₁.nreg 120090 = ordAt c₀.nmem V (c.nreg 120113) ∧
        c₁.nreg 120118 = lab c₀.nmem V (ordAt c₀.nmem V (c.nreg 120113)) ∧
        keeps c₁ c [120090, 120116, 120118] ∧ c₁.nmem = c.nmem ∧
        sameRest c₁ c) := by
    have hORD := hO.ORD_le
    have hLAB := hO.LAB_le
    exec_block
    · rw [h.q.ORD]; omega
    · config_simp; rw [h.q.ORD, h.q.LAB, hmem]
      grind [ordAt]
    · refine ⟨rfl, ?_, ?_, fun r h1 h2 h3 => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rw [h.q.ORD, hmem]; rfl
      · config_simp; rw [h.q.ORD, h.q.LAB, hmem]; rfl
      · upd_solve
  obtain ⟨x90, x118, r₁, m₁, rr₁⟩ := v₁
  have fr₁ : FrameB BC c c₁ :=
    (by grind)
  have hq₁ := h.q.frame fr₁ BC_const
  have hbo₁ : bestOf c₁ = bestOf c := by
    grind [bestOf]
  have hb₁ : BestOK P.n V.s V.m c₁ := by
    unfold BestOK
    rwd [r₁, r₁, r₁]; exact h.b
  by_cases heq : lab c₀.nmem V (ordAt c₀.nmem V (c.nreg 120113)) = l
  · have hq12 : c₁.nreg 120118 = c₁.nreg 120112 := by
      grind [FInv.rl]
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂, hit₂⟩ := auto nodeScan_exec hG hW hs c₁ e₁.wb_right hq₁ hb₁
      _
      (S := S ∪ {x | ∃ j, lo ≤ j ∧ j < (c.nreg 120113) ∧ x ∈ nodePts c₀.nmem V C (ordAt c₀.nmem V j)})
      (by grind [FInv.hit])
    rw [x90, m₁, hmem] at hk₂ hit₂
    have hq₂ := hq₁.frame f₂ BN_const
    have x113 : c₂.nreg 120113 = (c.nreg 120113) :=
      by grind
    obtain ⟨c₃, e₃, v₃, r₃, m₃⟩ := add_exec (P := P) e₂.wb_right 120113 120113 120011
      (by rw [x113, hq₂.one]; have := hO.μ_le; omega)
    rw [x113, hq₂.one] at v₃
    have f₂' : FrameB BC c₁ c₂ := by grind
    have f₃ : FrameB BC c₂ c₃ := auto FrameB.mono (exec_frameB e₃ (B := fun r => decide (r = 120113))
      (by decide))
    refine ⟨c₃, _, .ifLtN_true (by rw [h.q.μ]; omega) (e₁ ;; ifEq_eq_exec hq12 (e₂ ;; e₃)),
      ⟨e₃.wb_right, hq₂.frame f₃ BC_const, ?_, auto h.fr.trans, ?_, ?_,
        by rw [v₃]; have := h.lo_le; omega, by omega, ?_, ?_, ?_⟩, ?_⟩
    · grind [BestOK]
    · grind
    · grind
    · grind [FInv.blk]
    · grind
    · rw [show bestOf c₃ = bestOf c₂ by
          grind [bestOf], v₃]
      have e : {x | ∃ j, lo ≤ j ∧ j < (c.nreg 120113) + 1 ∧ x ∈ nodePts c₀.nmem V C (ordAt c₀.nmem V j)} =
          {x | ∃ j, lo ≤ j ∧ j < (c.nreg 120113) ∧ x ∈ nodePts c₀.nmem V C (ordAt c₀.nmem V j)} ∪
            nodePts c₀.nmem V C (ordAt c₀.nmem V (c.nreg 120113)) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · grind
        · rintro (⟨j, h1, h2, hx⟩ | hx)
          · grind
          · exact ⟨(c.nreg 120113), h.lo_le, by omega, hx⟩
      grind
    · rwd [v₃, r₃, f₂.1, r₁,
        hf1, cntFrom_succ hiμ heq, Nat.mul_add, Nat.mul_one]
      grind
  · obtain ⟨c₂, e₂, v₂⟩ := auto const_exec (P := P) e₁.wb_right 120114 0
    obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec
      (S := nodeScanS ;; .instr (.addN 120113 120113 120011)) (show c₁.nreg 120118 ≠ c₁.nreg 120112 by
        grind [FInv.rl]) e₂
    have f₂ : FrameB BC c₁ c₂ := auto FrameB.mono (exec_frameB e₂ (B := fun r => decide (r = 120114))
      (by decide))
    have R : keeps c₂ c [120114, 120090, 120116, 120118] :=
      by grind
    refine ⟨c₂, _, .ifLtN_true (by rw [h.q.μ]; omega) (e₁ ;; ex'),
      ⟨e₂.wb_right, hq₁.frame f₂ BC_const, ?_, h.fr.trans (fr₁.trans f₂),
        by grind [FInv.rl], by omega,
        by rwd [R]; exact h.lo_le,
        by grind,
        by grind [FInv.blk],
        by grind,
        ?_⟩, ?_⟩
    · grind [BestOK]
    · rwd [show bestOf c₂ = bestOf c by
          grind [bestOf], R]; exact h.hit
    grind

/-! ## The scan of a cluster -/

/-- **The scan of the cluster of node `c`** (register `120110`). -/
theorem clusS_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : 8 * P.n + 32 ≤ W)
    {C : Chain} {V : QV} {z : Point} (hs : SemOK P C V z) (c : Config) (hw : WordsBounded W c)
    (hq : QConst P V c) (hb : BestOK P.n V.s V.m c) (hm : QMem V c.nmem W) (hO : OrdOK c.nmem V W)
    (hcμ : c.nreg 120110 < V.μ) {NC : ℕ} (hNC : ∀ u, u < V.μ → nodeCost c.nmem V u ≤ NC)
    {S : Set Point}
    (hS : Sweep.FirstHitOpt S z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))) :
    runs P W clusS c ((clusSize c.nmem V (lab c.nmem V (c.nreg 120110)) + 2) * (NC + 80)) c',
      FrameB BC c c' ∧ BestOK P.n V.s V.m c' ∧
      Sweep.FirstHitOpt (S ∪ clusPts c.nmem V C (lab c.nmem V (c.nreg 120110))) z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) := by
  obtain ⟨u₀, hu₀⟩ : ∃ u, c.nreg 120110 = u := by grind
  rw [hu₀] at hcμ ⊢
  obtain ⟨l, hl⟩ : ∃ l, lab c.nmem V u₀ = l := by grind
  rw [hl]
  obtain ⟨hr0μ, hr0u⟩ := hO.rk u₀ hcμ
  obtain ⟨r0, hr0⟩ : ∃ r, rkOf c.nmem V u₀ = r := by grind
  rw [hr0] at hr0μ hr0u
  have hLAB := hO.LAB_le
  have hRK := hO.RK_le
  -- 1. the head
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W clusHead c 5 c₁,
    (c₁.nreg 120112 = l ∧ c₁.nreg 120113 = r0 ∧ c₁.nreg 120114 = 1 ∧
        (agreesOn r c₁ c, r < 120111 ∨ 120114 < r) ∧ c₁.nmem = c.nmem ∧
        sameRest c₁ c) := by
    exec_block
    · rw [hq.LAB, hu₀]; omega
    · config_simp; rw [hq.RK, hu₀]; omega
    · omega
    · refine ⟨rfl, ?_, ?_, by config_simp, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
      · config_simp; rwa [hq.LAB, hu₀]
      · config_simp; rwa [hq.RK, hu₀]
      · upd_solve
  obtain ⟨x112, x113, x114, r₁, m₁, rr₁⟩ := v₁
  have fr₁ : FrameB (fun r => decide (120111 ≤ r ∧ r ≤ 120114)) c c₁ :=
    (by grind)
  have hq₁ := auto hq.frame
  -- 2. the left walk
  obtain ⟨c₂, k₂, e₂, L₂, hex₂, hk₂⟩ := Exec.whileLtN_potential
    (LInv P W V c₁ l r0) (fun d => 13 * (cntBelow c₁.nmem V l (d.nreg 120113) + d.nreg 120114))
    (fun _ h => h.wb)
    (fun d hd ht => auto leftBody_inv hq₁ (by rwa [m₁])) (by
      refine ⟨e₁.wb_right, FrameB.refl _ _, x112, by omega, by omega, fun j h1 h2 => ?_,
        by omega⟩
      rwa [m₁, show j = r0 by omega, hr0u])
  have hq₂ := auto hq₁.frame L₂.fr
  obtain ⟨lo, hlo⟩ : ∃ lo, c₂.nreg 120113 = lo := by grind
  have hlo_r0 : lo ≤ r0 := by rw [← hlo]; exact L₂.i_le
  have hstop := L₂.stop (by rw [hq₂.zero] at hex₂; omega)
  rw [hlo] at hstop
  -- 3. the forward walk
  obtain ⟨c₃, e₃, v₃, r₃⟩ := auto const_exec (P := P) L₂.wb 120114 1
  have fr₃ : FrameB (fun r => decide (r = 120114)) c₂ c₃ := exec_frameB e₃ (by decide)
  have mm : c₃.nmem = c.nmem := by rw [fr₃.2.2.1, L₂.fr.2.2.1, m₁]
  have R₃ : agreesOn r c₃ c, (r < 120111 ∨ 120118 < r) := fun r hr => by
    rw [auto r₃ r, auto L₂.fr.1 r,
      auto r₁ r]
  have x3 : c₃.nreg 120113 = lo := by grind
  obtain ⟨c₄, k₄, e₄, F₄, hex₄, hk₄⟩ := Exec.whileLtN_potential
    (FInv P W C V z c₃ S l lo)
    (fun d => (NC + 60) * cntFrom c₃.nmem V l (d.nreg 120113) + 60 * d.nreg 120114)
    (fun _ h => h.wb)
    (fun d hd ht => auto fwdBody_inv) (by
      refine ⟨e₃.wb_right, auto hq₂.frame,
        ?_, FrameB.refl _ _, ?_, by omega, by omega, by omega,
        by omega, by omega, ?_⟩
      · grind [BestOK]
      · rwd [r₃, L₂.fr.1, x112]
      · rw [show bestOf c₃ = bestOf c by
            grind [bestOf], x3]
        rw [show {x | ∃ j, lo ≤ j ∧ j < lo ∧ x ∈ nodePts c₃.nmem V C (ordAt c₃.nmem V j)} = ∅ by
            grind, Set.union_empty]; omega)
  obtain ⟨hi, hhi⟩ : ∃ hi, c₄.nreg 120113 = hi := by grind
  have hstop4 := F₄.stop (by rw [F₄.q.zero] at hex₄; omega)
  rw [hhi] at hstop4
  have hlo4 : lo ≤ hi := by rw [← hhi]; exact F₄.lo_le
  have hhiμ : hi ≤ V.μ := by rw [← hhi]; exact F₄.i_le
  -- the block is `[lo, hi)`
  have hO3 : OrdOK c₃.nmem V W := by grind
  rw [← mm]
  have hblkL : ∀ j, lo ≤ j → j ≤ r0 → lab c₃.nmem V (ordAt c₃.nmem V j) = l := by
    grind [LInv.blk]
  have hmemb : ∀ j, j < V.μ → (lab c₃.nmem V (ordAt c₃.nmem V j) = l ↔ lo ≤ j ∧ j < hi) := by
    intro j hj
    constructor
    · intro hjl
      refine ⟨?_, ?_⟩
      · by_contra hc; push Not at hc
        exact auto lab_ne_left hO3 _ (hblkL lo le_rfl hlo_r0)
      · by_contra hc; push Not at hc
        exact auto lab_ne_right hO3 _ (hblkL r0 hlo_r0 le_rfl) hstop4 hc hj hjl
    grind [FInv.blk]
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, ?_, ?_, F₄.b, ?_⟩
  · -- the cost
    have hcs := card_positions hO3 l
    have hc1 : cntBelow c₁.nmem V l r0 ≤ clusSize c₃.nmem V l := by
      rw [← hcs, show c₁.nmem = c₃.nmem by grind]; exact cntBelow_le l r0 hr0μ.le
    have hc2 : cntFrom c₃.nmem V l lo ≤ clusSize c₃.nmem V l := by
      grind [cntFrom_le]
    rw [x113, x114] at hk₂
    rw [x3, v₃] at hk₄
    have h1 : (NC + 60) * cntFrom c₃.nmem V l lo ≤ (NC + 60) * clusSize c₃.nmem V l :=
      Nat.mul_le_mul_left _ hc2
    grind
  · have f₁' : FrameB BC c c₁ := by grind
    have f₃' : FrameB BC c₂ c₃ := by grind
    exact f₁'.trans ((FrameB.mono L₂.fr (by grind)).trans (f₃'.trans F₄.fr))
  · have e : clusPts c₃.nmem V C l =
        {x | ∃ j, lo ≤ j ∧ j < c₄.nreg 120113 ∧ x ∈ nodePts c₃.nmem V C (ordAt c₃.nmem V j)} := by
      rw [hhi]
      ext x
      simp only [clusPts, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, hul⟩
        obtain ⟨hru⟩ := hO3.rk u hu
        grind
      · rintro ⟨j, h1, h2, hx⟩
        exact ⟨ordAt c₃.nmem V j, auto hO3.lt j, by grind, hx⟩
    grind [FInv.hit]
