module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamPos

/-!
# Lemma 3.6 (WP-H), RAM part 13: the candidates and their clusters

`candS rP` locates the walk position `(w, hz + 1)` (`w` in register `rP`) with `myLoc`: a spine
position `p`; then it scans the clusters of the candidate nodes `p`, `succP A p`, `predP A p`
with `clusS`.  Main result: `candS_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey NFLoc OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {W NC CS rP : ℕ}

/-- **Locate the position in `rP` and scan the clusters of its candidates.** -/
def candS (rP : ℕ) : Stmt :=
  block [.copyN 50000 120040, .copyN 50001 120014, .copyN 50002 rP, .addN 50003 120023 120011] ;;
    myLoc ;;
      .instr (.copyN 120110 120170) ;;
        clusS ;;
          (block [.copyN 120186 120170, .addN 120110 120186 120011] ;;
              .ifLtN 120110 120030 .skip (.instr (.constN 120110 0))) ;;
            clusS ;;
              .ifLtN 120012 120186 (.instr (.subN 120110 120186 120011))
                  (.instr (.subN 120110 120030 120011)) ;;
                clusS

/-- **The memory facts of double identification.** -/
structure LocMemOK (P : Polygon) (V : QV) (m : ℕ → ℕ) (W : ℕ) (M : Model) (N : NF) : Prop where
  md : ModelDescAt m V.MD P.sheared M
  good : M.GoodModel
  md_le : V.MD + 6 ≤ W
  chwf : LocChainWF P W m V.MD
  nf : NFAt m V.NB N
  isNF : M.IsNF P.sheared N
  A : V.A = N.arcs.length
  st : ∀ j, j < N.arcs.length → M.ProperPos P.sheared P.n (N.arc j).s
  tab : ∀ j, j < V.L → m (V.TB + j) = 2 ^ j
  A_lt : V.A < 2 ^ V.L
  NB_le : V.NB + 7 ≤ V.TB
  AB_le : m (V.NB + 4) + 5 * V.A ≤ V.TB
  SB_le : m (V.NB + 6) + V.A ≤ V.TB
  TB_le : V.TB + V.L ≤ W
  A_le : V.A ≤ V.μ

/-- The registers written by `candS`. -/
def BCa (r : ℕ) : Bool := BL r || BC r || decide (r = 120110) || decide (r = 120186)

attribute [grind =] BCa

/-- The cluster scans of the three candidates of a spine position. -/
def clusPts3 (m : ℕ → ℕ) (V : QV) (C : Chain) (p : ℕ) : Set Point :=
  clusPts m V C (lab m V p) ∪ clusPts m V C (lab m V (succP V.A p)) ∪
    clusPts m V C (lab m V (predP V.A p))

open Classical in
/-- **Locate the position and scan the clusters of its candidates.** -/
theorem candS_exec (hcov : ArcCoverSpec) {P : Polygon} (hG : P.GoodEnv)
    (hW : 8 * P.n + 32 ≤ W) {C : Chain} {V : QV} {z : Point} (hs : SemOK P C V z) (c : Config)
    (hw : WordsBounded W c) (hq : QConst P V c) (hb : BestOK P.n V.s V.m c)
    (hm : QMem V c.nmem W) (hO : OrdOK c.nmem V W) {M : Model} {N : NF}
    (hL : LocMemOK P V c.nmem W M N)
    (hNC : ∀ u, u < V.μ → nodeCost c.nmem V u ≤ NC)
    (hCS : ∀ u, u < V.μ → clusSize c.nmem V (lab c.nmem V u) ≤ CS)
    (hrP : 120160 ≤ rP ∧ rP ≤ 120163) (hwn : c.nreg rP < M.W.n)
    (hx : M.ProperPos P.sheared P.n ⟨c.nreg rP, V.hz + 1⟩) {S : Set Point}
    (hS : Sweep.FirstHitOpt S z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c))) :
    ∃ c' k p, Exec P W (candS rP) c c' k ∧ k ≤ 5500 * (V.L + 1) + 3 * ((CS + 2) * (NC + 80)) + 30 ∧
      FrameB BCa c c' ∧ BestOK P.n V.s V.m c' ∧ p < V.A ∧
      (¬ M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨c.nreg rP, V.hz + 1⟩) →
        N.F M P.sheared = ∅ ∨ sideInArc (M.key P.sheared (N.arc (N.seq.getD p 0)).s)
          (M.key P.sheared (N.arc (N.seq.getD p 0)).e) (M.key P.sheared ⟨c.nreg rP, V.hz + 1⟩)) ∧
      (M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨c.nreg rP, V.hz + 1⟩) →
        M.key P.sheared (N.arc (N.seq.getD p 0)).s = M.key P.sheared ⟨c.nreg rP, V.hz + 1⟩ ∨
          M.key P.sheared (N.arc (N.seq.getD p 0)).e = M.key P.sheared ⟨c.nreg rP, V.hz + 1⟩) ∧
      Sweep.FirstHitOpt (S ∪ clusPts3 c.nmem V C p) z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) := by
  have hn := hs.hv.hz_lt
  -- 1. the inputs of double identification
  obtain ⟨c₁, k₁, e₁, hk₁, v₁⟩ : runsEq P W (block [.copyN 50000 120040, .copyN 50001 120014,
      .copyN 50002 rP, .addN 50003 120023 120011]) c 4 c₁,
    (c₁.nreg 50000 = V.MD ∧ c₁.nreg 50001 = V.NB ∧ c₁.nreg 50002 = c.nreg rP ∧
        c₁.nreg 50003 = V.hz + 1 ∧ (agreesOn r c₁ c, r < 50000 ∨ 50003 < r) ∧
        c₁.nmem = c.nmem) := by
    have q40 := hq.MD
    have q14 := hq.NB
    have q23 := hq.hz
    have q11 := hq.one
    exec_block
    all_goals grind
  obtain ⟨x50000, x50001, x50002, x50003, r₁, m₁⟩ := v₁
  have_hq₁
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hp₂, hloc1, hloc2⟩ := auto myLoc_exec hcov
    e₁.wb_right ⟨hG, by omega, by rw [x50000]; exact hL.md_le, by grind [LocMemOK.chwf],
      M, by grind [LocMemOK.md], by omega⟩ hG _
    (by grind [LocMemOK.md]) hL.good (by grind [LocMemOK.nf]) hL.isNF
    _ hL.st hq₁.TB hq₁.L hq₁.zero hq₁.one
    (fun j hj => by grind [LocMemOK.tab]) (by grind [LocMemOK.A_lt, LocMemOK.A])
    (by grind [LocMemOK.NB_le]) (by rw [x50001, m₁, ← hL.A]; exact hL.AB_le)
    (by rw [x50001, m₁, ← hL.A]; exact hL.SB_le) hL.TB_le
  rw [x50002, x50003] at hloc1 hloc2
  obtain ⟨p, hp⟩ : ∃ p, c₂.nreg 120170 = p := by grind
  rw [hp] at hp₂ hloc1 hloc2
  have hpA : p < V.A := by grind [LocMemOK.A]
  have hpμ : p < V.μ := by have := hL.A_le; omega
  obtain ⟨c₃, e₃, v₃, r₃⟩ := copy_exec (P := P) e₂.wb_right 120110 120170
  rw [hp] at v₃
  have hq₃ : QConst P V c₃ := auto (auto hq₁.frame).congr
  have hm₃ : c₃.nmem = c.nmem := by
    rw [← f₂.2.2.1.trans m₁]; exact (exec_frameB e₃ (B := fun r => decide (r = 120110)) (by decide)).2.2.1
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, hb₄, hit₄⟩ := auto clusS_exec hG hW hs c₃ e₃.wb_right hq₃ (by grind [BestOK])
    _ _ _ (NC := NC)
    _ (S := S) (by grind [bestOf])
  rw [v₃, hm₃] at hk₄ hit₄
  have hq₄ := hq₃.frame f₄ BC_const
  have x170 : c₄.nreg 120170 = p := by grind
  -- 4. the cluster of the successor
  obtain ⟨c₅, k₅, e₅, hk₅, v₅⟩ : runs P W (block [.copyN 120186 120170,
      .addN 120110 120186 120011] ;; .ifLtN 120110 120030 .skip (.instr (.constN 120110 0))) c₄ 5 c₅,
    (c₅.nreg 120110 = succP V.A p ∧ c₅.nreg 120186 = p ∧
        keeps c₅ c₄ [120110, 120186] ∧ c₅.nmem = c₄.nmem ∧
        sameRest c₅ c₄) := by
    have w₄ := e₄.wb_right
    obtain ⟨d₁, k₁', e₁', hk₁', q⟩ : runsEq P W (block [.copyN 120186 120170,
        .addN 120110 120186 120011]) c₄ 2 d₁,
      (d₁.nreg 120110 = p + 1 ∧
          d₁.nreg 120186 = p ∧ keeps d₁ c₄ [120110, 120186] ∧
          d₁.nmem = c₄.nmem ∧ sameRest d₁ c₄) := by
      exec_block
      · config_simp; rw [x170, hq₄.one]; have := hO.μ_le; omega
      · refine ⟨rfl, ?_, ?_, by grind, rfl, rfl, rfl, rfl⟩
        · config_simp; rw [x170, hq₄.one]
        grind
    obtain ⟨q110, q186, qr, qm, qrr, qrm, qo⟩ := q
    have hqA := (qr _ (by decide) (by decide)).trans hq₄.A
    by_cases hs1 : p + 1 < V.A
    · refine ⟨d₁, _, e₁' ;; auto .ifLtN_true _ (.skip e₁'.wb_right),
        by omega, ?_, q186, qr, qm, qrr, qrm, qo⟩
      grind
    · obtain ⟨d₂, e₂', v₂'⟩ := const_exec e₁'.wb_right 120110 0 (by omega)
      have f₂' := exec_frameB e₂' (B := fun r => decide (r = 120110)) (by decide)
      refine ⟨d₂, _, e₁' ;; auto .ifLtN_false, by omega, ?_,
        by grind, by grind,
        f₂'.2.2.1.trans qm, by rw [show d₂.rreg = d₁.rreg from funext fun r =>
          auto exec_rframe e₂' (B := fun _ => false) _ r rfl]; omega,
        f₂'.2.2.2.1.trans qrm, f₂'.2.2.2.2.trans qo⟩
      grind
  obtain ⟨v110, v186, r₅, m₅, -⟩ := v₅
  have hq₅ := hq₄.congr fun r h1 h2 => auto r₅ r
  have hsμ : succP V.A p < V.μ := by grind [LocMemOK.A_le]
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, hb₆, hit₆⟩ := auto clusS_exec hG hW hs c₅ e₅.wb_right hq₅ (by grind [BestOK])
    _ _ _ (NC := NC)
    _
    (S := S ∪ clusPts c.nmem V C (lab c.nmem V p)) (by grind [bestOf])
  rw [v110, m₅.trans (f₄.2.2.1.trans hm₃)] at hk₆ hit₆
  have hq₆ := hq₅.frame f₆ BC_const
  have x186 := (f₆.1 _ (by decide)).trans v186
  -- 5. the cluster of the predecessor
  obtain ⟨c₇, k₇, e₇, hk₇, v₇, r₇, m₇⟩ : runs P W (.ifLtN 120012 120186
      (.instr (.subN 120110 120186 120011)) (.instr (.subN 120110 120030 120011))) c₆ 3 c₇,
    c₇.nreg 120110 = predP V.A p ∧ keeps c₇ c₆ [120110] ∧
      c₇.nmem = c₆.nmem := by
    by_cases h0 : 0 < p
    · refine ⟨_, _, .ifLtN_true (by rw [hq₆.zero, x186]; omega) (Exec.subN e₆.wb_right _ _ _), by omega,
        ?_, by grind, rfl⟩
      config_simp; rw [x186, hq₆.one]; grind
    · refine ⟨_, _, auto .ifLtN_false _ (Exec.subN e₆.wb_right _ _ _), by omega,
        ?_, by grind, rfl⟩
      config_simp; rw [hq₆.A, hq₆.one]; grind
  have hbo₇ : bestOf c₇ = bestOf c₆ := by
    unfold bestOf; rwd [r₇, r₇]
  have hpμ' : predP V.A p < V.μ := by have := hL.A_le; grind
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, hb₈, hit₈⟩ := auto clusS_exec hG hW hs c₇ e₇.wb_right (auto hq₆.congr) (by grind [BestOK])
    _ _ _ (NC := NC)
    _
    (S := S ∪ clusPts c.nmem V C (lab c.nmem V p) ∪ clusPts c.nmem V C (lab c.nmem V (succP V.A p)))
  rw [v₇, m₇.trans (f₆.2.2.1.trans (m₅.trans (f₄.2.2.1.trans hm₃)))] at hk₈ hit₈
  -- the frame
  have fr : FrameB BCa c c₈ := (FrameB.mono (exec_frameB e₁ (B := fun r => decide (50000 ≤ r ∧ r ≤ 50003))
          (by simp [block, wr, wrOK])) (by grind)).trans ((FrameB.mono f₂ (by grind)).trans ((FrameB.mono (exec_frameB e₃ (B := fun r => decide (r = 120110)) (by decide)) (by grind)).trans ((FrameB.mono f₄ (by grind)).trans ((FrameB.mono (auto exec_frameB e₅ (B := fun r => decide (r = 120110) || decide (r = 120186))) (by grind)).trans ((FrameB.mono f₆ (by grind)).trans ((FrameB.mono (exec_frameB e₇ (B := fun r => decide (r = 120110)) (by decide)) (by grind)).trans (auto FrameB.mono)))))))
  refine ⟨c₈, _, p, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, ?_, fr, hb₈, hpA, hloc1, hloc2, ?_⟩
  · have a4 := hCS p hpμ
    have a6 := hCS _ hsμ
    have a8 := hCS _ hpμ'
    have b4 : (clusSize c.nmem V (lab c.nmem V p) + 2) * (NC + 80) ≤ (CS + 2) * (NC + 80) :=
      auto Nat.mul_le_mul_right
    have b6 : (clusSize c.nmem V (lab c.nmem V (succP V.A p)) + 2) * (NC + 80) ≤
        (CS + 2) * (NC + 80) := auto Nat.mul_le_mul_right
    have b8 : (clusSize c.nmem V (lab c.nmem V (predP V.A p)) + 2) * (NC + 80) ≤
        (CS + 2) * (NC + 80) := auto Nat.mul_le_mul_right
    omega
  grind [clusPts3]
