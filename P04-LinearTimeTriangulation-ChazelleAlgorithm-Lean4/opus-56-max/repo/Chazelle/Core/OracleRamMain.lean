module

public import Chazelle.Core.OracleRamCand

/-!
# Lemma 3.6 (WP-H), RAM part 14: the main phase of the query

`mainS` (the ray does not start along a chord): scan the nodes of `D*`, choose the stopping
point, compute its walk positions, locate them and scan the clusters of the candidates, and
output the best hit (`120005` flag, `120006` edge of `Q`).  Main result: `mainS_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey NFLoc OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {P : Polygon} {C : Chain} {V : QV} {r W NC CS : ℕ}

/-- **The main phase.** -/
def mainS : Stmt :=
  .instr (.constN 120050 0) ;;
    dstarS ;; tchS ;; posS ;; candS 120160 ;; candS 120161 ;;
      candS 120162 ;; candS 120163 ;; block [.copyN 120005 120050,
        .copyN 120006 120051]

/-- The `k`-th walk edge of the stopping point. -/
def posK (q : ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

/-- The comparison of the chord's near end and the hit on `D*` (in the program's sense). -/
def CBof (P : Polygon) (C : Chain) (V : QV) (bD : Option ℕ) (near : ℕ) : Prop :=
  match bD with
  | some cD => if V.σb = 1 then EndLtD P C V (eIdx P.n V.s cD) near V.hz
      else EndGtD P C V (eIdx P.n V.s cD) near V.hz
  | none => False

/-- **The locate facts** for the walk position `(w, hz + 1)` and the answer `p`. -/
def LocFacts (P : Polygon) (M : Model) (N : NF) (hz w p : ℕ) : Prop :=
  (¬ M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨w, hz + 1⟩) →
    N.F M P.sheared = ∅ ∨ sideInArc (M.key P.sheared (N.arc (N.seq.getD p 0)).s)
      (M.key P.sheared (N.arc (N.seq.getD p 0)).e) (M.key P.sheared ⟨w, hz + 1⟩)) ∧
  (M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨w, hz + 1⟩) →
    M.key P.sheared (N.arc (N.seq.getD p 0)).s = M.key P.sheared ⟨w, hz + 1⟩ ∨
      M.key P.sheared (N.arc (N.seq.getD p 0)).e = M.key P.sheared ⟨w, hz + 1⟩)

/-- The registers written by `mainS`. -/
def BMain (r : ℕ) : Bool :=
  BD r || BT r || BPo r || BCa r || decide (r = 120005) || decide (r = 120006) || decide (r = 120050)

attribute [grind =] BMain

open Classical in
/-- The choice of `tchS` with the registers' comparison is the choice with `CBof`. -/
theorem selOf_cb {c : Config} (hb : BestOK P.n V.s V.m c)
    (found : Prop) (near : ℕ) :
    selOf C V (bestOf c) found near
        (if V.σb = 1 then EndLtD P C V (c.nreg 120051) near V.hz
          else EndGtD P C V (c.nreg 120051) near V.hz) =
      selOf C V (bestOf c) found near (CBof P C V (bestOf c) near) := by
  unfold selOf
  by_cases hf : c.nreg 120050 = 1
  · have he := (hb.2 hf).1
    grind [CBof, bestOf]
  grind [bestOf]

/-- The cost of one locate-and-clusters step. -/
def candCost (V : QV) (NC CS : ℕ) : ℕ := 5500 * (V.L + 1) + 3 * ((CS + 2) * (NC + 80)) + 30

theorem BCa_main (h : BCa r = true) : BMain r = true := by grind

open Classical in
/-- **The main phase of the query.** -/
theorem mainS_exec (hcov : ArcCoverSpec) (hG : P.GoodEnv)
    (hW : 8 * P.n + 32 ≤ W) {z : Point} (hs : SemOK P C V z) (c : Config)
    (hw : WordsBounded W c) (hq : QConst P V c) (hm : QMem V c.nmem W) (hO : OrdOK c.nmem V W)
    {N : NF} (hL : LocMemOK P V c.nmem W C.model N) (hDL : V.DL + V.nD ≤ W)
    (htv : V.tv < P.n)
    (hNC : ∀ u, u < V.μ → nodeCost c.nmem V u ≤ NC)
    (hCS : ∀ u, u < V.μ → clusSize c.nmem V (lab c.nmem V u) ≤ CS)
    (hf : c.nreg 120140 ≤ 1)
    (hvalid : ∀ bD,
      Sweep.FirstHitOpt (dstarPts c.nmem V C V.nD) z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z bD) → (∀ cb, bD = some cb → cb < V.m) →
      ∀ k, k < 4 →
        posK (posOf V P.n (selOf C V bD (c.nreg 120140 = 1) (c.nreg 120141)
          (CBof P C V bD (c.nreg 120141)))) k < C.model.W.n ∧
        C.model.ProperPos P.sheared P.n ⟨posK (posOf V P.n (selOf C V bD (c.nreg 120140 = 1)
          (c.nreg 120141) (CBof P C V bD (c.nreg 120141)))) k, V.hz + 1⟩) :
    ∃ c' k bD, Exec P W mainS c c' k ∧
      k ≤ dstarCost c.nmem V + 4 * candCost V NC CS + 500 ∧ FrameB BMain c c' ∧
      Sweep.FirstHitOpt (dstarPts c.nmem V C V.nD) z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z bD) ∧ (∀ cb, bD = some cb → cb < V.m) ∧
      ∃ pk : ℕ → ℕ, (∀ k, k < 4 → pk k < V.A ∧ LocFacts P C.model N V.hz
          (posK (posOf V P.n (selOf C V bD (c.nreg 120140 = 1) (c.nreg 120141)
            (CBof P C V bD (c.nreg 120141)))) k) (pk k)) ∧
        Sweep.FirstHitOpt (dstarPts c.nmem V C V.nD ∪ clusPts3 c.nmem V C (pk 0) ∪
            clusPts3 c.nmem V C (pk 1) ∪ clusPts3 c.nmem V C (pk 2) ∪ clusPts3 c.nmem V C (pk 3))
          z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) ∧
        BestOK P.n V.s V.m c' ∧ c'.nreg 120005 = c'.nreg 120050 ∧
        c'.nreg 120006 = c'.nreg 120051 := by
  obtain ⟨c₁, e₁, v₁⟩ := const_exec (P := P) hw 120050 0 (by omega)
  have hq₁ : QConst P V c₁ := hq.congr (by grind)
  have m₁ :=
    (exec_frameB e₁ (B := fun r => decide (r = 120050)) (by decide)).2.2.1
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂, hit₂⟩ := dstarS_exec (P := P) hG hW hs c₁ e₁.wb_right hq₁ ⟨by omega, by omega⟩
    (by grind) hDL (S := ∅) (by rw [show bestOf c₁ = none by grind [bestOf]]; intro t _ h; grind)
  rw [m₁, Set.empty_union] at hit₂
  rw [m₁] at hk₂
  set bD := bestOf c₂ with hbD
  have hbDm : ∀ cb, bD = some cb → cb < V.m := by
    intro cb h
    unfold bestOf at hbD
    by_cases hfl : c₂.nreg 120050 = 1
    · rw [hbD, ite_eq_left hfl] at h; cases h; exact (hb₂.2 hfl).2
    grind
  have x140 : c₂.nreg 120140 = c.nreg 120140 := by
    grind
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, s₃⟩ := tchS_exec (P := P) hG hW hs.hv htv c₂ e₂.wb_right (hq₁.frame f₂ BD_const)
    (by omega) hb₂
  rw [selOf_cb hb₂, x140, show c₂.nreg 120141 = c.nreg 120141 by
      grind, ← hbD] at s₃
  set sel := selOf C V bD (c.nreg 120140 = 1) (c.nreg 120141) (CBof P C V bD (c.nreg 120141))
    with hsel
  have hq₃ : QConst P V c₃ := (hq₁.frame f₂ BD_const).frame f₃ (by grind)
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, v₄⟩ := posS_exec (P := P) hW hs.hv c₃ e₃.wb_right hq₃ s₃ (by grind [bestOf, boxSel, chordSel, selOf]) (by
      rw [hsel]; unfold selOf
      by_cases h : c.nreg 120140 = 1 ∧ (bD = none ∨ CBof P C V bD (c.nreg 120141))
      · rw [ite_eq_left h]; unfold chordSel
        split_ifs <;> simp <;> rw [hs.hv.m] <;> exact tci_lt C _
      grind [boxSel])
  have hq₄ : QConst P V c₄ := hq₃.frame f₄ (by grind)
  have hvd := hvalid bD hit₂ hbDm
  rw [← hsel] at hvd
  set q := posOf V P.n sel with hqdef
  have xq : ∀ k, k < 4 → c₄.nreg (120160 + k) = posK q k := by
    grind [posK]
  -- the best-hit registers before the candidates
  have hBDbest : agreesOn r c₄ c₂, BT r = false → BPo r = false := by grind
  have hbo₄ : bestOf c₄ = bD := by
    grind [bestOf]
  -- 5 – 8. the candidates
  have candStep : ∀ (k : ℕ), k < 4 → ∀ (d : Config), WordsBounded W d → QConst P V d →
      BestOK P.n V.s V.m d → d.nmem = c.nmem → d.nreg (120160 + k) = posK q k →
      ∀ (S : Set Point), Sweep.FirstHitOpt S z (sgnOf V.σb)
        (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf d)) →
      ∃ d' k' p, Exec P W (candS (120160 + k)) d d' k' ∧ k' ≤ candCost V NC CS ∧
        FrameB BCa d d' ∧ BestOK P.n V.s V.m d' ∧ p < V.A ∧
        LocFacts P C.model N V.hz (posK q k) p ∧
        Sweep.FirstHitOpt (S ∪ clusPts3 c.nmem V C p) z (sgnOf V.σb)
          (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf d')) := by
    intro k hk d hd hqd hbd hmd hpos S hS
    obtain ⟨d', k', p, ex, hk', fr, hb', hp, hl1, hl2, hit⟩ := candS_exec hcov (P := P) hG hW hs d hd
      hqd hbd (by grind) (by grind) (by rw [hmd]; omega)
      (NC := NC) (CS := CS) (by grind)
      (by grind) (rP := 120160 + k) (by omega)
      (by grind) (by grind) hS
    rw [hpos] at hl1 hl2
    rw [hmd] at hit
    exact ⟨d', k', p, ex, hk', fr, hb', hp, ⟨hl1, hl2⟩, hit⟩
  have keepPos : ∀ (d d' : Config), FrameB BCa d d' → ∀ k, k < 4 →
      d'.nreg (120160 + k) = d.nreg (120160 + k) := fun d d' fr k hk =>
    fr.1 _ (by simp only [BCa, BL, BC, BN, BA, BW, BE, Bdir, Bloc, Bcmp, Bk, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]; omega)
  have hBCac : ∀ r, 120010 ≤ r → r ≤ 120049 → BCa r = false := fun r h1 h2 => by
    simp only [BCa, BL, BC, BN, BA, BW, BE, Bdir, Bloc, Bcmp, Bk, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]; omega
  obtain ⟨c₅, k₅, p₀, e₅, hk₅, f₅, hb₅, hp₀, hl₀, hit₅⟩ := candStep 0 (by norm_num) c₄ e₄.wb_right hq₄
    (by
      unfold BestOK
      rw [hBDbest 120050 (by decide) (by decide), hBDbest 120051 (by decide) (by decide),
        hBDbest 120052 (by decide) (by decide)]
      exact hb₂) (f₄.2.2.1.trans (f₃.2.2.1.trans (f₂.2.2.1.trans m₁))) ((by grind)) (dstarPts c.nmem V C V.nD) (by grind)
  have hq₅ := hq₄.frame f₅ hBCac
  obtain ⟨c₆, k₆, p₁, e₆, hk₆, f₆, hb₆, hp₁, hl₁, hit₆⟩ := candStep 1 (by norm_num) c₅ e₅.wb_right hq₅
    hb₅ (f₅.2.2.1.trans (f₄.2.2.1.trans (f₃.2.2.1.trans (f₂.2.2.1.trans m₁)))) (by grind) _ hit₅
  have hq₆ := hq₅.frame f₆ hBCac
  obtain ⟨c₇, k₇, p₂, e₇, hk₇, f₇, hb₇, hp₂, hl₂, hit₇⟩ := candStep 2 (by norm_num) c₆ e₆.wb_right hq₆
    hb₆ (f₆.2.2.1.trans (f₅.2.2.1.trans (f₄.2.2.1.trans (f₃.2.2.1.trans (f₂.2.2.1.trans m₁))))) (by rw [keepPos c₅ c₆ f₆ 2 (by norm_num), keepPos c₄ c₅ f₅ 2 (by norm_num)]; grind) _ hit₆
  obtain ⟨c₈, k₈, p₃, e₈, hk₈, f₈, hb₈, hp₃⟩ := candStep 3 (by norm_num) c₇ e₇.wb_right (hq₆.frame f₇ hBCac)
    hb₇ (f₇.2.2.1.trans (f₆.2.2.1.trans (f₅.2.2.1.trans (f₄.2.2.1.trans (f₃.2.2.1.trans (f₂.2.2.1.trans m₁)))))) (by grind) _ hit₇
  -- 9. the output
  have w₈ := e₈.wb_right
  obtain ⟨c₉, k₉, e₉, hk₉, v₉⟩ : runsEq P W (block [.copyN 120005 120050, .copyN 120006 120051]) c₈ 2 c₉,
    (c₉.nreg 120005 = c₉.nreg 120050 ∧ c₉.nreg 120006 = c₉.nreg 120051 ∧
        keeps c₉ c₈ [120005, 120006]) := by
    exec_block <;> grind
  obtain ⟨o5, o6, r₉⟩ := v₉
  have hbo₉ : bestOf c₉ = bestOf c₈ := by
    unfold bestOf; rw [r₉ 120050 (by decide) (by decide), r₉ 120052 (by decide) (by decide)]
  refine ⟨c₉, _, bD, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉, ?_, by
      exact (FrameB.mono (exec_frameB e₁ (B := fun r => decide (r = 120050))
          (by decide)) fun r hr => by grind).trans ((FrameB.mono f₂ fun r hr => by grind).trans ((FrameB.mono f₃ fun r hr => by grind).trans ((FrameB.mono f₄ fun r hr => by grind).trans ((FrameB.mono f₅ fun r hr => BCa_main hr).trans ((FrameB.mono f₆ fun r hr => BCa_main hr).trans ((FrameB.mono f₇ fun r hr => BCa_main hr).trans ((FrameB.mono f₈ fun r hr => BCa_main hr).trans (FrameB.mono (exec_frameB e₉ (B := fun r => decide (r = 120005) ||
          decide (r = 120006)) (by decide)) (by grind))))))))), hit₂, hbDm, fun k => if k = 0 then p₀ else if k = 1 then p₁ else
    if k = 2 then p₂ else p₃, fun k hk => ?_, ?_, by
      unfold BestOK
      rw [r₉ 120050 (by decide) (by decide), r₉ 120051 (by decide) (by decide),
        r₉ 120052 (by decide) (by decide)]
      exact hb₈, o5, o6⟩
  · omega
  · interval_cases k
    all_goals grind
  grind
