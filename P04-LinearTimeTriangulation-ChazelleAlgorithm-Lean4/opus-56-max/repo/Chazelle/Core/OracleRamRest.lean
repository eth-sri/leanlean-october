module

public import Chazelle.Auto
public import Chazelle.Core.OracleRamTop

/-!
# Lemma 3.6 (WP-H), RAM part 16: the query after loading, as a trace

`restS_exec`: the execution of the query after loading its constants ends in one of three
recorded situations (`RestTrace`): the ray above the top (answer `0`); a degenerate start along
the chord next to the origin (answer the chord's far end); or the main phase, with the facts of
the scans of `D*` and of the clusters of the candidates at the stopping point.
-/

namespace Chazelle.Core.OracleR

open Machine Programs SignK WalkKey NFLoc OracleQ

@[expose] public section

variable {W NC CS : ℕ}

open Classical in
/-- **The trace of the query after loading.** -/
def RestTrace (P : Polygon) (C : Chain) (V : QV) (N : NF) (z : Point) (m : ℕ → ℕ)
    (c' : Config) : Prop :=
  ((P.sheared.vtx V.tv).2 < (P.sheared.vtx V.hz).2 ∧ c'.nreg 120005 = 0) ∨
  (¬ (P.sheared.vtx V.tv).2 < (P.sheared.vtx V.hz).2 ∧ ∃ t, PartC P C V m t ∧ FoundC V m t ∧
    DegC P C V m t ∧
    (xpClass (farC V m t) = 1 → c'.nreg 120005 = 1 ∧
      c'.nreg 120006 = symIdx (xpSym C V P.n (farC V m t) V.hz)) ∧
    (xpClass (farC V m t) ≠ 1 → c'.nreg 120005 = 0)) ∨
  (¬ (P.sheared.vtx V.tv).2 < (P.sheared.vtx V.hz).2 ∧ ∃ t, PartC P C V m t ∧
    ¬ (FoundC V m t ∧ DegC P C V m t) ∧ ∃ bD,
    Sweep.FirstHitOpt (dstarPts m V C V.nD) z (sgnOf V.σb)
      (bestVal P.sheared V.s V.hz (sgnOf V.σb) z bD) ∧ (∀ cb, bD = some cb → cb < V.m) ∧
    ∃ pk : ℕ → ℕ, (∀ k, k < 4 → pk k < V.A ∧
        LocFacts P C.model N V.hz (posK (mainPos P C V m t bD) k) (pk k)) ∧
      Sweep.FirstHitOpt (dstarPts m V C V.nD ∪ clusPts3 m V C (pk 0) ∪ clusPts3 m V C (pk 1) ∪
          clusPts3 m V C (pk 2) ∪ clusPts3 m V C (pk 3))
        z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z (bestOf c')) ∧
      BestOK P.n V.s V.m c' ∧ c'.nreg 120005 = c'.nreg 120050 ∧ c'.nreg 120006 = c'.nreg 120051)

open Classical in
/-- **The query after loading.** -/
theorem restS_exec (hcov : ArcCoverSpec) {P : Polygon} (hG : P.GoodEnv)
    (hW : 8 * P.n + 32 ≤ W) {C : Chain} {V : QV} {z : Point} (hs : SemOK P C V z) (c : Config)
    (hw : WordsBounded W c) (hq : QConst P V c) (hm : QMem V c.nmem W) (hO : OrdOK c.nmem V W)
    (hCM : ChordMemOK V c.nmem W) (hCT : ChordTabOK V c.nmem W)
    {N : NF} (hL : LocMemOK P V c.nmem W C.model N) (hDL : V.DL + V.nD ≤ W)
    (htv : V.tv < P.n)
    (hNC : ∀ u, u < V.μ → nodeCost c.nmem V u ≤ NC)
    (hCS : ∀ u, u < V.μ → clusSize c.nmem V (lab c.nmem V u) ≤ CS)
    (hmono : ∀ i j, i ≤ j → j < V.K → chPr P C V c.nmem (chAt c.nmem V j) = true →
      chPr P C V c.nmem (chAt c.nmem V i) = true)
    (hvalid : ∀ t, PartC P C V c.nmem t → ¬ (FoundC V c.nmem t ∧ DegC P C V c.nmem t) →
      ∀ bD,
        Sweep.FirstHitOpt (dstarPts c.nmem V C V.nD) z (sgnOf V.σb)
          (bestVal P.sheared V.s V.hz (sgnOf V.σb) z bD) → (∀ cb, bD = some cb → cb < V.m) →
        ∀ k, k < 4 → posK (mainPos P C V c.nmem t bD) k < C.model.W.n ∧
          C.model.ProperPos P.sheared P.n ⟨posK (mainPos P C V c.nmem t bD) k, V.hz + 1⟩) :
    runs P W restS c (715 * V.L + 700 + dstarCost c.nmem V + 4 * candCost V NC CS + 500) c',
      FrameB BRest c c' ∧ RestTrace P C V N z c.nmem c' := by
  have hv := hs.hv
  -- 1. the top test
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, t₁, z₁⟩ := topS_exec hG hW hv htv c hw hq
  have hq₁ := hq.frame f₁ fun r h1 h2 => by
    simp only [Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have g₁ : FrameB BRest c c₁ := auto FrameB.mono
  by_cases hab : (P.sheared.vtx V.tv).2 < (P.sheared.vtx V.hz).2
  · refine ⟨c₁, _, e₁ ;; .ifLtN_false (by rw [t₁.2 hab, hq₁.one]; omega) (.skip e₁.wb_right),
      by omega, g₁, auto Or.inl⟩
  have hd : c₁.nreg 120053 = 0 := by grind
  -- 2. the chord search
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, ht₂, hpre₂, hpost₂⟩ := auto chordSearch_exec hG hW hv htv c₁
    e₁.wb_right
  rw [f₁.2.2.1] at hpre₂ hpost₂
  have hq₂ := hq₁.frame f₂ fun r h1 h2 => by
    simp only [BCS, BP, BX2, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  obtain ⟨t, htd⟩ : ∃ t, c₂.nreg 50105 = t := by grind
  rw [htd] at ht₂ hpre₂ hpost₂
  have hpart : PartC P C V c.nmem t := ⟨ht₂, hpre₂, hpost₂⟩
  -- 3. the chord next to the origin
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, b₃, fd₃, nf₃⟩ := auto chordPost_exec hG hW hv htv c₂
    e₂.wb_right
  rw [htd, f₂.2.2.1.trans f₁.2.2.1] at fd₃ nf₃
  have hq₃ := hq₂.frame f₃ fun r h1 h2 => by
    simp only [BCP, BX2, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, nd₄, d₄⟩ := auto degS_exec hW hv c₃ e₃.wb_right hq₃ (deg := DegC P C V c.nmem t) (far := farC V c.nmem t)
  have hq₄ := hq₃.frame f₄ fun r h1 h2 => by
    simp only [BDg, BX, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have m₄ := f₄.2.2.1.trans (f₃.2.2.1.trans (f₂.2.2.1.trans f₁.2.2.1))
  have x53 : c₃.nreg 120053 = 0 := by
    rw [auto f₃.1, f₂.1 _ (by decide)]; omega
  have g₂ : FrameB BRest c₁ c₂ := auto FrameB.mono
  have g₃ : FrameB BRest c₂ c₃ := auto FrameB.mono
  have g₄ : FrameB BRest c₃ c₄ := auto FrameB.mono
  by_cases hdg : FoundC V c.nmem t ∧ DegC P C V c.nmem t
  · obtain ⟨h53, -⟩ := d₄ hdg
    refine ⟨c₄, _, e₁ ;; .ifLtN_true (by rw [hd, hq₁.one]; omega) (e₂ ;; e₃ ;; e₄ ;;
      .ifLtN_false (by rw [h53, hq₄.one]; omega) (.skip e₄.wb_right)), by omega,
      g₁.trans (g₂.trans (g₃.trans g₄)), auto Or.inr⟩
  -- 5. the main phase
  have x140 : c₄.nreg 120140 = c₃.nreg 120140 := nd₄ hdg _
  have x141 : c₄.nreg 120141 = c₃.nreg 120141 := nd₄ hdg _
  obtain ⟨c₅, k₅, bD, e₅, hk₅, f₅, hD₅, hbD₅, pk, hloc₅, hit₅, hb₅, o5, o6⟩ :=
    auto mainS_exec hcov hG hW hs c₄ e₄.wb_right hq₄ _
      _ (by rw [m₄]; omega) hDL htv (NC := NC) (CS := CS)
      _ _
      _ (by
        intro bD hbD hbm k hk
        rw [m₄] at hbD
        have := hvalid t hpart hdg bD hbD hbm k hk
        rwa [auto selOf_congr
          (f' := FoundC V c.nmem t) (w' := nearC V c.nmem t) (cb' := CBof P C V bD (nearC V c.nmem t))
          _ ((by grind))])
  rw [m₄] at hD₅ hit₅ hk₅
  rw [show selOf C V bD (c₄.nreg 120140 = 1) (c₄.nreg 120141) (CBof P C V bD (c₄.nreg 120141)) =
      selOf C V bD (FoundC V c.nmem t) (nearC V c.nmem t) (CBof P C V bD (nearC V c.nmem t)) from auto selOf_congr] at hloc₅
  refine ⟨c₅, _, e₁ ;; .ifLtN_true (by rw [hd, hq₁.one]; omega) (e₂ ;; e₃ ;; e₄ ;;
    .ifLtN_true (by rw [show c₄.nreg 120053 = 0 by grind, hq₄.one]; omega) e₅), by omega,
    g₁.trans (g₂.trans (g₃.trans (g₄.trans (auto FrameB.mono)))),
    Or.inr (Or.inr ⟨hab, t, hpart, hdg, bD, hD₅, hbD₅, pk, fun k hk => ?_, hit₅, hb₅, o5, o6⟩)⟩
  grind [mainPos]
