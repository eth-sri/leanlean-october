module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleShA

/-!
# WP-M (E7-B, RAM part 9): the running best hit of the interior shooter

The interior shooter keeps the first hit found so far (`BestI`): the flag `170070` and the
boundary symbolic point of the hit in `170071 …`.  After a shot of the chain shooter at a chain
arc `A` (its answer in `140010 … 140012`), `updI` turns a hit into its boundary symbolic point
(`hsI`) and keeps the nearer of the two hits (one abscissa test in the direction of the ray,
`cmpI`): `updI_exec`, the running best then describes the first hit on the union.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## The programs -/

variable {c c' : Config} {S A Sp : Set Point} {z : Point} {σ t₁ t₂ : ℝ} {sn sb : SymPt}

/-- Take the new hit. -/
def takeI : Stmt :=
  block [.constN 170070 1, .copyN 170071 170130, .copyN 170072 170131, .copyN 170073 170132]

/-- `170141 := 1` iff the new hit (`170130`) is nearer than the best one (`170071`) in the
direction of the ray. -/
def cmpI : Stmt :=
  .ifLtN 170008 170011 (kbit 170071 170130 170071 0 170141)
    (.ifLtN 170011 170008 (kbit 170071 170130 170071 0 170141)
      (kbit 170130 170071 170130 0 170141))

/-- **The update of the running best hit** after a shot. -/
def updI : Stmt :=
  .ifLtN 140010 170011 .skip
    (.ifLtN 170011 140010 .skip
      (hsI ;;
        .ifLtN 170070 170011 takeI
          (cmpI ;; .ifLtN 170012 170141 takeI .skip)))

/-- The registers `updI` writes. -/
def Bupd (r : ℕ) : Bool :=
  decide (170070 ≤ r ∧ r < 170074) || decide (170130 ≤ r ∧ r < 170142) || Bk r

attribute [grind =] Bupd

theorem wr_updI : wr Bupd updI = true := by
  decide

/-! ## The running best hit -/

/-- **The running best hit** describes the first hit of the ray from `z` in direction `σ` on
`S`. -/
def BestI (P : Polygon) (c : Config) (S : Set Point) (z : Point) (σ : ℝ) : Prop :=
  c.nreg 170070 ≤ 1 ∧
    (c.nreg 170070 = 1 → ∃ sb t, c.SymPtIn 170071 sb ∧ BSym P.sheared sb ∧ FirstHit S z σ t ∧
      sb.eval P.sheared = rayPt z σ t) ∧
    (c.nreg 170070 ≠ 1 → NoHit S z σ)

theorem BestI.keep {P : Polygon}
    (h : BestI P c S z σ) (hk : agreesOn r c' c, 170070 ≤ r → r < 170074) :
    BestI P c' S z σ := by
  obtain ⟨h0, h1, h2⟩ := h
  have k0 : c'.nreg 170070 = c.nreg 170070 := by grind
  refine ⟨by omega, fun hf => ?_, by grind⟩
  obtain ⟨sb, t, hs, hb, hfh, hev⟩ := auto h1
  exact ⟨sb, t, auto symPtIn_of_eq, hb, hfh, hev⟩

/-- The empty best: no hit on the empty set. -/
theorem bestI_empty {P : Polygon} (h : c.nreg 170070 = 0) :
    BestI P c ∅ z σ :=
  ⟨by omega, by omega, fun _ t _ hm => hm⟩

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ}

/-- **Taking the new hit.** -/
theorem takeI_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W)
    (hs : c.SymPtIn 170130 sn) :
    runsEq P W takeI c 4 c', c'.nreg 170070 = 1 ∧ c'.SymPtIn 170071 sn ∧
      FrameB (fun r => decide (170070 ≤ r ∧ r < 170074)) c c' := by
  exec_block
  · omega
  refine ⟨rfl, by config_simp, NFLoc.symPtIn_copy hs (by config_simp) (by config_simp)
    (by config_simp), ⟨fun r hr => ?_, fun r _ => rfl, rfl, rfl, rfl⟩⟩
  simp only [decide_eq_false_iff_not] at hr
  simp_nreg_mk

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, e, hk, F, b1, b2⟩ := auto kbit_exec hG hW c hw (op := 0) (dst := 170141) _ _ _
      _ _ hlb hln hlb hsb hsn hsb))

/-- **The comparison of two hits on one ray.** -/
theorem cmpI_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (h11 : c.nreg 170011 = 1) (hsn : c.SymPtIn 170130 sn)
    (hsb : c.SymPtIn 170071 sb) (hln : sn.Lt P.n) (hlb : sb.Lt P.n)
    (hen : sn.eval P.sheared = rayPt z (dirOf (c.nreg 170008)) t₂)
    (heb : sb.eval P.sheared = rayPt z (dirOf (c.nreg 170008)) t₁) :
    runs P W cmpI c 245 c', c'.nreg 170141 ≤ 1 ∧
      (c'.nreg 170141 = 1 ↔ t₂ < t₁) ∧ FrameB (SweepPrim.Bkb 170141) c c' := by
  unfold cmpI
  by_cases h1 : c.nreg 170008 < c.nreg 170011
  · obtain_c_11
    refine ⟨c', _, .ifLtN_true h1 e, by omega, b1, ?_, F⟩
    rw [b2, SignTest, heb, hen, show dirOf (c.nreg 170008) = -1 by grind [dirOf]]; grind
  · by_cases h2 : c.nreg 170011 < c.nreg 170008
    · obtain_c_11
      refine ⟨c', _, .ifLtN_false h1 (.ifLtN_true h2 e), by omega, b1, ?_, F⟩
      rw [b2, SignTest, heb, hen, show dirOf (c.nreg 170008) = -1 by grind [dirOf]]; grind
    · obtain ⟨c', k, e, hk, F, b1, b2⟩ := auto kbit_exec hG hW c hw (op := 0) (dst := 170141) _ _ _
        _ _ hln hlb hln hsn hsb hsn
      refine ⟨c', _, .ifLtN_false h1 (.ifLtN_false h2 e), by omega, b1, ?_, F⟩
      rw [b2, SignTest, heb, hen, show dirOf (c.nreg 170008) = 1 by grind [dirOf]]; grind

/-- **The update of the running best hit** after a shot at a chain arc `A` of the chain `C`
(the shooter's answer in `140010 … 140012`). -/
theorem updI_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv) {cs L S v : ℕ}
    (hR : HRegs P W c cs L S v) {C : Chain} (hC : C.P = P.sheared) (hCs : C.s = cs) (hCm : C.m = L)
    (hCS : C.sideS C.sideBeta = S) (hv : v = (C.s + C.topIdx) % P.sheared.n) {e h : ℕ}
    (he : c.nreg 140011 = e) (hh : c.nreg 140012 = h) (he2 : c.nreg 140010 = 1 → e < 2 * L + 7)
 (hσ : σ = dirOf (c.nreg 170008)) (hAC : A ⊆ C.set)
    (hhit : c.nreg 140010 = 1 → ∃ t, FirstHit A z σ t ∧
      C.model.ProperPos P.sheared P.n ⟨e, h⟩ ∧ C.model.pos P.sheared ⟨e, h⟩ = rayPt z σ t)
    (hno : c.nreg 140010 ≠ 1 → NoHit A z σ) (hB : BestI P c Sp z σ) :
    runs P W updI c 600 c', BestI P c' (Sp ∪ A) z σ ∧ FrameB Bupd c c' := by
  have hW := hR.hW
  have_hQ_2
  have hD : P.sheared.DistinctHeights := (goodShear_epsOf hG.2).2.1
  suffices hX : ∃ c' k, Exec P W updI c c' k ∧ k ≤ 600 ∧ BestI P c' (Sp ∪ A) z σ by
    obtain ⟨c', k, ex, hk, b⟩ := hX
    exact ⟨c', k, ex, hk, b, exec_frameB ex wr_updI⟩
  obtain ⟨hb1, hb2, hb3⟩ := hB
  -- no hit
  have nohit : c.nreg 140010 ≠ 1 → BestI P c (Sp ∪ A) z σ := fun hf => by
    grind [BestI, NoHit, FirstHit]
  unfold updI
  by_cases f1 : c.nreg 140010 < c.nreg 170011
  · refine spec_ifLtN_true f1 (spec_skip hw ⟨by omega, nohit (by rw [hR.r11] at f1; omega)⟩)
  refine spec_ifLtN_false f1 ?_
  by_cases f2 : c.nreg 170011 < c.nreg 140010
  · refine spec_ifLtN_true f2 (spec_skip hw ⟨by omega, nohit (by rw [hR.r11] at f2; omega)⟩)
  refine spec_ifLtN_false f2 ?_
  have hf : c.nreg 140010 = 1 := by rw [hR.r11] at f1 f2; omega
  replace he2 := he2 hf
  obtain ⟨t₂, hA, hp, hpos⟩ := hhit hf
  -- the symbolic point of the hit
  obtain ⟨c₁, k₁, e₁, hk₁, s₁, F₁⟩ := auto hsI_exec c
  have hsym := auto hitSym_ch (show v = (C.s + C.topIdx) % C.P.n by grind) (e := e) (h := h)
  rw [hCs, hCm, show sSV C.sideBeta C.topIdx L = S by grind [sSV, Chain.sideS],
    hC, hQ] at hsym
  have hpC : C.model.ProperPos C.P C.P.n ⟨e, h⟩ := by
    grind
  obtain ⟨hbsym, hev⟩ := auto hitSym_spec C _ hpC _ (by rw [hC, hpos]; exact hAC hA.2.1)
  rw [hsym, hC] at hbsym hev
  rw [hpos] at hev
  set sn := hitSymV P.n cs L S v e h with hsn
  have f₁ := F₁.1
  refine_spec_seq_2
  by_cases g : c₁.nreg 170070 < c₁.nreg 170011
  · -- no best yet: take the new hit
    refine spec_ifLtN_true g ?_
    obtain ⟨c₂, k₂, e₂, hk₂, a70, s₂, -⟩ := auto takeI_exec (P := P) c₁ e₁.wb_right
    grind [NoHit, FirstHit, BestI]
  refine spec_ifLtN_false g ?_
  obtain ⟨sb, t₁, hsb, hbsb, hfh⟩ := auto hb2
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto cmpI_exec c₁ e₁.wb_right hG _ _ s₁ (auto symPtIn_of_eq)
    (by have := hbsym.lt; grind) (by have := hbsb.lt; grind) (z := z) (t₁ := t₁) (t₂ := t₂)
  refine spec_seq ⟨c₂, k₂, e₂, ?_⟩
  have c12 : c₂.nreg 170012 = 0 := by
    rwd [(show ∀ r, 10500 ≤ r → r ≠ 170141 → c₂.nreg r = c₁.nreg r by grind) _ (by norm_num) (by norm_num), f₁]; exact hR.r12
  by_cases g2 : c₂.nreg 170012 < c₂.nreg 170141
  · refine spec_ifLtN_true g2 ?_
    obtain ⟨c₃, k₃, e₃, hk₃, a70, s₃, -⟩ := auto takeI_exec (P := P) c₂ e₂.wb_right _ (symPtIn_of_eq s₁ ((by grind)))
    refine ⟨c₃, k₃, e₃, by omega, by omega, fun _ => ⟨sn, t₂, s₃, hbsym, ?_, hev⟩,
      by omega⟩
    grind [FirstHit]
  · refine spec_ifLtN_false g2 (spec_skip e₂.wb_right ?_)
    grind [FirstHit, BestI.keep, BestI]
