module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSpec2
public import Chazelle.Core.SweepIoCand1E

/-!
# The sweep RAM (WP-D), answers: pieces of the per-query pipeline

* `query_facts`: the class, height and location facts of a query point;
* `convL_val`, `convR_val`: the conversion of a position of the model of `C₁` / `C₂` to the walk
  of `C` with the stage-0 constants;
* `hitParam_le_of_onCB`, `winner_eq`: the winner of a complete accumulator is the first hit;
* `winQ`, `winQ_irs`: the winner converted to the walk of `C` (by its tag and the bits);
* `AEnv.ctxW`, `AEnv.ctxL`, `AEnv.ctxR`: the chain contexts at `sw 2`, `sw 20`, `sw 21`.
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam WalkEmbed
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {i e h A : ℕ} {Q : Polygon} {H : Host} {J : Merge.Junction} {z : Point} {σ τ R₀ : ℝ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem sideChain_cases (J : Merge.Junction) (hi : i ≤ 1) :
    (i = 0 ∧ J.sideChain i = J.left) ∨ (i = 1 ∧ J.sideChain i = J.right) := by
  grind [Merge.Junction.sideChain]

theorem sideChain_P (J : Merge.Junction) (i : ℕ) : (J.sideChain i).P = J.P := by
  unfold Merge.Junction.sideChain; split_ifs <;> rfl

theorem sideChain_radius (J : Merge.Junction) (i : ℕ) :
    (J.sideChain i).radius = J.whole.radius := FuseMath.radius_of_P J (sideChain_P J i)

theorem sideChain_set (J : Merge.Junction) (i : ℕ) : (J.sideChain i).set ⊆ J.whole.set := by
  unfold Merge.Junction.sideChain; split_ifs
  · exact J.left_set_subset
  · exact J.right_set_subset

theorem sideChain_top (J : Merge.Junction) (i : ℕ) : (J.sideChain i).top.2 ≤ J.whole.top.2 := by
  unfold Merge.Junction.sideChain; split_ifs
  · exact J.left_top_le
  · exact J.right_top_le

/-- **The facts of a query point.** -/
theorem query_facts (J : Merge.Junction) {q : ℕ × ℕ × ℕ}
    (hq : QueryOK J Q i q) :
    PosClass (J.sideChain i) Q ⟨q.1, q.2.1⟩ ∧
    |((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩).2| < J.whole.radius ∧
    ((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩).2 ≤ (J.sideChain i).top.2 ∧
    ((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩).2 ≤ J.whole.top.2 ∧
    ((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩ ∈ J.whole.set ∨
      (|((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩).1| = J.whole.radius ∧
        |((J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩).2| < J.whole.radius)) := by
  obtain ⟨he, -, -, h0, h1, htop, hsec⟩ := hq
  have hy := auto query_abs he h0 h1 htop (Sweep.dirOf_cases q.2.2)
  have hR := sideChain_radius J i
  have hcls := posClass_of he h0 h1 hy (Or.inl htop)
  refine ⟨hcls, hR ▸ hy, htop, htop.trans (sideChain_top J i), ?_⟩
  rcases auto posClass_pt with h | ⟨h⟩
  all_goals grind [sideChain_set]

/-- **The conversion of a position of the model of `C₁`** with the stage-0 constants. -/
theorem convL_val {P : Polygon} {c : Config}
    (hst : SweepEv.St0S P c H J) (hP : J.P.Simple)
    (hv : PosClass J.left Q ⟨e, h⟩) :
    convVal (c.nreg (sw 45)) (c.nreg (sw 45 + 1)) (c.nreg (sw 45 + 2)) (c.nreg (sw 45 + 4))
        (c.nreg (sw 33)) (c.nreg (sw 35)) e < J.whole.model.W.n ∧
      J.whole.model.param Q ⟨convVal (c.nreg (sw 45)) (c.nreg (sw 45 + 1))
        (c.nreg (sw 45 + 2)) (c.nreg (sw 45 + 4)) (c.nreg (sw 33)) (c.nreg (sw 35)) e, h⟩ =
        J.left.model.param Q ⟨e, h⟩ ∧
      J.whole.model.pos Q ⟨convVal (c.nreg (sw 45)) (c.nreg (sw 45 + 1))
        (c.nreg (sw 45 + 2)) (c.nreg (sw 45 + 4)) (c.nreg (sw 33)) (c.nreg (sw 35)) e, h⟩ =
        J.left.model.pos Q ⟨e, h⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h45, h33, -, h35, -⟩ := hst
  rw [show c.nreg (sw 45) = 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) by
      grind [cstL], show c.nreg (sw 45 + 1) = 6 + J.left.tpos J.m₁ by
      rwd [show sw 45 + 1 = sw (45 + 1) from rfl, h45]; rfl, show c.nreg (sw 45 + 2) = Sweep.lL1 J by
      rwd [show sw 45 + 2 = sw (45 + 2) from rfl, h45]; rfl, show c.nreg (sw 45 + 4) = J.lδ by
      rwd [show sw 45 + 4 = sw (45 + 4) from rfl, h45]; rfl, show c.nreg (sw 33) = J.left.model.W.n by rw [h33, cm_n], show c.nreg (sw 35) = J.whole.model.W.n by rw [h35, cm_n]]
  exact conv_pos (sideConvL J hP) Q hv

/-- **The conversion of a position of the model of `C₂`** with the stage-0 constants. -/
theorem convR_val {P : Polygon} {c : Config}
    (hst : SweepEv.St0S P c H J) (hP : J.P.Simple)
    (hv : PosClass J.right Q ⟨e, h⟩) :
    convVal (c.nreg (sw 40)) (c.nreg (sw 40 + 1)) (c.nreg (sw 40 + 2)) (c.nreg (sw 40 + 4))
        (c.nreg (sw 34)) (c.nreg (sw 35)) e < J.whole.model.W.n ∧
      J.whole.model.param Q ⟨convVal (c.nreg (sw 40)) (c.nreg (sw 40 + 1))
        (c.nreg (sw 40 + 2)) (c.nreg (sw 40 + 4)) (c.nreg (sw 34)) (c.nreg (sw 35)) e, h⟩ =
        J.right.model.param Q ⟨e, h⟩ ∧
      J.whole.model.pos Q ⟨convVal (c.nreg (sw 40)) (c.nreg (sw 40 + 1))
        (c.nreg (sw 40 + 2)) (c.nreg (sw 40 + 4)) (c.nreg (sw 34)) (c.nreg (sw 35)) e, h⟩ =
        J.right.model.pos Q ⟨e, h⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, -, -, h34, h35, -⟩ := hst
  rw [show c.nreg (sw 40) = 6 + J.whole.tpos J.m₁ by
      grind [cstR], show c.nreg (sw 40 + 1) = 6 + J.right.tpos 0 by
      rwd [show sw 40 + 1 = sw (40 + 1) from rfl, h40]; rfl, show c.nreg (sw 40 + 2) = J.rL1 by
      rwd [show sw 40 + 2 = sw (40 + 2) from rfl, h40]; rfl, show c.nreg (sw 40 + 4) = J.rδ by
      rwd [show sw 40 + 4 = sw (40 + 4) from rfl, h40]; rfl, show c.nreg (sw 34) = J.right.model.W.n by rw [h34, cm_n], show c.nreg (sw 35) = J.whole.model.W.n by rw [h35, cm_n]]
  exact conv_pos (sideConvR J hP) Q hv

/-- A candidate on the chain or the box is not before the first hit. -/
theorem hitParam_le_of_onCB (C : Chain) (hτ : 0 < τ)
    (h : C.OnCB (rayPt z σ τ)) : C.hitParam z σ ≤ τ := by
  refine csInf_le (C.hitSet_bddBelow z σ) ⟨hτ, fun hd => ?_⟩
  obtain ⟨hb, hno⟩ := hd
  rcases_h
  · exact hno (Or.inl h)
  · exact absurd h (ne_of_lt hb.1)
  · exact absurd h (ne_of_lt hb.2)

/-- **The winner of the accumulator is the first hit.** -/
theorem winner_eq {P : Polygon} {Mod : ℕ → Chain}
 {L : Set ℝ} {c : Config} (hacc : AccOK P A Mod R₀ z σ L c)
    (hgood : ∀ τ ∈ L, 0 < τ ∧ J.whole.OnCB (rayPt z σ τ)) (hT : J.whole.hitParam z σ ∈ L) :
    c.nreg A = 1 ∧ c.nreg (A + 3) ≤ 2 ∧
      (Mod (c.nreg (A + 3))).model.ProperPos P.sheared P.n ⟨c.nreg (A + 1), c.nreg (A + 2)⟩ ∧
      c.nreg (A + 1) < (Mod (c.nreg (A + 3))).model.W.n ∧
      (Mod (c.nreg (A + 3))).model.pos P.sheared ⟨c.nreg (A + 1), c.nreg (A + 2)⟩ =
        rayPt z σ (J.whole.hitParam z σ) := by
  obtain ⟨hle, h0, h1⟩ := hacc
  obtain ⟨τ, hτ, hmin, ht, hpp, he, hpos, -⟩ := auto h1
  have e :=
    le_antisymm (hmin _ hT) (auto hitParam_le_of_onCB J.whole)
  grind

/-! ## The winner in the walk of `C` -/

/-- Copy the winner's edge. -/
def cpW : Stmt := .instr (.copyN yE (accA + 1))

/-- **The winner, converted to the walk of `C`** (by its tag and the bits). -/
def winQ : Stmt :=
  .ifLtN (accA + 3) K1
      (.ifLtN bL K1 cpW (convS (sw 45) (sw 33) (accA + 1) yE))
      (.ifLtN (accA + 3) K2
        (.ifLtN bR K1 cpW (convS (sw 40) (sw 34) (accA + 1) yE))
        cpW) ;;
    .instr (.copyN yH (accA + 2))

/-- The converted edge of the winner. -/
def winVal (c : Config) : ℕ :=
  if c.nreg (accA + 3) = 0 ∧ c.nreg bL = 1 then
    convVal (c.nreg (sw 45)) (c.nreg (sw 45 + 1)) (c.nreg (sw 45 + 2)) (c.nreg (sw 45 + 4))
      (c.nreg (sw 33)) (c.nreg (sw 35)) (c.nreg (accA + 1))
  else if c.nreg (accA + 3) = 1 ∧ c.nreg bR = 1 then
    convVal (c.nreg (sw 40)) (c.nreg (sw 40 + 1)) (c.nreg (sw 40 + 2)) (c.nreg (sw 40 + 4))
      (c.nreg (sw 34)) (c.nreg (sw 35)) (c.nreg (accA + 1))
  else c.nreg (accA + 1)

theorem winQ_irs (hI : IInv W c₀ c) (hK : Consts c₀) (hb : c.nreg bL ≤ 1 ∧ c.nreg bR ≤ 1)
    (hl : c.nreg (accA + 3) = 0 → c.nreg bL = 1 → c.nreg (accA + 1) < c.nreg (sw 33) ∧
      c.nreg (sw 45 + 1) < c.nreg (sw 33) ∧ c.nreg (sw 33) ≤ W ∧
      c.nreg (sw 45) < c.nreg (sw 35) ∧ c.nreg (sw 35) ≤ W)
    (hr : c.nreg (accA + 3) = 1 → c.nreg bR = 1 → c.nreg (accA + 1) < c.nreg (sw 34) ∧
      c.nreg (sw 40 + 1) < c.nreg (sw 34) ∧ c.nreg (sw 34) ≤ W ∧
      c.nreg (sw 40) < c.nreg (sw 35) ∧ c.nreg (sw 35) ≤ W) :
    IRS P W c₀ winQ c 30 (fun c' => c'.nreg yE = winVal c ∧ c'.nreg yH = c.nreg (accA + 2) ∧
      keeps c' c [yE, yH, cX, cT, cDd] ∧
      c'.nmem = c.nmem) := by
  have hKc := hK.fix hI
  have k1 := hKc.2.1
  have k2 := hKc.2.2.2.2.2.1
  have hyX : yE ≠ cX ∧ yE ≠ cT ∧ yE ≠ cDd := by grind
  have cp : IRS P W c₀ cpW c 1 (fun c₁ => c₁.nreg yE = c.nreg (accA + 1) ∧
      keeps c₁ c [yE, cX, cT, cDd] ∧ c₁.nmem = c.nmem) := by
    refine (IRS.instr1 (i := .copyN yE (accA + 1)) hI (show IScr yE by grind)).mono le_rfl ?_
    rintro c' rfl
    refine ⟨?_, fun r h1 _ _ _ => ?_, rfl⟩
    · show upd c.nreg yE (c.nreg (accA + 1)) yE = _; grind
    · show upd c.nreg yE (c.nreg (accA + 1)) r = _; grind
  have st1 : IRS P W c₀ (.ifLtN (accA + 3) K1
      (.ifLtN bL K1 cpW (convS (sw 45) (sw 33) (accA + 1) yE))
      (.ifLtN (accA + 3) K2
        (.ifLtN bR K1 cpW (convS (sw 40) (sw 34) (accA + 1) yE))
        cpW)) c 28 (fun c₁ => c₁.nreg yE = winVal c ∧
      keeps c₁ c [yE, cX, cT, cDd] ∧ c₁.nmem = c.nmem) := by
    by_cases t0 : c.nreg (accA + 3) < c.nreg K1
    · refine IRS.mono (IRS.ifT t0 ?_) le_rfl fun _ h => h
      by_cases b0 : c.nreg bL < c.nreg K1
      · refine (IRS.ifT b0 cp).mono (by norm_num) ?_
        grind [winVal]
      · obtain ⟨a1, a2, a3, a4, a5⟩ := auto hl
        refine (IRS.ifF b0 (auto convS_irs (Or.inr rfl) (Or.inl rfl))).mono (by norm_num) ?_
        grind [winVal]
    · refine IRS.mono (IRS.ifF t0 ?_) le_rfl fun _ h => h
      by_cases t1 : c.nreg (accA + 3) < c.nreg K2
      · refine IRS.mono (IRS.ifT t1 ?_) le_rfl fun _ h => h
        by_cases b0 : c.nreg bR < c.nreg K1
        · refine (IRS.ifT b0 cp).mono (by norm_num) ?_
          grind [winVal]
        · obtain ⟨a1, a2, a3, a4, a5⟩ := auto hr
          refine (IRS.ifF b0 (auto convS_irs (Or.inl rfl) (Or.inr rfl))).mono (by norm_num) ?_
          grind [winVal]
      · refine (IRS.ifF t1 cp).mono (by norm_num) ?_
        grind [winVal]
  refine (IRS.seq (K₂ := 1) st1 ?_).mono (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - ⟨h1, h2, h3⟩
  refine (IRS.instr1 (i := .copyN yH (accA + 2)) hI₁ (show IScr yH by grind)).mono le_rfl ?_
  rintro c' rfl
  refine ⟨?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, h3⟩
  · show upd c₁.nreg yH (c₁.nreg (accA + 2)) yE = _
    rwd [upd_other, h1]
  · show upd c₁.nreg yH (c₁.nreg (accA + 2)) yH = _
    grind
  · show upd c₁.nreg yH (c₁.nreg (accA + 2)) r = _
    grind

/-! ## The chain contexts of the answer phase -/
