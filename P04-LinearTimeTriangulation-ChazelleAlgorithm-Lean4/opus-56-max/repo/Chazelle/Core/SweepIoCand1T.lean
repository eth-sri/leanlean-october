module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoCand1B

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, tour positions

The classification of a tour position (`tourB`): the copies and constants (`prepL`), the
normalised height code (`normS`), the top edge (`midB`), then the decision tree `genT` / `zeroT`
/ `topT` among the shared vertex, a regular endpoint query and a brute-force query.
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

namespace Cand1

variable {a b K K' : ℕ} {t e : Stmt} {Q : Config → Prop}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c c₂ : Config} {J : Merge.Junction} {H : Host} {N₁ N₂ : NF}
  {E : ℕ} {z : Point} {L : Set ℝ}

theorem irs_ifEq' (hK : K + 4 ≤ K')
    (ht : c.nreg a = c.nreg b → IRS P W c₀ t c K Q)
    (he : c.nreg a ≠ c.nreg b → IRS P W c₀ e c K Q) :
    IRS P W c₀ (ifEq a b t e) c K' Q :=
  auto (irs_ifEq ht he).mono

theorem irs_ite' (hK : K + 2 ≤ K')
    (ht : c.nreg a < c.nreg b → IRS P W c₀ t c K Q)
    (he : ¬ c.nreg a < c.nreg b → IRS P W c₀ e c K Q) :
    IRS P W c₀ (.ifLtN a b t e) c K' Q :=
  auto (IRS.ite ht he).mono

/-- `Mid` survives a step writing only `sw 4800 … 4999` (and the oracle bands). -/
theorem mid_keep {c₃ : Config} (hM : Mid P J z c c₂ L)
    (h : agreesOn r c₃ c₂, bandOf r ∉ oracleBands → (r < sw 4800 ∨ sw 4999 < r) → r ≠ ALLOC)
    (ha : c₂.nreg ALLOC ≤ c₃.nreg ALLOC) (hm : sameBelow (c₂.nreg ALLOC) c₃.nmem c₂.nmem) :
    Mid P J z c c₃ L := by
  refine mid_step hM (hM.1.transport fun j hj => auto h _
    (not_oracle_sw (by grind) (by grind))) subset_rfl
    (by grind) ?_
  grind [CandFr]

/-- The budget of the decision tree (the leaves). -/
def kD (κT κS LK KB : ℕ) : ℕ := 16749 + κT + κS + LK + KB

attribute [grind =] kD

section Tree

variable {tabB : Stmt} {shrB bruteS : Stmt → Stmt} {κT κS κB KB : ℕ}

/-- The common hypotheses of the decision tree at the state `c₂`. -/
structure TreeH (P : Polygon) (W : ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop)
    (J : Merge.Junction) (H : Host) (N₁ N₂ : NF) (E : ℕ) (c₀ c c₂ : Config) (z : Point)
    (L : Set ℝ) (F : ℕ → ℕ) (κB KB : ℕ) : Prop where
  hA : AEnv P W X Ok J H N₁ N₂ E c₀
  hq : QState P J 1 z c
  hend : c.nreg qJ < 2 * N₂.nChords →
    (c.nreg qE, c.nreg qH, c.nreg qD) = (sweepEndQ N₂.chords).getD (c.nreg qJ) (0, 0, 0)
  hKB : BruteQ J N₂ (c.nreg qJ) z →
    κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) ≤ KB
  hI₂ : IInv W c₀ c₂
  hM : Mid P J z c c₂ L
  hnb : ¬ (c.nreg qE = 1 ∨ c.nreg qE = 3)
  vE : c₂.nreg qE = c.nreg qE
  vy : c₂.nreg y34 = 2 * J.m₂ + 6
  vk : c₂.nreg k2 = N₂.nChords
  vj : c₂.nreg jx = c.nreg qJ - N₂.nChords
  vt : c₂.nreg tgt = 6 + midT J.right
  v41 : c₂.nreg (sw 41) = cstR J 1
  hK : Consts c₂

variable (hT : TabBody tabB κT) (hS : ShrBody shrB κS) (hBr : BruteBody bruteS κB)
  (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)

section
variable (h : TreeH P W X Ok J H N₁ N₂ E c₀ c c₂ z L F κB KB)
include h

/-- The position facts of a tour query. -/
theorem tree_pos :
    J.right.model.pos P.sheared ⟨c.nreg qE, c.nreg qH⟩ = z ∧
      c.nreg qE < J.right.model.W.n ∧
      0 ≤ J.right.model.param P.sheared ⟨c.nreg qE, c.nreg qH⟩ ∧
      J.right.model.param P.sheared ⟨c.nreg qE, c.nreg qH⟩ < 1 := by
  obtain ⟨hzpos, hqE, hpp, -⟩ := q1_facts h.hq
  exact ⟨hzpos, hqE, hpp.1, hpp.2.1⟩

include hT in
theorem leaf_tab
    (hj : c.nreg qJ < 2 * N₂.nChords) (hns : z ≠ J.shared) (hnt : z ≠ J.right.top)
    (hroom : c₂.nreg ALLOC + kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB ≤ W) :
    IRS P W c₀ tabB c₂ (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') :=
  auto (auto tab_irs hT h.hA h.hq h.hI₂ h.hM h.hnb hj (h.hend hj)).mono

include hS hsh hBs hXl in
theorem leaf_shr (hzs : z = J.shared)
    (hroom : c₂.nreg ALLOC + kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB ≤ W) :
    IRS P W c₀ (shrB sh) c₂
      (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') :=
  auto (auto shr_irs hS hsh hBs hXl h.hA h.hq h.hI₂ h.hM).mono

include hBr hsh hBs hXl in
theorem leaf_brute
    (hbq : BruteQ J N₂ (c.nreg qJ) z) (hns : z ≠ J.shared)
    (hroom : c₂.nreg ALLOC + kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB ≤ W) :
    IRS P W c₀ (bruteB bruteS sh) c₂
      (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  have hk := h.hKB hbq
  exact auto (auto bruteB_irs hBr hsh hBs hXl h.hA h.hq h.hI₂ h.hM h.hnb).mono

end

set_option hygiene false

local macro "set_KK" : tactic => `(tactic| (
    set KK := kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB with hKK))

section
variable (h : TreeH P W X Ok J H N₁ N₂ E c₀ c c₂ z L F κB KB)
include h

include hT hBr hsh hBs hXl in
/-- **A vertex position other than the shared vertex.** -/
theorem topT_irs (hns : z ≠ J.shared)
    (h0 : J.right.model.param P.sheared ⟨c.nreg qE, c.nreg qH⟩ = 0)
    (hroom : c₂.nreg ALLOC + kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB ≤ W) :
    IRS P W c₀ (topT tabB bruteS sh) c₂
      (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB + 14)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos, hx, hp0, hp1⟩ := tree_pos h
  have htop := top_iffR h.hA.hP P.sheared hx hp0 hp1
  rw [hzpos] at htop
  set_KK
  refine irs_ite' (K := KK + 12) (by omega) (fun hj => ?_) fun hj => ?_
  · rw [h.vj, h.vk] at hj
    refine irs_ifEq' (K := KK + 8) (by omega) (fun e => ?_) fun e => ?_
    · rw [h.vE, h.hK.2.2.1] at e
      exact auto (leaf_brute hBr hsh hBs hXl h (auto Or.inr) hns hroom).mono
    · refine irs_ifEq' (K := KK + 4) (by omega) (fun e' => ?_) fun e' => ?_
      · rw [h.vE, h.vy] at e'
        exact auto (leaf_brute hBr hsh hBs hXl h (auto Or.inr)
          hns hroom).mono
      · refine irs_ifEq' le_rfl (fun e'' => ?_) fun e'' => ?_
        · rw [h.vE, h.vt] at e''
          exact leaf_brute hBr hsh hBs hXl h (auto Or.inr) hns
            hroom
        · rw [h.vE, h.hK.2.2.1] at e
          rw [h.vE, h.vy] at e'
          rw [h.vE, h.vt] at e''
          exact auto leaf_tab
  · rw [h.vj, h.vk] at hj
    exact auto (leaf_brute hBr hsh hBs hXl h (auto Or.inl) hns hroom).mono

include hT hS hBr hsh hBs hXl in
/-- **The decision tree** of a tour position. -/
theorem dec_irs
    (vH : c₂.nreg tH = nhgt J.right.model P.sheared ⟨c.nreg qE, c.nreg qH⟩)
    (hroom : c₂.nreg ALLOC + kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB ≤ W) :
    IRS P W c₀ (.ifLtN K0 tH (genT tabB bruteS sh) (zeroT tabB shrB bruteS sh)) c₂
      (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB + 28)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos, hx, hp0, hp1⟩ := tree_pos h
  have hsh' := shared_iffR h.hA.hP P.sheared hx hp0 hp1
  rw [hzpos] at hsh'
  set_KK
  have hz0 := nhgt_eq_zero_iff J.right.model P.sheared ⟨c.nreg qE, c.nreg qH⟩
  refine irs_ite' (K := KK + 26) (by omega) (fun hp => ?_) fun hp => ?_
  · -- parameter positive
    have hne : J.right.model.param P.sheared ⟨c.nreg qE, c.nreg qH⟩ ≠ 0 :=
      by grind
    refine irs_ite' (K := KK) (by omega) (fun hj => ?_) fun hj => ?_
    · rw [h.vj, h.vk] at hj
      exact auto leaf_tab hT h _ _ fun e => by
          have := auto (top_iffR h.hA.hP P.sheared hx hp0 hp1).1
          grind
    · rw [h.vj, h.vk] at hj
      exact auto leaf_brute hBr hsh hBs hXl h (auto Or.inl)
  · -- parameter zero
    rw [h.hK.1, vH] at hp
    refine irs_ifEq' (K := KK + 22) (by omega) (fun e => ?_) fun e => ?_
    · rw [h.vE, h.v41] at e
      exact auto (auto leaf_shr).mono
    · rw [h.vE, h.v41] at e
      refine irs_ifEq' (K := KK + 18) (by omega) (fun e' => ?_) fun e' => ?_
      · rw [h.vE, h.vy] at e'
        refine irs_ifEq' (K := KK + 14) (by omega) (fun e'' => ?_) fun e'' => ?_
        · rw [h.v41, h.hK.2.2.1] at e''
          exact auto (auto leaf_shr).mono
        · rw [h.v41, h.hK.2.2.1] at e''
          exact auto topT_irs
      · rw [h.vE, h.vy] at e'
        exact auto (auto topT_irs).mono
