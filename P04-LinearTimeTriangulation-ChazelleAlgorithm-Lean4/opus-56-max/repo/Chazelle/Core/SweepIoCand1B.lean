module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoCand1P

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, the branches

From the state `Mid` after the local hit in the model of `C₂`, the branches of the classes to the
output (`CandOut`, `CandFr`):

* `boxB_irs`: box wall (the local hit at the box twin in the model of `C₁` if `bL = 1`);
* `bruteB_irs`: brute force (`callSym` and `bruteS` if `bL = 1`), from `BruteBody`;
* `tab_irs`: a regular endpoint query, from `TabBody` (`TabStepSpec`);
* `shr_irs`: the shared vertex, from `ShrBody` (`ShrStepSpec`).
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam WalkEmbed
open Chazelle.Visibility (rayPt)

@[expose] public section

namespace Cand1

/-! ## The bodies of the contracts of the parts -/

variable {l r κB κT κS : ℕ} {bruteS shrB : Stmt → Stmt}

/-- The body of `BruteSpec`. -/
def BruteBody (bruteS : Stmt → Stmt) (κB : ℕ) : Prop :=
  ∀ (sh : Stmt) (Bs : Finset ℕ) (F : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop), ShooterOK sh Bs F X Ok → Bs ⊆ oracleBands → X.CapLocal →
    ∀ (P : Polygon) (W : ℕ) (c₀ c : Config) (J : Merge.Junction) (H : Host) (N₁ N₂ : NF)
      (E : ℕ) (L : Set ℝ) (s : SymPt) (z : Point),
      AEnv P W X Ok J H N₁ N₂ E c₀ → IInv W c₀ c →
      c.SymPtIn sO s → s.Lt P.n → s.eval P.sheared = z → z ∉ J.left.set →
      |z.1| < J.whole.radius → |z.2| < J.whole.radius → z.2 ≤ J.left.top.2 → c.nreg bL = 1 →
      AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z (dirOf (c.nreg qD)) L c →
      c.nreg ALLOC + κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) ≤ W →
      IRS P W c₀ (bruteS sh) c (κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1))
        fun c' =>
          (∃ L', AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z
              (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
            (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.left.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
            (J.left.FreeAt z (dirOf (c.nreg qD)) →
              J.left.hitParam z (dirOf (c.nreg qD)) ∈ L')) ∧
          PartFr c c'

theorem bruteBody_of (h : BruteSpec) : ∃ bruteS κB, BruteBody bruteS κB := h

/-- The body of `TabStepSpec`. -/
def TabBody (tabB : Stmt) (κT : ℕ) : Prop :=
  TabStepOn tabB κT

theorem tabBody_of (h : TabStepSpec) : ∃ tabB κT, TabBody tabB κT := h

/-- The body of `ShrStepSpec`. -/
def ShrBody (shrB : Stmt → Stmt) (κS : ℕ) : Prop :=
  ShrStepOn shrB κS

theorem shrBody_of (h : ShrStepSpec) : ∃ shrB κS, ShrBody shrB κS := h

/-! ## The branches -/

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c c₂ : Config} {J : Merge.Junction} {H : Host} {N₁ N₂ : NF}
  {E : ℕ} {z : Point} {L : Set ℝ}

section
variable (hq : QState P J 1 z c) (hK : Consts c₂) (fr : CandFr c c₂)
include hq hK fr

/-- `bL = 1` from the run-time test. -/
theorem bL_one
    (hb : c₂.nreg K0 < c₂.nreg bL) : c.nreg bL = 1 := by
  have := hq.hbL.1; rw [hK.1, candFr_bL fr] at hb; omega

theorem bL_zero
    (hb : ¬ c₂.nreg K0 < c₂.nreg bL) : ¬ z.2 ≤ J.left.top.2 := fun h => by
  have := (hq.hbL.2).2 h; rw [hK.1, candFr_bL fr] at hb; omega

end

theorem modB_left (h : l = 1) : J.ModB l r 0 = J.left := by simp [Merge.Junction.ModB, h]

set_option hygiene false

local macro "have_fr" : tactic => `(tactic| (
    have fr := hM.2.2.2
    have eE := candFr_qE fr
    have eH := candFr_qH fr
    have hK := hA.hK.fix hI₂
    refine IRS.ite (fun hb => ?_) fun hb => ?_))

/-- **The box class.** -/
theorem boxB_irs (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)
    (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hq : QState P J 1 z c) (hI₂ : IInv W c₀ c₂)
    (hM : Mid P J z c c₂ L) (hbox : c.nreg qE = 1 ∨ c.nreg qE = 3)
    (hroom : c₂.nreg ALLOC + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (boxB sh) c₂ (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) + 2)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos, hqE, hpp, habs, hz₂, -, hgeo, hσ⟩ := q1_facts hq
  have_fr
  · have hb1 := auto bL_one
    have h₁ := (hq.hbL.2).1 hb1
    obtain ⟨hgL⟩ := auto lhGeo_boxL hbox hgeo
    have h := auto lhsL_irs (e := qE) hsh hBs hXl hA _ hI₂ (R₀ := J.whole.radius) (z := z)
      (by rw [eE, cm_n]; omega)
      (by grind [Core.Model.ProperPos])
      _
      (by grind [Merge.Junction.right, Merge.Junction.left, Chain.radius])
      _
      (by rw [candFr_qD fr]; exact hM.1) _ (modB_left hb1) rfl
    refine h.mono le_rfl ?_
    rintro c' ⟨⟨L', a', s', g', geo'⟩, fr', hA', hm'⟩
    rw [candFr_qD fr] at a' g' geo'
    rw [eE, eH] at geo'
    exact auto fin1 hq (mid_step hM a' s'
        (fun τ hτ => (g' τ hτ).imp_right fun h => ⟨h.1, onCB_of_left J h.2⟩)
        (auto candFr_lhw))
  · have hb0 := bL_zero hq hK fr hb
    exact IRS.skip hI₂ (auto fin1)

/-- **The brute-force class.** -/
theorem bruteB_irs (hBr : BruteBody bruteS κB)
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)
    (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hq : QState P J 1 z c) (hI₂ : IInv W c₀ c₂)
    (hM : Mid P J z c c₂ L) (hnb : ¬ (c.nreg qE = 1 ∨ c.nreg qE = 3)) (hns : z ≠ J.shared)
    (hroom : c₂.nreg ALLOC + (16707 + κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1)) ≤ W) :
    IRS P W c₀ (bruteB bruteS sh) c₂
      (16707 + κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) + 2)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos, hqE, hpp, habs, -, hpc, -⟩ := q1_facts hq
  obtain ⟨hzC, -, hcls⟩ := tour_set J.right P.sheared hpc hnb hpp.1 hpp.2.1
  rw [hzpos] at hzC
  have_fr
  · have hb1 := auto bL_one
    have h₁ := (hq.hbL.2).1 hb1
    refine IRS.seq (auto callSym_irs (re := qE) (rh := qH) (o := sw 3230) hI₂
        (AEnv.ctxR hA hI₂)) ?_
    rintro c₃ hI₃ hA₃ hA₃' ⟨sp, hsp, hlt, hev, hfr3, hal3, hm3⟩
    have fr3 := candFr_regs (S := fun r => sw 3230 ≤ r ∧ r ≤ sw 3233)
      (by grind)
      (by grind) hal3 hm3
    have fr3' := candFr_trans fr fr3
    have eD3 := candFr_qD fr3'
    have eL3 := candFr_bL fr3'
    have eR3 := candFr_bR fr3'
    rw [eE, eH, hzpos] at hev
    have hab := abs_lt_whole hzC
    have h := auto hBr sh Bs F X Ok hsh hBs hXl P W c₀ c₃ J H N₁ N₂ E L sp z hA hI₃
      _ hlt hev (not_mem_left hA.hP hzC hns)
      hab.1 hab.2 h₁ _ (by
        rw [eD3, eL3, eR3]
        exact hM.1.transport fun j hj => by
          rw [auto hfr3 _ (not_oracle_sw (by grind) (by grind))])
    refine h.mono le_rfl ?_
    rintro c' ⟨⟨L', a', s', g', geo'⟩, pf⟩
    rw [eD3, eL3, eR3] at a'
    rw [eD3] at g' geo'
    exact fin1 hq (mid_step hM a' s'
        (fun τ hτ => (g' τ hτ).imp_right fun h => ⟨h.1, onCB_of_left J h.2⟩)
        (candFr_trans fr3 (candFr_part pf))) fun _ => geo' (freeAt_left_of J h₁ hq.hfree)
  · have hb0 := bL_zero hq hK fr hb
    exact IRS.skip hI₂ (auto fin1)

/-- **A regular endpoint query**: the table step. -/
theorem tab_irs {tabB : Stmt} (hT : TabBody tabB κT)
    (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hq : QState P J 1 z c) (hI₂ : IInv W c₀ c₂)
    (hM : Mid P J z c c₂ L) (hnb : ¬ (c.nreg qE = 1 ∨ c.nreg qE = 3))
    (hj : c.nreg qJ < 2 * N₂.nChords)
    (hend : (c.nreg qE, c.nreg qH, c.nreg qD) = (sweepEndQ N₂.chords).getD (c.nreg qJ) (0, 0, 0))
    (hns : z ≠ J.shared) (hnt : z ≠ J.right.top) (hroom : c₂.nreg ALLOC + κT ≤ W) :
    IRS P W c₀ tabB c₂ κT (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos, -, hpp, -, -, hpc, -⟩ := q1_facts hq
  obtain ⟨hzC, -⟩ := tour_set J.right P.sheared hpc hnb hpp.1 hpp.2.1
  rw [hzpos] at hzC
  obtain ⟨ho, hd⟩ := endQ_facts hA.hNF₂ hj hend
  rw [hzpos] at ho
  have fr := hM.2.2.2
  have eJ := candFr_qJ fr
  have eD := candFr_qD fr
  refine (auto hT P W X Ok J H N₁ N₂ E c₀ c₂ L z hA hI₂ _
      _ _ hzC hns hnt
      (by rw [eD, candFr_bL fr, candFr_bR fr]; exact hM.1)).mono le_rfl ?_
  rintro c' ⟨⟨L', a', s', g', hh⟩, fr'⟩
  rw [eD, candFr_bL fr, candFr_bR fr] at a'
  rw [eD] at g' hh
  exact fin2 (auto mid_step) hh

/-- **The shared vertex.** -/
theorem shr_irs (hS : ShrBody shrB κS)
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)
    (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hq : QState P J 1 z c) (hI₂ : IInv W c₀ c₂)
    (hM : Mid P J z c c₂ L) (hzs : z = J.shared)
    (hroom : c₂.nreg ALLOC +
      (κS + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) ≤ W) :
    IRS P W c₀ (shrB sh) c₂ (κS + lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)))
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos⟩ := q1_facts hq
  subst hzs
  have fr := hM.2.2.2
  have eH := candFr_qH fr
  have eD := candFr_qD fr
  have eL := candFr_bL fr
  have hb1 := (hq.hbL.2).2 (J.left.snd_le_top_of_mem_set J.shared_mem_left)
  have h := auto hS sh Bs F X Ok hsh hBs hXl P W c₀ c₂ J H N₁ N₂ E L hA hI₂
    _ _ _
    (by rw [eD]; exact hq.hfree) _ (by rw [eD, eL, candFr_bR fr]; exact hM.1)
  refine h.mono le_rfl ?_
  rintro c' ⟨⟨L', a', s', g', hh⟩, fr'⟩
  rw [eD, eL, candFr_bR fr] at a'
  rw [eD] at g' hh
  exact fin1 hq (mid_step hM a' s'
      (fun τ hτ => (g' τ hτ).imp_right fun h => ⟨h.1, onCB_of_left J h.2⟩) fr') fun _ => hh
