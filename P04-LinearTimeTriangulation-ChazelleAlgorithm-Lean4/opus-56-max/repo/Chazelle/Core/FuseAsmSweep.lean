module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmSideQ
public import Chazelle.Core.SweepSpecH

/-!
# WP-F fusion assembly, part 23: the two sweeps

* `SwPre`, `SwPost`, `SwCost`: the contract of `SweepSpec` (`sweep_meets`).
* `FPre`: the facts of the fusion's precondition beyond `FCtx` (tops, oracle models, degree
  and weight bounds, the oracle context), kept by the driver (`FPre.keep`).
* `swStage i S Lr RB`: the sweep arguments from the fusion registers (side `i`, query base in
  `S`, count in `Lr`, saved in `Lr + 24 + 2 i`), the sweep, and the result base saved in `RB`
  (`swStage_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {X : MemCtx} {P : Polygon} {g k E E' bl br bw W i S Lr k₁ k₂ A RB : ℕ} {B : Finset ℕ}
  {c c' c₁ c₂ : Config} {Ok : Polygon → Model → Prop} {J : Merge.Junction} {N₁ N₂ : NF}
  {m κs F : ℕ → ℕ}

/-- The precondition of the sweep. -/
def SwPre (X : MemCtx) (Ok : Polygon → Model → Prop) (P : Polygon) (W : ℕ) (c : Config) : Prop :=
  P.GoodEnv ∧ hostWords P.n ≤ W ∧
    X.holds P c.nmem (rd c bSweep 10) (c.nreg ALLOC) ∧
    rd c bSweep 5 ≤ X.cap P c.nmem (rd c bSweep 10) ∧ rd c bSweep 7 ≤ 1 ∧
    JunctionWF P (c.nreg ALLOC) c.nmem (rd c bSweep 0) (rd c bSweep 1) (rd c bSweep 2) ∧
    ∃ H J N₁ N₂ L, JunctionAt c.nmem (rd c bSweep 0) (rd c bSweep 1) (rd c bSweep 2)
        P.sheared H J ∧
      J.P.Simple ∧
      Ok P J.left.model ∧ Ok P J.right.model ∧
      NFWithin c.nmem (rd c bSweep 3) (c.nreg ALLOC) N₁ ∧
      NFWithin c.nmem (rd c bSweep 4) (c.nreg ALLOC) N₂ ∧
      J.left.model.IsNF P.sheared N₁ ∧ J.right.model.IsNF P.sheared N₂ ∧
      J.left.model.DegLe (N₁.F J.left.model P.sheared) (rd c bSweep 6) ∧
      J.right.model.DegLe (N₂.F J.right.model P.sheared) (rd c bSweep 6) ∧
      J.left.model.Semigranular (N₁.F J.left.model P.sheared) (rd c bSweep 5) ∧
      J.right.model.Semigranular (N₂.F J.right.model P.sheared) (rd c bSweep 5) ∧
      rd c bSweep 9 = L.length ∧ rd c bSweep 8 + 3 * L.length ≤ c.nreg ALLOC ∧
      ChordListAt c.nmem (rd c bSweep 8) L ∧
      (∀ q ∈ L, QueryOK J P.sheared (rd c bSweep 7) q) ∧
      (rd c bSweep 7 = 1 → ∃ L₁, L = sweepEndQ N₂.chords ++ L₁ ∧
        L₁.length ≤ 3) ∧
      ∀ q ∈ L, ((J.sideChain (rd c bSweep 7)).model.pos P.sheared ⟨q.1, q.2.1⟩).2 =
        (P.sheared.vtx (q.2.1 - 1)).2

/-- The postcondition of the sweep. -/
def SwPost (P : Polygon) (c c' : Config) : Prop :=
  ∀ H J L,
    JunctionAt c.nmem (rd c bSweep 0) (rd c bSweep 1) (rd c bSweep 2) P.sheared H J →
    rd c bSweep 9 = L.length → ChordListAt c.nmem (rd c bSweep 8) L →
    ∃ R, c.nreg ALLOC ≤ rd c' bSweep 11 ∧
      rd c' bSweep 11 + 4 * L.length ≤ c'.nreg ALLOC ∧ R.length = L.length ∧
      ResultListAt c'.nmem (rd c' bSweep 11) R ∧
      ∀ j, j < L.length →
        SeesInWhole J P.sheared (rd c bSweep 7) (L.getD j (0, 0, 0)) (R.getD j (0, 0, 0, 0))

/-- The cost of the sweep. -/
def SwCost (κ : ℕ → ℕ) (F : ℕ → ℕ) (_ : Polygon) (c : Config) : ℕ :=
  κ (rd c bSweep 6) * (c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + rd c bSweep 9 + 1) *
    (F (rd c bSweep 5) +
      Nat.clog 2 (c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + rd c bSweep 9 + 1) + 1)

theorem sweep_meets (hS : SweepSpecH) : ∃ (mk : Stmt → Stmt) (κ : ℕ → ℕ),
    ∀ sh Bs F X Ok,
      X.CapLocal → Bs ⊆ oracleBands → ShooterOK sh Bs F X Ok →
      Meets (mk sh) (sweepBands ∪ oracleBands) (SwPre X Ok) SwPost (SwCost κ F) := hS

theorem holds_frameF
    (hX : X.holds P c.nmem g (c.nreg ALLOC)) (hf : Frame B c c' k) :
    X.holds P c'.nmem g (c'.nreg ALLOC) :=
  X.mono _ _ _ _ _ hf.2.2.2.2.2.1 (auto X.local_ _ _ _ _ _ _ hX)

theorem cap_frameF (hloc : X.CapLocal)
 (hX : X.holds P c.nmem g (c.nreg ALLOC)) (hf : Frame B c c' k) :
    X.cap P c'.nmem g = X.cap P c.nmem g :=
  auto hloc P c.nmem c'.nmem g _ _ hX

/-- The facts of the fusion's precondition beyond `FCtx`. -/
structure FPre (P : Polygon) (X : MemCtx) (Ok : Polygon → Model → Prop) (J : Merge.Junction)
    (N₁ N₂ : NF) (c : Config) : Prop where
  okL : Ok P J.left.model
  okR : Ok P J.right.model
  okW : Ok P J.whole.model
  degL : J.left.model.DegLe (N₁.F J.left.model P.sheared) (c.nreg 70006)
  degR : J.right.model.DegLe (N₂.F J.right.model P.sheared) (c.nreg 70006)
  sgL : J.left.model.Semigranular (N₁.F J.left.model P.sheared) (c.nreg 70005)
  sgR : J.right.model.Semigranular (N₂.F J.right.model P.sheared) (c.nreg 70005)
  holds : X.holds P c.nmem (c.nreg 70008) (c.nreg ALLOC)
  cap : c.nreg 70005 ≤ X.cap P c.nmem (c.nreg 70008)

theorem FPre.keep
    (h : FPre P X Ok J N₁ N₂ c) (hloc : X.CapLocal)
    (hr : agreesOn r c' c, 70005 ≤ r → r < 70009)
    (hf : Frame B c c' k) : FPre P X Ok J N₁ N₂ c' := by
  obtain ⟨o1, o2, o3, d1⟩ := h
  have e5 := auto hr 70005
  have e6 := auto hr 70006
  have e8 := auto hr 70008
  refine ⟨o1, o2, o3, by grind, by grind, by grind,
    by grind, by grind [holds_frameF], ?_⟩
  grind [cap_frameF]

theorem junctionWF_mono
    (h : JunctionWF P E m bl br bw) (hE : E ≤ E') : JunctionWF P E' m bl br bw :=
  ⟨h.1.mono hE, h.2.1.mono hE, h.2.2.1.mono hE, h.2.2.2⟩

/-- The sweep arguments. -/
def swSet (i S Lr : ℕ) : Stmt := block [.copyN 240000 70000, .copyN 240001 70001,
  .copyN 240002 70002, .copyN 240003 70003, .copyN 240004 70004, .copyN 240005 70005,
  .copyN 240006 70006, .constN 240007 i, .copyN 240008 S, .copyN 240009 Lr,
  .copyN 240010 70008, .copyN (Lr + 24 + 2 * i) Lr]

/-- **One sweep stage.** -/
def swStage (mk : Stmt) (i S Lr RB : ℕ) : Stmt :=
  swSet i S Lr ;; mk ;; block [.copyN RB 240011]

theorem swSet_exec (c : Config) (hw : WordsBounded W c)
    (hi : i ≤ 1) (hW1 : 1 ≤ W) (hS : 70000 ≤ S ∧ S < 80000) (hLr : 70100 ≤ Lr ∧ Lr < 70200) :
    runsEq P W (swSet i S Lr) c 12 c',
      (∀ j, j < 7 → c'.nreg (240000 + j) = c.nreg (70000 + j)) ∧ c'.nreg 240007 = i ∧
      c'.nreg 240008 = c.nreg S ∧ c'.nreg 240009 = c.nreg Lr ∧ c'.nreg 240010 = c.nreg 70008 ∧
      c'.nreg (Lr + 24 + 2 * i) = c.nreg Lr ∧
      (agreesOn r c' c, bandOf r ≠ bSweep → r ≠ Lr + 24 + 2 * i) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals try omega
  refine ⟨rfl, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl⟩
  · interval_cases j <;> simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, Nat.add_zero]
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other])
  · have : r < 240000 ∨ 250000 ≤ r := by
      grind
    simp_disch

/-- The bands of the fusion. -/
def FB : Finset ℕ := fuseBands ∪ oracleBands

attribute [grind =] FB

theorem ftrF (h₁ : Frame FB c c₁ k₁) (h₂ : Frame FB c₁ c₂ k₂) :
    Frame FB c c₂ (k₁ + k₂) :=
  auto (h₁.trans h₂).mono

theorem sweep_sub : sweepBands ∪ oracleBands ⊆ FB := by decide

theorem band7 : bFuse ∈ FB := by decide

set_option maxHeartbeats 8000000 in
/-- **One sweep stage.** -/
theorem swStage_exec {mk : Stmt}
    (hM : Meets mk (sweepBands ∪ oracleBands) (SwPre X Ok) SwPost (SwCost κs F))
 (c : Config) (hw : WordsBounded W c) {H : Host}
 (hF : FCtx P W J H N₁ N₂ A c) (hP : FPre P X Ok J N₁ N₂ c)
 (hi : i ≤ 1) (hS : 70000 ≤ S ∧ S < 80000) (hLr : 70100 ≤ Lr ∧ Lr < 70200)
    (hRB : 70000 ≤ RB ∧ RB < 80000) (hRB' : RB ≠ Lr + 24 + 2 * i)
    {L : List (ℕ × ℕ × ℕ)} (hLl : c.nreg Lr = L.length) (hL : ChordListAt c.nmem (c.nreg S) L)
    (hQB : c.nreg S + 3 * L.length ≤ c.nreg ALLOC) (hOK : ∀ q ∈ L, QueryOK J P.sheared i q)
    (hend : i = 1 → ∃ L₁, L = sweepEndQ N₂.chords ++ L₁ ∧ L₁.length ≤ 3)
    (hHt : ∀ q ∈ L, ((J.sideChain i).model.pos P.sheared ⟨q.1, q.2.1⟩).2 =
      (P.sheared.vtx (q.2.1 - 1)).2)
    (hroom : c.nreg ALLOC + 13 + κs (c.nreg 70006) * (N₁.nChords + N₂.nChords + L.length + 1) *
      (F (c.nreg 70005) + Nat.clog 2 (N₁.nChords + N₂.nChords + L.length + 1) + 1) ≤ W) :
    ∃ c' k R, Exec P W (swStage mk i S Lr RB) c c' k ∧
      k ≤ 13 + κs (c.nreg 70006) * (N₁.nChords + N₂.nChords + L.length + 1) *
        (F (c.nreg 70005) + Nat.clog 2 (N₁.nChords + N₂.nChords + L.length + 1) + 1) ∧
      R.length = L.length ∧ c.nreg ALLOC ≤ c'.nreg RB ∧
      c'.nreg RB + 4 * L.length ≤ c'.nreg ALLOC ∧ ResultListAt c'.nmem (c'.nreg RB) R ∧
      (∀ j, j < L.length →
        SeesInWhole J P.sheared i (L.getD j (0, 0, 0)) (R.getD j (0, 0, 0, 0))) ∧
      Frame FB c c' k ∧
      (agreesOn r c' c, bandOf r = bFuse → r ≠ RB → r ≠ Lr + 24 + 2 * i) ∧
      c'.nreg (Lr + 24 + 2 * i) = L.length := by
  obtain ⟨c₁, k₁, e₁, hk₁, q0, q7, q8, q9, q10, q24, qr, qm, qrr, qrm, qo⟩ :=
    auto swSet_exec (P := P) c hw hi _ hS hLr
  have a₁ : c₁.nreg ALLOC = c.nreg ALLOC := auto qr
  have F₁ : Frame FB c c₁ k₁ := ⟨by grind,
    by grind, by grind, by grind, qo, by grind⟩
  have r0 : rd c₁ bSweep 0 = c.nreg 70000 := auto q0 0
  have r1 : rd c₁ bSweep 1 = c.nreg 70001 := auto q0 1
  have r2 : rd c₁ bSweep 2 = c.nreg 70002 := auto q0 2
  have r3 : rd c₁ bSweep 3 = c.nreg 70003 := auto q0 3
  have r4 : rd c₁ bSweep 4 = c.nreg 70004 := auto q0 4
  have r5 : rd c₁ bSweep 5 = c.nreg 70005 := auto q0 5
  have r6 : rd c₁ bSweep 6 = c.nreg 70006 := auto q0 6
  have r7 : rd c₁ bSweep 7 = i := q7
  have r8 : rd c₁ bSweep 8 = c.nreg S := q8
  have r9 : rd c₁ bSweep 9 = L.length := by rwa [← hLl]
  have hK1 : c.nmem (c.nreg 70003) = N₁.nChords := (Robust.holds hF.nf₁).1
  have hK2 : c.nmem (c.nreg 70004) = N₂.nChords := (Robust.holds hF.nf₂).1
  have hcost : SwCost κs F P c₁ = κs (c.nreg 70006) * (N₁.nChords + N₂.nChords + L.length + 1) *
      (F (c.nreg 70005) + Nat.clog 2 (N₁.nChords + N₂.nChords + L.length + 1) + 1) := by
    grind [SwCost]
  obtain ⟨c₂, k₂, e₂, hk₂, post, F₂⟩ := auto hM P W c₁ e₁.wb_right (by
      unfold SwPre
      rw [qm, a₁, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, show rd c₁ bSweep 10 = c.nreg 70008 from q10]
      exact ⟨hF.good, hF.hw, hP.holds, hP.cap, hi, junctionWF_mono hF.jwf hF.le, H, J, N₁, N₂, L,
        hF.jat, hF.simple, hP.okL, hP.okR, hF.nf₁.mono hF.le, hF.nf₂.mono hF.le,
        hF.is₁, hF.is₂, hP.degL, hP.degR, hP.sgL, hP.sgR, rfl, hQB, hL, hOK, hend, hHt⟩)
  rw [hcost] at hk₂
  obtain ⟨R, hR1, hR2, hRl, hRL, hsees⟩ := auto post H J L (by rw [qm, r0, r1, r2]; exact hF.jat)
  rw [r7] at hsees
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, t0, tr, tm, trr, trm, tou⟩ : runsEq P W (block [.copyN RB 240011]) c₂ 1 c₃,
    c₃.nreg RB = c₂.nreg 240011 ∧
      keeps c₃ c₂ [RB] ∧ c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂ := by
    exec_block
    grind
  have hRBA : RB ≠ ALLOC := by grind
  have F₃ : Frame FB c₂ c₃ k₃ := ⟨fun r hr ha => tr r fun h => hr (by
      rw [h]; unfold bandOf; rw [show RB / 10000 = 7 by omega]; exact band7),
    by grind, by grind, by grind, tou,
    by grind⟩
  have hband : ∀ r, bandOf r = bFuse → bandOf r ∉ sweepBands ∪ oracleBands := fun r h => by
    rw [h]; decide
  refine ⟨c₃, _, R, e₁ ;; e₂ ;; e₃, by omega, hRl, ?_, ?_, ?_, ?_, ftrF F₁ (ftrF (F₂.mono sweep_sub le_rfl) F₃), fun r h1 h2 h3 => ?_, ?_⟩
  · rw [t0]; rw [a₁] at hR1; exact hR1
  · rwa [t0, tr _ hRBA.symm]
  · rwa [tm, t0]
  · omega
  · grind
  · rw [tr _ (Ne.symm hRB'), auto F₂.1 _ (hband _ (by grind)),
      q24, hLl]
