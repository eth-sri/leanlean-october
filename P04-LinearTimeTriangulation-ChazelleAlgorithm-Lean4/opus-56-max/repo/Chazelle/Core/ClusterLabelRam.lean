module

public import Chazelle.Auto
public import Chazelle.Core.ClusterLabel
public import Chazelle.Core.ClusterBfsRam

/-!
# WP-I, part 5: component labelling on the RAM

`labelStmt`: fill the label array with the sentinel `nv`, then for `v = 0, …, nv - 1` run the
breadth-first search `bfsStmt` from `v` with label `v` if `v` is unblocked and unlabelled.
`labelStmt_exec`: at most `120 nv + 50 N + 10` steps; afterwards every unblocked vertex carries a
label `< nv`, and two unblocked vertices carry the same label iff they are connected through
unblocked darts and vertices (for a symmetric rotation system, `Env.Sym`).

Registers: those of `bfsStmt` (`130001`, the layout `130100 … 130110`; `130111`, `130112` are set
here), the loop counter `130140` and the scratch registers `130141`, `130142`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The program -/

variable {c c0 : Config} {s L b n i : ℕ}

/-- One cell of the fill: `lab i := nv`, `i := i + 1`. -/
def fillBody : Stmt := block [.addN 130141 130106 130140, .storeN 130141 130110,
  .addN 130140 130140 130001]

/-- Fill the label array with the sentinel. -/
def fillLoop : Stmt := .whileLtN 130140 130110 fillBody

/-- The search from `v` with label `v`. -/
def searchV : Stmt := block [.copyN 130111 130140, .copyN 130112 130140] ;; bfsStmt

/-- Search from `v` unless it is labelled. -/
def unlabB : Stmt := block [.addN 130141 130106 130140, .loadN 130142 130141] ;;
  .ifLtN 130142 130110 .skip searchV

/-- One vertex of the driver. -/
def drvBody : Stmt := block [.addN 130141 130105 130140, .loadN 130142 130141] ;;
  ifNe1 130142 unlabB ;; .instr (.addN 130140 130140 130001)

/-- The driver loop. -/
def drvLoop : Stmt := .whileLtN 130140 130110 drvBody

/-- **Component labelling.** -/
def labelStmt : Stmt :=
  .instr (.constN 130140 0) ;; fillLoop ;; .instr (.constN 130140 0) ;; drvLoop

/-! ## Registers and frame -/

/-- The layout registers of the labelling (all those of `Regs` but the label and the source). -/
structure Regs0 (Y : Lay) (c : Config) : Prop where
  one : c.nreg 130001 = 1
  rO : c.nreg 130100 = Y.bO
  rR : c.nreg 130101 = Y.bR
  rV : c.nreg 130102 = Y.bV
  rF : c.nreg 130103 = Y.bF
  rDB : c.nreg 130104 = Y.bDB
  rVB : c.nreg 130105 = Y.bVB
  rLab : c.nreg 130106 = Y.bLab
  rLev : c.nreg 130107 = Y.bLev
  rPar : c.nreg 130108 = Y.bPar
  rQ : c.nreg 130109 = Y.bQ
  rn : c.nreg 130110 = Y.nv

theorem Regs0.regs {Y : Lay} (h : Regs0 Y c) (hL : c.nreg 130111 = L)
    (hs : c.nreg 130112 = s) : Regs Y s L c :=
  ⟨h.one, h.rO, h.rR, h.rV, h.rF, h.rDB, h.rVB, h.rLab, h.rLev, h.rPar, h.rQ, h.rn, hL, hs⟩

/-- The registers written by the labelling. -/
def LScr (r : ℕ) : Prop := r = 130111 ∨ r = 130112 ∨ Scr r ∨ (130140 ≤ r ∧ r ≤ 130142)

attribute [grind =] LScr

/-- **The frame of the labelling**: only its registers and the written arrays change. -/
def LFr (Y : Lay) (c0 c : Config) : Prop :=
  (agreesOn r c c0, ¬ LScr r) ∧ c.rreg = c0.rreg ∧ c.rmem = c0.rmem ∧
    c.output = c0.output ∧ ∀ a, ¬ Y.Written a → c.nmem a = c0.nmem a

theorem LFr.trans {Y : Lay} {c0 c1 c2 : Config} (h1 : LFr Y c0 c1) (h2 : LFr Y c1 c2) :
    LFr Y c0 c2 :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, fun a ha => (h2.2.2.2.2 a ha).trans (h1.2.2.2.2 a ha)⟩

theorem LFr.of_fr {Y : Lay} (h : Fr Y c0 c) : LFr Y c0 c :=
  ⟨fun r hr => auto h.1 r, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2⟩

theorem LFr.nreg {Y : Lay} {c0 c : Config} (hf : LFr Y c0 c) {f : ℕ → ℕ}
    (hfr : ∀ r, ¬ LScr r → f r = c.nreg r) : LFr Y c0 { c with nreg := f } :=
  ⟨fun r hr => (hfr r hr).trans (hf.1 r hr), hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩

theorem Regs0.lfr {Y : Lay} (h : Regs0 Y c0) (hf : LFr Y c0 c) : Regs0 Y c := by
  obtain ⟨h1⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rwa [hf.1 _ (by unfold LScr Scr; omega)])

/-! ## The fill -/

section fill

variable {P : Polygon} {W : ℕ} {Y : Lay}

/-- **The fill** of the label array with the sentinel `nv`: cost `≤ 5 nv + 2`. -/
theorem fillLoop_exec (hY : Y.Good W) (hw : WordsBounded W c) (hR : Regs0 Y c)
    (h0 : c.nreg 130140 = 0) :
    runs P W fillLoop c (5 * Y.nv + 2) c', WordsBounded W c' ∧ LFr Y c c' ∧
      c'.nreg 130140 = Y.nv ∧ ∀ x, x < Y.nv → labV Y c'.nmem x = Y.nv := by
  have := hY.wLab; obtain ⟨c', k, e, ⟨hw', hf', hle⟩, htest, hk⟩ := auto Exec.whileLtN_potential (P := P) (W := W)
    (a := 130140) (body := fillBody)
    (fun c' => WordsBounded W c' ∧ LFr Y c c' ∧ c'.nreg 130140 ≤ Y.nv ∧
      ∀ x, x < c'.nreg 130140 → labV Y c'.nmem x = Y.nv)
    (fun c' => 5 * (Y.nv - c'.nreg 130140)) _
    (fun c1 ⟨hw1, hf1, hle1, hl1⟩ htest => by
      have hR1 := hR.lfr hf1
      rw [hR1.rn] at htest
      exec_block
      · grind [Regs0.rLab]
      · grind [Regs0.one]
      · refine ⟨⟨‹_›, ?_, ?_, fun x hx => ?_⟩, ?_⟩
        · grind [LFr, Lay.Written, Regs0.rLab]
        · grind [Regs0.one]
        · config_simp
          rw [hR1.one] at hx
          unfold labV
          rw [hR1.rLab, hR1.rn, auto view_upd_in]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
          · rwd [Function.update_of_ne]; exact hl1 x hx
          grind
        grind [Regs0.one])
    ⟨hw, ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, by omega, fun x hx => by omega⟩
  rw [(hR.lfr hf').rn] at htest
  refine (by grind [fillLoop])

end fill

/-! ## The driver -/

/-- The unlabelled vertices of a label array. -/
def unlab (Y : Lay) (m : ℕ → ℕ) : Finset ℕ := (Finset.range Y.nv).filter fun x => labV Y m x = Y.nv

/-- The potential of the driver. -/
def drvPot (Y : Lay) (G : Env) (c : Config) : ℕ :=
  40 * (Y.nv - c.nreg 130140) + 70 * (unlab Y c.nmem).card + 50 * ∑ x ∈ unlab Y c.nmem, G.deg x

/-- **The invariant of the driver** (relative to the entry configuration `cE`). -/
structure DI (Y : Lay) (W : ℕ) (cE c : Config) : Prop where
  wb : WordsBounded W c
  fr : LFr Y cE c
  vle : c.nreg 130140 ≤ Y.nv
  inv : (Y.env cE.nmem).LInv (labV Y c.nmem) (c.nreg 130140)

section drv

variable {P : Polygon} {W : ℕ} {Y : Lay} {cE : Config}

/-- The labelling frame keeps the rotation system. -/
theorem LFr.env (hY : Y.Good W) {c : Config} (hf : LFr Y cE c) : Y.env c.nmem = Y.env cE.nmem :=
  Lay.env_congr hY hf.2.2.2.2

section
variable (hY : Y.Good W)
include hY

/-- Reading a read-only array through the labelling frame. -/
theorem LFr.read (hf : LFr Y cE c)
    (hb : (b = Y.bO ∧ n = Y.N) ∨ (b = Y.bR ∧ n = Y.N) ∨ (b = Y.bV ∧ n = Y.N) ∨
      (b = Y.bF ∧ n = Y.nv) ∨ (b = Y.bDB ∧ n = Y.N) ∨ (b = Y.bVB ∧ n = Y.nv)) (hi : i < n) :
    c.nmem (b + i) = view cE.nmem b n i := by
  rw [view_lt hi]
  refine hf.2.2.2.2 _ ?_
  obtain ⟨h1⟩ := hY.d1 b n hb
  unfold Lay.Written Disj at *
  omega

/-- **One vertex of the driver**: skip it if blocked or labelled, otherwise search from it. -/
theorem drvBody_exec (hR : Regs0 Y cE) (hok : (Y.env cE.nmem).OK)
    (hs : (Y.env cE.nmem).Sym) (hI : DI Y W cE c) (hlt : c.nreg 130140 < Y.nv) :
    ∃ c' k, Exec P W drvBody c c' k ∧ DI Y W cE c' ∧
      drvPot Y (Y.env cE.nmem) c' + k + 2 ≤ drvPot Y (Y.env cE.nmem) c := by
  have hRc := hR.lfr hI.fr
  have hw := hI.wb
  have := hY.wVB; have := hY.wLab; have := hY.wn
  have rvb : c.nmem (Y.bVB + c.nreg 130140) = (Y.env cE.nmem).vb (c.nreg 130140) :=
    auto LFr.read hY hI.fr
  have rlab : c.nmem (Y.bLab + c.nreg 130140) = labV Y c.nmem (c.nreg 130140) := by
    rw [labV, view_lt hlt]
  -- the final increment, common to all cases
  have fin : ∀ c2 : Config, WordsBounded W c2 → LFr Y cE c2 →
      c2.nreg 130140 = c.nreg 130140 →
      (Y.env cE.nmem).LInv (labV Y c2.nmem) (c.nreg 130140 + 1) →
      ∃ c3, Exec P W (.instr (.addN 130140 130140 130001)) c2 c3 1 ∧ DI Y W cE c3 ∧
        c3.nreg 130140 = c.nreg 130140 + 1 ∧ c3.nmem = c2.nmem := by
    intro c2 hw2 hf2 hv2 hL2
    have hone := (hR.lfr hf2).one
    have e := auto Exec.addN (P := P) hw2 130140 130140 130001
    refine ⟨_, e, ⟨e.wb_right, auto LFr.nreg, ?_, ?_⟩, ?_, rfl⟩
    all_goals grind
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, hX1⟩ : runsEq P W (block [.addN 130141 130105 130140, .loadN 130142 130141]) c 2 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧
      c1.nreg 130142 = (Y.env cE.nmem).vb (c.nreg 130140) ∧
      keeps c1 c [130141, 130142] ∧ sameRest c1 c := by
    exec_block
    all_goals grind [Regs0.rVB]
  have hf1 : LFr Y cE c1 := by
    grind [LFr, DI.fr]
  have hone1 := (hR.lfr hf1).one
  by_cases hvb : (Y.env cE.nmem).vb (c.nreg 130140) = 1
  · -- blocked: skip
    obtain ⟨c3, e3, hD3, hv3⟩ := auto fin c1 hw1 hf1 _ (by rw [hm1]; exact hI.inv.skip (Or.inl hvb))
    refine ⟨c3, 2 + (4 + 1), (hk1 ▸ e1) ;; auto ifNe1_skip ;;
      e3, hD3, ?_⟩
    grind [drvPot]
  · have hX1' : c1.nreg 130142 ≠ 1 := by omega
    -- load the label
    obtain ⟨c2, k2, e2, hk2, hw2, hm2, hX2⟩ : runsEq P W (block [.addN 130141 130106 130140, .loadN 130142 130141]) c1 2 c2,
      WordsBounded W c2 ∧ c2.nmem = c.nmem ∧
        c2.nreg 130142 = labV Y c.nmem (c.nreg 130140) ∧
        keeps c2 c1 [130141, 130142] ∧ sameRest c2 c1 := by
      exec_block
      all_goals grind [Regs0.rLab]
    have hv2 : c2.nreg 130140 = c.nreg 130140 := by grind
    by_cases hl : labV Y c.nmem (c.nreg 130140) < Y.nv
    · -- labelled: skip
      obtain ⟨c3, e3, hD3, hv3⟩ := fin c2 hw2 (by grind [LFr]) hv2 (by rw [hm2]; exact hI.inv.skip (Or.inr (by grind [Lay.env])))
      have eU : Exec P W unlabB c1 c2 (k2 + (0 + 1)) :=
        Exec.seq e2 (.ifLtN_true (by grind [Regs0.rn]) (.skip hw2))
      obtain ⟨k', e', hk'⟩ := auto ifNe1_run
      refine ⟨c3, 2 + (k' + 1), (hk1 ▸ e1) ;; e' ;; e3, hD3, ?_⟩
      grind [drvPot]
    · -- unlabelled: search
      have hlv : labV Y c.nmem (c.nreg 130140) = Y.nv := by
        by_contra hne
        exact hl (auto hI.inv.lbl).1
      -- set the label and the source
      obtain ⟨c3, e3, hw3, hm3, h111, h112, hr3, hrr3⟩ : ∃ c3,
          Exec P W (block [.copyN 130111 130140, .copyN 130112 130140]) c2 c3 2 ∧
          WordsBounded W c3 ∧ c3.nmem = c.nmem ∧ c3.nreg 130111 = c.nreg 130140 ∧
          c3.nreg 130112 = c.nreg 130140 ∧
          keeps c3 c2 [130111, 130112] ∧ sameRest c3 c2 := by
        have := Exec.copyN (P := P) hw2 130111 130140
        have h2 := Exec.copyN (P := P) this.wb_right 130112 130140
        refine ⟨_, Exec.block_cons this (Exec.block_cons h2 (Exec.block_nil h2.wb_right)),
          h2.wb_right, hm2, ?_, ?_, by grind, rfl, rfl, rfl⟩
        all_goals grind
      have hf3 : LFr Y cE c3 := by
        grind [LFr]
      have hR3 := (hR.lfr hf3).regs h111 h112
      have henv3 := hf3.env hY
      have hp : (Y.env c3.nmem).Pre (c.nreg 130140) (c.nreg 130140) (labV Y c3.nmem) := by
        rw [henv3, show labV Y c3.nmem = labV Y c.nmem by grind]
        exact ⟨hok, hlt, hvb, hlt, hI.inv.fresh hok hs hlt hlv⟩
      obtain ⟨c4, k4, e4, hk4, hOI, hht⟩ := bfs_exec hY hR3 hp hw3
      rw [henv3] at hk4
      have hB : (Y.env cE.nmem).Inv (c.nreg 130140) (c.nreg 130140) (labV Y c.nmem)
          (labV Y c4.nmem) (levV Y c4.nmem) (parV Y c4.nmem) (qV Y c4.nmem) (c4.nreg 130121)
          (c4.nreg 130121) := by
        have := hOI.inv
        grind
      obtain ⟨c5, e5, hD5, hv5⟩ := fin c4 hOI.wb (hf3.trans (LFr.of_fr hOI.fr)) (by rw [auto hOI.fr.1, auto hr3, hv2]) (auto hI.inv.bfs)
      have eU : Exec P W unlabB c1 c4 (k2 + ((2 + k4) + 2)) :=
        Exec.seq e2 (.ifLtN_false (by grind [Regs0.rn]) (Exec.seq e3 e4))
      obtain ⟨k', e', hk'⟩ := auto ifNe1_run
      refine ⟨c5, 2 + (k' + 1), (hk1 ▸ e1) ;; e' ;; e5, hD5, ?_⟩
      -- the potential
      obtain ⟨hcard, hsum⟩ := auto hI.inv.unlab_split
      have hcard' : (unlab Y c4.nmem).card + c4.nreg 130121 = (unlab Y c.nmem).card := hcard
      grind [Lay.env, drvPot, unlab]

end

end drv

/-! ## The whole labelling -/

section main

variable {P : Polygon} {W : ℕ} {Y : Lay}

/-- **Component labelling on the RAM.**  On a good layout (`Regs0`) whose rotation system is
well formed and symmetric, `labelStmt` runs in at most `120 nv + 50 N + 10` steps, writes only its
registers and the arrays `lab`, `lev`, `par`, `q` (`LFr`), gives every unblocked vertex a label
`< nv`, and two unblocked vertices get the same label iff they are connected. -/
theorem labelStmt_exec (hY : Y.Good W) (hw : WordsBounded W c) (hR : Regs0 Y c)
    (hok : (Y.env c.nmem).OK) (hs : (Y.env c.nmem).Sym) :
    runs P W labelStmt c (120 * Y.nv + 50 * Y.N + 10) c', WordsBounded W c' ∧
      LFr Y c c' ∧
      (∀ x, x < Y.nv → (Y.env c.nmem).vb x ≠ 1 → labV Y c'.nmem x < Y.nv) ∧
      ∀ x y, x < Y.nv → y < Y.nv → (Y.env c.nmem).vb x ≠ 1 → (Y.env c.nmem).vb y ≠ 1 →
        (labV Y c'.nmem x = labV Y c'.nmem y ↔ (Y.env c.nmem).Reach x y) := by
  have := hY.wn
  have e1 := auto Exec.constN (P := P) hw 130140 0
  set c1 := { c with nreg := upd c.nreg 130140 0 }
  have hf1 : LFr Y c c1 := auto LFr.nreg ⟨by omega, rfl, rfl, rfl, by omega⟩
  obtain ⟨c2, k2, e2, hk2, hw2, hf2, hv2, hlab2⟩ := auto fillLoop_exec (P := P) hY e1.wb_right
    (hR.lfr hf1)
  have hf12 := hf1.trans hf2
  have e3 := auto Exec.constN (P := P) hw2 130140 0
  set c3 := { c2 with nreg := upd c2.nreg 130140 0 }
  obtain ⟨c4, k4, e4, hD4, htest⟩ := whileLtN_pot (P := P) (a := 130140) (DI Y W c) (drvPot Y (Y.env c.nmem)) (fun c h => h.wb)
    (fun c' hD htest => by
      rw [(hR.lfr hD.fr).rn] at htest
      exact auto drvBody_exec) ⟨e3.wb_right, by grind [LFr.nreg], by grind, by
      exact Env.LInv.init (hlab2)⟩
  have hL4 := hD4.inv
  rw [show c4.nreg 130140 = Y.nv by
      have := (hR.lfr hD4.fr).rn
      have := hD4.vle
      omega] at hL4
  obtain ⟨hfin1, hfin2⟩ := hL4.final hok hs
  refine ⟨c4, 1 + (k2 + (1 + k4)), e1 ;; e2 ;; e3 ;; e4, ?_, hD4.wb, hD4.fr, hfin1,
    hfin2⟩
  -- the cost
  have hU3 : unlab Y c3.nmem = Finset.range Y.nv := by
    grind [unlab]
  have hpot3 : drvPot Y (Y.env c.nmem) c3 = 40 * Y.nv + 70 * Y.nv + 50 * Y.N := by
    unfold drvPot
    have hsd : ∑ x ∈ Finset.range Y.nv, (Y.env c.nmem).deg x = Y.N := hok.sum_deg
    grind
  omega
