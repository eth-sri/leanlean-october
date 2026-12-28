module

public import Chazelle.Auto
public import Chazelle.Core.ClusterStageD1

/-!
# WP-I, part 53: stage D2 — placing the items (one step)

`placeBody`: for the preorder position `p` (register `130860`), the face `g = INV[p]` and its tail
`v = VERT[g]`; if `FIRST[v] = g` and the level of `v` is not light, place `v` at the current end
`q = CNT[b]` of its block `b = BLK[LEV[v]]`: `ACT[q] := v`, `POS[v] := q`, `CNT[b] := q + 1`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {g : GV} {c : Config} {v l b q h p gg f : ℕ}

/-- The placement of `v` (registers: `130863` `v`, `130865` its level). -/
def placeB : Stmt := block [.addN 130861 130065 130865, .loadN 130867 130861,
  .addN 130861 130072 130867, .loadN 130868 130861, .addN 130869 130073 130868,
  .storeN 130869 130863, .addN 130869 130074 130863, .storeN 130869 130868,
  .addN 130868 130868 130001, .storeN 130861 130868]

/-- The light test. -/
def lightB : Stmt := block [.addN 130861 130033 130863, .loadN 130865 130861,
  .addN 130861 130066 130865, .loadN 130866 130861] ;; .ifLtN 130866 130001 placeB .skip

/-- One preorder position. -/
def placeBody : Stmt := block [.addN 130861 130062 130860, .loadN 130862 130861,
  .addN 130861 130023 130862, .loadN 130863 130861, .addN 130861 130030 130863,
  .loadN 130864 130861] ;;
  .ifLtN 130864 130862 .skip (.ifLtN 130862 130864 .skip lightB) ;;
    .instr (.addN 130860 130860 130001)

/-- **The placement** of the items in preorder. -/
def placeS : Stmt := .instr (.constN 130860 0) ;; .whileLtN 130860 130014 placeBody

/-- The registers of the placement. -/
def PLRG (r : ℕ) : Prop := 130860 ≤ r ∧ r ≤ 130869

attribute [grind =] PLRG

/-- The memory written by the placement. -/
def PlMem (g : GV) (a : ℕ) : Prop := g.base 42 ≤ a ∧ a < g.base 45

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c) (hG : GR g c)
include hw hG

theorem placeB_exec
    (h63 : c.nreg 130863 = v) (hv : v < g.μ) (h65 : c.nreg 130865 = l)
    (hl : l < g.μ) (hb : c.nmem (g.base 35 + l) = b) (hbμ : b < g.μ)
    (hq : c.nmem (g.base 42 + b) = q) (hqμ : q < g.μ) (hW : g.END ≤ W) :
    runsEq P W placeB c 10 c', WordsBounded W c' ∧ PFr PLRG (PlMem g) c c' ∧
      c'.nreg 130860 = c.nreg 130860 ∧
      c'.nmem = upd (upd (upd c.nmem (g.base 43 + q) v) (g.base 44 + v) q)
        (g.base 42 + b) (q + 1) := by
  have hU := g.U_ge; have hE := g.END_eq; have b35 := g.base_eq 35; have b42 := g.base_eq 42
  have b43 := g.base_eq 43; have b44 := g.base_eq 44; have b45 := g.base_eq 45
  have r65 := auto hG.rbase 35; have r72 := auto hG.rbase 42
  have r73 := auto hG.rbase 43; have r74 := auto hG.rbase 44
  have r1 := hG.one
  exec_block
  · grind
  · grind
  · grind
  · grind
  · grind
  · refine ⟨rfl, ‹_›, ⟨fun r hr => ?_, rfl, rfl, rfl, fun a ha => ?_⟩, by config_simp, ?_⟩
    · simp only; unfold PLRG at hr
      repeat (rw [auto Machine.upd_other])
    · config_simp; unfold PlMem at ha
      grind
    · rw [r74, r73, r72, r65, h65, hb, hq, h63, r1]

theorem lightB_exec
    (h63 : c.nreg 130863 = v) (hv : v < g.μ)
    (hlev : c.nmem (g.base 3 + v) = l) (hl : l < g.μ) (hh : c.nmem (g.base 36 + l) = h)
    (hh1 : h ≤ 1) (hb : c.nmem (g.base 35 + l) = b) (hbμ : h ≠ 1 → b < g.μ)
    (hq : c.nmem (g.base 42 + b) = q) (hqμ : h ≠ 1 → q < g.μ) (hW : g.END ≤ W) :
    runs P W lightB c 16 c', WordsBounded W c' ∧ PFr PLRG (PlMem g) c c' ∧
      c'.nreg 130860 = c.nreg 130860 ∧
      c'.nmem = if h ≠ 1 then upd (upd (upd c.nmem (g.base 43 + q) v) (g.base 44 + v) q)
        (g.base 42 + b) (q + 1) else c.nmem := by
  have hU := g.U_ge; have hE := g.END_eq; have b3 := g.base_eq 3; have b36 := g.base_eq 36
  have r33 := auto hG.rbase 3; have r66 := auto hG.rbase 36
  obtain ⟨c1, k1, e1, hk1, hw1, hf1, h65, h66, h63', h60, hm1⟩ : runsEq P W (block [.addN 130861 130033 130863, .loadN 130865 130861,
        .addN 130861 130066 130865, .loadN 130866 130861]) c 4 c1,
    WordsBounded W c1 ∧
      PFr PLRG (PlMem g) c c1 ∧ c1.nreg 130865 = l ∧ c1.nreg 130866 = h ∧
      c1.nreg 130863 = v ∧ c1.nreg 130860 = c.nreg 130860 ∧ c1.nmem = c.nmem := by
    exec_block
    all_goals grind [PFr]
  have hG1 := hG.frame fun r hr => auto hf1.1 r
  have r1' := hG1.one
  unfold lightB
  by_cases hp : h < 1
  · obtain ⟨c2, k2, e2, hk2, hw2, hf2, h60'⟩ := auto placeB_exec (P := P) hw1 hG1 h63' hv h65 hl
      _ (auto hbμ) _ (auto hqμ)
    refine ⟨c2, k1 + (k2 + 1), e1 ;; auto .ifLtN_true, by omega,
      hw2, hf1.trans hf2, by omega, ?_⟩
    grind
  · refine ⟨c1, k1 + (0 + 2), e1 ;; auto .ifLtN_false _ (.skip hw1),
      by omega, hw1, hf1, h60, ?_⟩
    grind

/-- **One placement step.** -/
theorem placeBody_exec
    (h60 : c.nreg 130860 = p) (hpN : p < g.N)
    (hinv : c.nmem (g.base 32 + p) = gg) (hgW : g.bV + gg ≤ W)
    (hvert : c.nmem (g.bV + gg) = v) (hv : v < g.μ) (hfst : c.nmem (g.base 0 + v) = f)
    (hlev : f = gg → c.nmem (g.base 3 + v) = l) (hl : f = gg → l < g.μ)
    (hh : f = gg → c.nmem (g.base 36 + l) = h) (hh1 : f = gg → h ≤ 1)
    (hb : f = gg → c.nmem (g.base 35 + l) = b) (hbμ : f = gg → h ≠ 1 → b < g.μ)
    (hq : f = gg → c.nmem (g.base 42 + b) = q) (hqμ : f = gg → h ≠ 1 → q < g.μ)
    (hW : g.END ≤ W) :
    runs P W placeBody c 30 c', WordsBounded W c' ∧
      PFr PLRG (PlMem g) c c' ∧ c'.nreg 130860 = p + 1 ∧
      c'.nmem = if f = gg ∧ h ≠ 1 then upd (upd (upd c.nmem (g.base 43 + q) v)
        (g.base 44 + v) q) (g.base 42 + b) (q + 1) else c.nmem := by
  have hU := g.U_ge; have hE := g.END_eq; have b32 := g.base_eq 32; have b0 := g.base_eq 0
  have r62 := auto hG.rbase 32; have r30 := auto hG.rbase 0
  have r23 := hG.rV; have r1 := hG.one
  obtain ⟨c1, k1, e1, hk1, hw1, hf1, h62, h63, h64, h60', hm1⟩ : runsEq P W (block [.addN 130861 130062 130860, .loadN 130862 130861,
        .addN 130861 130023 130862, .loadN 130863 130861, .addN 130861 130030 130863,
        .loadN 130864 130861]) c 6 c1,
    WordsBounded W c1 ∧
      PFr PLRG (PlMem g) c c1 ∧ c1.nreg 130862 = gg ∧ c1.nreg 130863 = v ∧
      c1.nreg 130864 = f ∧ c1.nreg 130860 = p ∧ c1.nmem = c.nmem := by
    exec_block
    · grind
    · grind
    · grind [GV.base]
    · refine ⟨rfl, ‹_›, ⟨by grind, rfl, rfl, rfl, by grind⟩, ?_, ?_, ?_, ?_, rfl⟩
      all_goals grind [GV.base]
  obtain ⟨c2, k2, e2, hk2, hw2, hf2, h60'', hm2⟩ : runs P W (.ifLtN 130864 130862 .skip (.ifLtN 130862 130864 .skip lightB)) c1 20 c2,
    WordsBounded W c2 ∧ PFr PLRG (PlMem g) c1 c2 ∧ c2.nreg 130860 = p ∧
      c2.nmem = if f = gg ∧ h ≠ 1 then upd (upd (upd c.nmem (g.base 43 + q) v)
        (g.base 44 + v) q) (g.base 42 + b) (q + 1) else c.nmem := by
    by_cases h1 : f < gg
    · refine ⟨c1, 0 + 1, auto .ifLtN_true _ (.skip hw1), by omega, hw1,
        PFr.refl c1, h60', ?_⟩
      grind
    by_cases h2 : gg < f
    · refine ⟨c1, (0 + 1) + 2, auto .ifLtN_false _
        (auto .ifLtN_true _ (.skip hw1)), by omega, hw1,
        PFr.refl c1, h60', ?_⟩
      grind
    have hfg : f = gg := by omega
    obtain ⟨c3, k3, e3, hk3, hw3, hf3, h603⟩ := lightB_exec hw1 (hG.frame fun r hr => auto hf1.1 r) h63 hv
      (by grind) (hl hfg) (by grind) (hh1 hfg)
      (by grind) (hbμ hfg) (by grind) (hqμ hfg) hW
    refine ⟨c3, (k3 + 2) + 2, auto .ifLtN_false _
      (auto .ifLtN_false), by omega, hw3, hf3,
      by omega, ?_⟩
    grind
  have r1' : c2.nreg 130001 = 1 := by
    rw [auto hf2.1, auto hf1.1]; omega
  have e3 := auto Exec.addN (P := P) hw2 130860 130860 130001
  refine ⟨_, k1 + (k2 + 1), e1 ;; e2 ;; e3, by omega, e3.wb_right,
    (hf1.trans hf2).trans ⟨by grind, rfl, rfl, rfl, by grind⟩, ?_, hm2⟩
  all_goals grind
