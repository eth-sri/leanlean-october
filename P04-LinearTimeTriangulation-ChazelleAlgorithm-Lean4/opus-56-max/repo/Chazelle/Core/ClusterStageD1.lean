module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterStageC3

/-!
# WP-I, part 52: stage D1 — the sizes of the blocks and their starts

* `bcS`: `CNT[b] = #{v < μ : v ∉ H, BLK[LEV[v]] = b}` (slot `42`, after a zero fill of `μ` cells);
* `pfxS`: the exclusive prefix sums in place: `CNT[b] = Σ_{b' < b} size b'`.

Registers `130850 … 130859`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {g : GV} {c : Config} {lev hl blk f : ℕ → ℕ}

/-- The registers of stage D. -/
def StDRG (r : ℕ) : Prop := (130150 ≤ r ∧ r ≤ 130154) ∨ (130800 ≤ r ∧ r ≤ 130805) ∨
  (130850 ≤ r ∧ r ≤ 130899)

/-- The block of a vertex, `μ` for the light levels. -/
def blkOf (μ : ℕ) (lev hl blk : ℕ → ℕ) (v : ℕ) : ℕ := if hl (lev v) = 1 then μ else blk (lev v)

/-- One vertex of the block count. -/
def bcBody : Stmt := block [.addN 130851 130033 130850, .loadN 130852 130851,
  .addN 130851 130066 130852, .loadN 130853 130851] ;;
  .ifLtN 130853 130001 (block [.addN 130851 130065 130852, .loadN 130854 130851,
    .addN 130851 130072 130854, .loadN 130855 130851, .addN 130855 130855 130001,
    .storeN 130851 130855]) .skip ;;
  .instr (.addN 130850 130850 130001)

/-- **The block sizes.** -/
def bcS : Stmt := fillWith 130072 130011 130009 ;;
  .instr (.constN 130850 0) ;; .whileLtN 130850 130011 bcBody

/-- The registers of the count step. -/
def BCRG (r : ℕ) : Prop := 130850 ≤ r ∧ r ≤ 130855

attribute [grind =] StDRG BCRG

/-- The number of elements below `n` with value below `j`. -/
noncomputable def cntLt (f : ℕ → ℕ) (n j : ℕ) : ℕ := ((Finset.range n).filter fun v => f v < j).card

theorem sum_cntBelow (f : ℕ → ℕ) (n j : ℕ) :
    ∑ i ∈ Finset.range j, cntBelow f n i = cntLt f n j := by
  induction j with
  | zero => simp [cntLt]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cntLt cntBelow
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      grind
    · rw [Finset.disjoint_left]
      grind

theorem cntLt_le (f : ℕ → ℕ) (n j : ℕ) : cntLt f n j ≤ n := by
  grind [cntLt]

/-- One block of the prefix sums. -/
def pfxBody : Stmt := block [.addN 130858 130072 130856, .loadN 130859 130858,
  .storeN 130858 130857, .addN 130857 130857 130859, .addN 130856 130856 130001]

/-- **The starts of the blocks** (exclusive prefix sums in place). -/
def pfxS : Stmt := block [.constN 130856 0, .constN 130857 0] ;;
  .whileLtN 130856 130011 pfxBody

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c) (hG : GR g c)
include hw hG

theorem bcS_exec
    (hlev : ∀ v, v < g.μ → c.nmem (g.base 3 + v) = lev v)
    (hlt : ∀ v, v < g.μ → lev v < g.μ) (hhl : ∀ l, l < g.μ → c.nmem (g.base 36 + l) = hl l)
    (hhl1 : ∀ l, l < g.μ → hl l ≤ 1) (hblk : ∀ l, l < g.μ → c.nmem (g.base 35 + l) = blk l)
    (hblt : ∀ l, l < g.μ → hl l ≠ 1 → blk l < g.μ) (hW : g.END ≤ W) :
    runs P W bcS c (20 * g.μ + 12) c', WordsBounded W c' ∧
      PFr StDRG (fun a => g.base 42 ≤ a ∧ a < g.base 42 + g.μ) c c' ∧
      ∀ b, b < g.μ → c'.nmem (g.base 42 + b) = cntBelow (blkOf g.μ lev hl blk) g.μ b := by
  have hU := g.U_ge; have hE := g.END_eq; have b3 := g.base_eq 3; have b35 := g.base_eq 35
  have b36 := g.base_eq 36; have b42 := g.base_eq 42
  unfold bcS
  obtain ⟨c1, k1, x1, hk1, hw1, hf1, hz1⟩ := fillWith_exec (P := P) hw hG.one
    (auto hG.rbase 42) hG.rμ hG.zero (by unfold FillRG; omega) (by unfold FillRG; omega)
    (by unfold FillRG; omega) (by omega) (by omega)
  have e2 := auto Exec.constN (P := P) hw1 130850 0
  set c2 := { c1 with nreg := upd c1.nreg 130850 0 } with hc2
  have f2 : PFr StDRG (fun a => g.base 42 ≤ a ∧ a < g.base 42 + g.μ) c c2 :=
    (hf1.mono (fun r h => by unfold FillRG at h; unfold StDRG; omega) fun a h => h).trans
      ⟨fun r hr => by simp only [c2, Machine.upd_other _ _ _ (show r ≠ 130850 by
        unfold StDRG at hr; omega)], rfl, rfl, rfl, fun a _ => rfl⟩
  have hG2 : GR g c2 := hG.frame fun r hr => f2.1 r (by unfold GRReg at hr; unfold StDRG; omega)
  set Am : ℕ → Prop := fun a => g.base 42 ≤ a ∧ a < g.base 42 + g.μ with hAm
  obtain ⟨c', k, e, hk', hw', hi', hn', hf', hm'⟩ := forN (P := P) (W := W)
    (ri := 130850) (rn := 130011) (body := bcBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130850 = j ∧ c'.nreg 130011 = g.μ ∧
      PFr StDRG Am c c' ∧
      ∀ b, b < g.μ → c'.nmem (g.base 42 + b) = cntBelow (blkOf g.μ lev hl blk) j b)
    g.μ 13 (fun j c' h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun j c3 hj ⟨hw3, hi3, hn3, hf3, hm3⟩ => by
      have hG3 : GR g c3 := hG.frame fun r hr => hf3.1 r (by
        unfold GRReg at hr; unfold StDRG; omega)
      have r33 := auto hG3.rbase 3; have r65 := auto hG3.rbase 35
      have r66 := auto hG3.rbase 36; have hlj := hlt j hj
      have ml : c3.nmem (g.base 3 + j) = lev j := by rw [auto hf3.2.2.2.2]; exact hlev j hj
      have hcle : ∀ b, cntBelow (blkOf g.μ lev hl blk) j b ≤ j := fun b => cntBelow_le _ _ _
      obtain ⟨c4, k4, e4, hk4, hw4, hf4, h52, h53, h50, h4r⟩ : runsEq P W (block [.addN 130851 130033 130850, .loadN 130852 130851,
            .addN 130851 130066 130852, .loadN 130853 130851]) c3 4 c4,
        WordsBounded W c4 ∧ PFr BCRG (fun _ => False) c3 c4 ∧ c4.nreg 130852 = lev j ∧
          c4.nreg 130853 = hl (lev j) ∧ c4.nreg 130850 = j ∧
          (agreesOn r c4 c3, ¬ BCRG r) := by
        exec_block
        · rw [r33, hi3]; omega
        · config_simp; rw [r66, r33, hi3, ml]; omega
        · refine ⟨rfl, ‹_›, ⟨fun r hr => ?_, rfl, rfl, rfl, fun a _ => rfl⟩, ?_, ?_, ?_,
            fun r hr => ?_⟩
          · simp only; unfold BCRG at hr
            repeat (rw [auto Machine.upd_other])
          · config_simp; rw [r33, hi3, ml]
          · config_simp; rw [r66, r33, hi3, ml, show c3.nmem (g.base 36 + lev j) = hl (lev j) by
                             rw [auto hf3.2.2.2.2]; exact hhl _ hlj]
          · config_simp; exact hi3
          · simp only; unfold BCRG at hr
            repeat (rw [auto Machine.upd_other])
      have r1' : c4.nreg 130001 = 1 := by rw [h4r _ (by unfold BCRG; omega)]; exact hG3.one
      obtain ⟨c5, k5, e5, hk5, hw5, hf5, hm5, h50'⟩ : runs P W (.ifLtN 130853 130001 (block [.addN 130851 130065 130852, .loadN 130854 130851,
            .addN 130851 130072 130854, .loadN 130855 130851, .addN 130855 130855 130001,
            .storeN 130851 130855]) .skip) c4 7 c5,
        WordsBounded W c5 ∧
          PFr BCRG Am c4 c5 ∧
          (∀ b, b < g.μ → c5.nmem (g.base 42 + b) = cntBelow (blkOf g.μ lev hl blk) (j + 1) b) ∧
          c5.nreg 130850 = j := by
        by_cases hp : c4.nreg 130853 < c4.nreg 130001
        · rw [h53, r1'] at hp
          have hbj : blk (lev j) < g.μ := auto hblt
          have hbo : blkOf g.μ lev hl blk j = blk (lev j) := by unfold blkOf; rw [auto ite_eq_right]
          have r65' : c4.nreg 130065 = g.base 35 := by rw [h4r _ (by unfold BCRG; omega)]; exact r65
          have r72' : c4.nreg 130072 = g.base 42 := by rw [h4r _ (by unfold BCRG; omega)]; exact auto hG3.rbase 42
          have mb' : c4.nmem (g.base 35 + lev j) = blk (lev j) := by rw [hf4.2.2.2.2 _ id]; rw [auto hf3.2.2.2.2]; exact hblk _ hlj
          have mc : c4.nmem (g.base 42 + blk (lev j)) =
              cntBelow (blkOf g.μ lev hl blk) j (blk (lev j)) := by
            rw [hf4.2.2.2.2 _ id]; exact hm3 _ hbj
          have hcl := hcle (blk (lev j))
          obtain ⟨c6, k6, e6, hk6, hw6, hf6, hm6, h50''⟩ : runsEq P W (block [.addN 130851 130065 130852, .loadN 130854 130851,
                .addN 130851 130072 130854, .loadN 130855 130851, .addN 130855 130855 130001,
                .storeN 130851 130855]) c4 6 c6,
            WordsBounded W c6 ∧
              PFr BCRG Am c4 c6 ∧
              c6.nmem = upd c4.nmem (g.base 42 + blk (lev j))
                (cntBelow (blkOf g.μ lev hl blk) j (blk (lev j)) + 1) ∧
              c6.nreg 130850 = j := by
            exec_block
            · rw [r65', h52]; omega
            · config_simp; rw [r72', r65', h52, mb']; omega
            · config_simp; rw [r72', r65', h52, mb', mc, r1']; omega
            · refine ⟨rfl, ‹_›, ⟨fun r hr => ?_, rfl, rfl, rfl, fun a ha => ?_⟩, ?_, ?_⟩
              · simp only; unfold BCRG at hr
                repeat (rw [auto Machine.upd_other])
              · config_simp; rw [r72', r65', h52, mb', Machine.upd_other _ _ _ (by simp only [hAm] at ha; omega)]
              · config_simp; rw [r72', r65', h52, mb', mc, r1']
              · config_simp; exact h50
          refine ⟨c6, k6 + 1, .ifLtN_true (by rw [h53, r1']; exact hp) e6, by omega, hw6, hf6,
            fun b hb => ?_, h50''⟩
          rw [hm6, Machine.upd_apply, cntBelow_succ, hbo]
          split_ifs with h1 h2 h2
          · rw [show b = blk (lev j) by omega]
          · omega
          · omega
          · rw [hf4.2.2.2.2 _ id]; exact hm3 b hb
        · rw [h53, r1'] at hp
          refine ⟨c4, 0 + 2, .ifLtN_false (by rw [h53, r1']; exact hp) (.skip hw4), by omega,
            hw4, PFr.refl c4, fun b hb => ?_, h50⟩
          rw [cntBelow_succ, show blkOf g.μ lev hl blk j = g.μ by unfold blkOf; rw [ite_eq_left (by have := hhl1 _ hlj; omega)], auto ite_eq_right, Nat.add_zero, hf4.2.2.2.2 _ id]
          exact hm3 b hb
      have e7 := Exec.addN (P := P) hw5 130850 130850 130001 (by rw [h50', hf5.1 _ (by unfold BCRG; omega), r1']; omega)
      have hf7 : PFr BCRG Am c5
          { c5 with nreg := upd c5.nreg 130850 (c5.nreg 130850 + c5.nreg 130001) } :=
          ⟨fun r hr => by
            simp only [Machine.upd_other _ _ _ (show r ≠ 130850 by
              grind)], rfl, rfl, rfl, fun a _ => rfl⟩
      refine ⟨_, k4 + (k5 + 1), e4 ;; e5 ;; e7, by omega, e7.wb_right, ?_, ?_,
        hf3.trans (((hf4.mono (fun r h => h) fun a h => h.elim).trans (hf5.trans hf7)).mono
          (fun r h => by simp only [BCRG, StDRG] at h ⊢; omega) fun a h => h), hm5⟩
      · simp only [Machine.upd_same]
        rw [h50', hf5.1 _ (by unfold BCRG; omega), r1']
      · simp only [Machine.upd_other _ _ _ (show (130011 : ℕ) ≠ 130850 by omega)]
        rw [hf5.1 _ (by unfold BCRG; omega), hf4.1 _ (by unfold BCRG; omega)]; exact hn3)
    (j₀ := 0) ⟨e2.wb_right, by simp [c2], hG2.rμ, f2, fun b hb => by
      rw [show c2.nmem = c1.nmem from rfl, hz1 b hb]; simp [cntBelow]⟩ (Nat.zero_le _)
  exact ⟨c', k1 + (1 + k), x1 ;; e2 ;; e, by omega, hw', hf', hm'⟩

theorem pfxS_exec
    (hcnt : ∀ b, b < g.μ → c.nmem (g.base 42 + b) = cntBelow f g.μ b) (hW : g.END ≤ W) :
    runs P W pfxS c (7 * g.μ + 4) c', WordsBounded W c' ∧
      PFr StDRG (fun a => g.base 42 ≤ a ∧ a < g.base 42 + g.μ) c c' ∧
      ∀ b, b < g.μ → c'.nmem (g.base 42 + b) = cntLt f g.μ b := by
  have hU := g.U_ge; have hE := g.END_eq; have b42 := g.base_eq 42
  unfold pfxS
  set Am : ℕ → Prop := fun a => g.base 42 ≤ a ∧ a < g.base 42 + g.μ with hAm
  obtain ⟨c1, k1, e1, hk1, hw1, h56, h57, hf1, hm1⟩ : runsEq P W (block [.constN 130856 0, .constN 130857 0]) c 2 c1,
    WordsBounded W c1 ∧
      c1.nreg 130856 = 0 ∧ c1.nreg 130857 = 0 ∧ PFr StDRG Am c c1 ∧ c1.nmem = c.nmem := by
    exec_block
    all_goals grind [PFr]
  obtain ⟨c', k, e, hk', hw', hi', hn', h57', hf', hm', -⟩ := auto forN (P := P) (W := W)
    (ri := 130856) (rn := 130011) (body := pfxBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130856 = j ∧ c'.nreg 130011 = g.μ ∧
      c'.nreg 130857 = cntLt f g.μ j ∧ PFr StDRG Am c c' ∧
      (∀ b, b < j → c'.nmem (g.base 42 + b) = cntLt f g.μ b) ∧
      (∀ b, j ≤ b → b < g.μ → c'.nmem (g.base 42 + b) = cntBelow f g.μ b))
    g.μ 5 _
    (fun j c2 hj ⟨hw2, hi2, hn2, ha2, hf2, hlo2, hhi2⟩ => by
      have_hG2
      have r72 := auto hG2.rbase 42
      have r1 := hG2.one
      have hsum : cntLt f g.μ (j + 1) = cntLt f g.μ j + cntBelow f g.μ j := by
        rw [← sum_cntBelow, ← sum_cntBelow, Finset.sum_range_succ]
      have hle := cntLt_le f g.μ (j + 1)
      exec_block
      all_goals grind [PFr]) ⟨hw1, h56, (hG.frame fun r hr => auto hf1.1 r).rμ, by rw [h57]; simp [cntLt], hf1, by grind⟩
    (Nat.zero_le _)
  exact_c_12
