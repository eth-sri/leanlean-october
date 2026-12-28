module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterStageC1

/-!
# WP-I, part 50: stage C2 — the residue counts and the lightest residue

* `cntS`: `RCNT[r] = #{v < μ : LEV[v] % k' = r}` (slot `34`, after a zero fill of `k'` cells);
* `argS`: `ρ` (register `130836`) with `RCNT[ρ]` least among `RCNT[0 … k')`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {g : GV} {c : Config} {lev cnt : ℕ → ℕ}

/-- One vertex of the count: `RCNT[RES[LEV[v]]] += 1`. -/
def rcBody : Stmt := block [.addN 130832 130033 130831, .loadN 130832 130832,
  .addN 130832 130063 130832, .loadN 130832 130832, .addN 130832 130064 130832,
  .loadN 130833 130832, .addN 130833 130833 130001, .storeN 130832 130833,
  .addN 130831 130831 130001]

/-- **The residue counts.** -/
def rcS : Stmt := fillWith 130064 130015 130009 ;;
  .instr (.constN 130831 0) ;; .whileLtN 130831 130011 rcBody

/-- The number of vertices below `j` whose value `f` is `r`. -/
noncomputable def cntBelow (f : ℕ → ℕ) (j r : ℕ) : ℕ :=
  ((Finset.range j).filter fun v => f v = r).card

section
variable (f : ℕ → ℕ) (j r : ℕ)

theorem cntBelow_succ :
    cntBelow f (j + 1) r = cntBelow f j r + if f j = r then 1 else 0 := by
  unfold cntBelow
  rw [Finset.range_add_one, Finset.filter_insert]
  grind

theorem cntBelow_le : cntBelow f j r ≤ j := by
  grind [cntBelow]

end

/-- One residue of the minimum search. -/
def argBody : Stmt := block [.addN 130837 130064 130834, .loadN 130837 130837] ;;
  .ifLtN 130837 130835 (block [.copyN 130835 130837, .copyN 130836 130834]) .skip ;;
    .instr (.addN 130834 130834 130001)

/-- **The lightest residue** `ρ` (register `130836`). -/
def argS : Stmt := block [.constN 130834 0, .addN 130835 130011 130001, .constN 130836 0] ;;
  .whileLtN 130834 130015 argBody

/-- The registers of the minimum search. -/
def ARG (r : ℕ) : Prop := 130834 ≤ r ∧ r ≤ 130837

attribute [grind =] ARG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c) (hG : GR g c) (hk : 0 < g.k') (hkμ : g.k' ≤ g.μ)
include hw hG hk hkμ

theorem rcS_exec
    (hlev : ∀ v, v < g.μ → c.nmem (g.base 3 + v) = lev v)
    (hlt : ∀ v, v < g.μ → lev v < g.μ)
    (hres : ∀ l, l < g.μ → c.nmem (g.base 33 + l) = l % g.k') (hW : g.END ≤ W) :
    runs P W rcS c (11 * g.μ + 5 * g.k' + 12) c', WordsBounded W c' ∧
      PFr StCRG (fun a => g.base 34 ≤ a ∧ a < g.base 34 + g.k') c c' ∧
      ∀ r, r < g.k' → c'.nmem (g.base 34 + r) = cntBelow (fun v => lev v % g.k') g.μ r := by
  have hU := g.U_ge; have hE := g.END_eq; have b33 := g.base_eq 33; have b34 := g.base_eq 34
  have b3 := g.base_eq 3
  unfold rcS
  obtain ⟨c1, k1, x1, hk1, hw1, hf1, hz1⟩ := auto fillWith_exec (P := P) hw hG.one
    (auto hG.rbase 34) hG.rk' hG.zero
  have e2 := auto Exec.constN (P := P) hw1 130831 0
  set c2 := { c1 with nreg := upd c1.nreg 130831 0 } with hc2
  have f2 : PFr StCRG (fun a => g.base 34 ≤ a ∧ a < g.base 34 + g.k') c c2 :=
    (hf1.mono (by grind) (by omega)).trans ⟨by grind, rfl, rfl, rfl, by grind⟩
  obtain ⟨c', k, e, hk', hw', hi', hn', hf', hm'⟩ := auto forN (P := P) (W := W)
    (ri := 130831) (rn := 130011) (body := rcBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130831 = j ∧ c'.nreg 130011 = g.μ ∧
      PFr StCRG (fun a => g.base 34 ≤ a ∧ a < g.base 34 + g.k') c c' ∧
      ∀ r, r < g.k' → c'.nmem (g.base 34 + r) = cntBelow (fun v => lev v % g.k') j r)
    g.μ 9 _
    (fun j c3 hj ⟨hw3, hi3, hn3, hf3, hm3⟩ => by
      have hG3 := hG.frame fun r hr => auto hf3.1 r
      have r33 := auto hG3.rbase 3
      have r63 := auto hG3.rbase 33
      have r64 := auto hG3.rbase 34
      have r1 := hG3.one
      have ml : c3.nmem (g.base 3 + j) = lev j := by
        grind [PFr]
      have mr : c3.nmem (g.base 33 + lev j) = lev j % g.k' := by
        grind [PFr]
      have hrk : lev j % g.k' < g.k' := Nat.mod_lt _ hk
      have hcle := cntBelow_le (fun v => lev v % g.k') j (lev j % g.k')
      exec_block
      · grind
      · grind
      · config_simp; rw [r64, r63, r33, hi3, ml, mr]; omega
      · grind
      · grind
      · refine ⟨le_refl _, ‹_›, by grind, by grind,
          hf3.trans ⟨by grind, rfl, rfl, rfl, by grind⟩, fun r hr => ?_⟩
        all_goals grind [cntBelow_succ])
    (j₀ := 0) ⟨e2.wb_right, by grind, by rw [(hG.frame fun r hr => auto f2.1 r).rμ], f2, fun r hr => by
      grind [cntBelow]⟩ (Nat.zero_le _)
  exact ⟨c', k1 + (1 + k), x1 ;; e2 ;; e, by omega, hw', hf', hm'⟩

theorem argS_exec
    (hcnt : ∀ r, r < g.k' → c.nmem (g.base 34 + r) = cnt r)
    (hcle : ∀ r, r < g.k' → cnt r ≤ g.μ) (hW : g.END ≤ W) :
    runs P W argS c (9 * g.k' + 5) c', WordsBounded W c' ∧
      PFr StCRG (fun _ => False) c c' ∧ c'.nreg 130836 < g.k' ∧
      ∀ r, r < g.k' → cnt (c'.nreg 130836) ≤ cnt r := by
  have hU := g.U_ge; have hE := g.END_eq; have b34 := g.base_eq 34
  unfold argS
  obtain ⟨c1, k1, e1, hk1, hw1, h34, h35, h36, hf1⟩ : runsEq P W (block [.constN 130834 0, .addN 130835 130011 130001, .constN 130836 0]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 130834 = 0 ∧ c1.nreg 130835 = g.μ + 1 ∧
      c1.nreg 130836 = 0 ∧ PFr StCRG (fun _ => False) c c1 := by
    exec_block
    all_goals try (config_simp; rw [hG.rμ, hG.one]; omega)
    all_goals try omega
    refine ⟨rfl, ‹_›, by config_simp, by config_simp; rw [hG.rμ, hG.one], by config_simp,
      ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩
    simp only; unfold StCRG at hr
    repeat (rw [auto Machine.upd_other])
  obtain ⟨c', k, e, hk', hw', hi', hn', hb', hr', hf'⟩ := auto forN (W := W)
    (ri := 130834) (rn := 130015) (body := argBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130834 = j ∧ c'.nreg 130015 = g.k' ∧
      ((j = 0 ∧ c'.nreg 130835 = g.μ + 1 ∧ c'.nreg 130836 = 0) ∨
        (0 < j ∧ c'.nreg 130836 < j ∧ c'.nreg 130835 = cnt (c'.nreg 130836))) ∧
      (∀ r, r < j → c'.nreg 130835 ≤ cnt r) ∧
      PFr StCRG (fun _ => False) c c')
    g.k' 7 _
    (fun j c2 hj ⟨hw2, hi2, hn2, hst2, hmin2, hf2⟩ => by
      have_hG2
      have r64 := auto hG2.rbase 34
      have r1 := hG2.one
      obtain ⟨c3, k3, e3, hk3, hw3, hf3, h37, h3⟩ : runsEq P W (block [.addN 130837 130064 130834, .loadN 130837 130837]) c2 2 c3,
        WordsBounded W c3 ∧ PFr ARG (fun _ => False) c2 c3 ∧ c3.nreg 130837 = cnt j ∧
          keeps c3 c2 [130837] := by
        exec_block
        all_goals grind [PFr]
      obtain ⟨c4, k4, e4, hk4, hw4, hf4, h4⟩ : runs P W (.ifLtN 130837 130835 (block [.copyN 130835 130837, .copyN 130836 130834]) .skip) c3 3 c4,
        WordsBounded W c4 ∧ PFr ARG (fun _ => False) c3 c4 ∧
          (c4.nreg 130834 = j ∧ ((0 < j + 1 ∧ c4.nreg 130836 < j + 1 ∧
            c4.nreg 130835 = cnt (c4.nreg 130836)) ∧
            ∀ r, r < j + 1 → c4.nreg 130835 ≤ cnt r)) := by
        by_cases hp : c3.nreg 130837 < c3.nreg 130835
        · obtain ⟨c5, k5, e5, hk5, hw5, hf5, h5a, h5b, h5c⟩ : runsEq P W (block [.copyN 130835 130837, .copyN 130836 130834]) c3 2 c5,
          WordsBounded W c5 ∧ PFr ARG (fun _ => False) c3 c5 ∧ c5.nreg 130835 = cnt j ∧
              c5.nreg 130836 = j ∧ c5.nreg 130834 = j := by
            exec_block
            grind [PFr]
          refine ⟨c5, k5 + 1, .ifLtN_true hp e5, by omega, hw5, hf5, h5c, by grind, fun r hr => ?_⟩
          rw [h5a]
          rwd [h37, h3] at hp
          rcases Nat.lt_or_ge r j with h | h
          · exact le_trans (le_of_lt hp) (hmin2 r h)
          · rw [show r = j by omega]
        · refine ⟨c3, 0 + 2, .ifLtN_false hp (.skip hw3), by omega, hw3, PFr.refl c3,
            by grind, ?_, by grind⟩
          all_goals grind
      have e6 := Exec.addN (P := P) hw4 130834 130834 130001 (by grind [PFr])
      have hf6 : PFr ARG (fun _ => False) c4
          { c4 with nreg := upd c4.nreg 130834 (c4.nreg 130834 + c4.nreg 130001) } :=
          ⟨by grind, rfl, rfl, rfl, by grind⟩
      refine ⟨_, k3 + (k4 + 1), e3 ;; e4 ;; e6, by omega, e6.wb_right, ?_, ?_, Or.inr ?_,
        ?_, hf2.trans (auto (hf3.trans (hf4.trans hf6)).mono)⟩
      · simp only [Machine.upd_same]
        rw [h4.1, auto hf4.1, auto h3, r1]
      · simp only [Machine.upd_other _ _ _ (show 130015 ≠ 130834 by omega)]
        rwa [hf4.1 _ (by unfold ARG; omega), auto h3]
      all_goals grind) ⟨hw1, h34, (hG.frame fun r hr => auto hf1.1 r).rk', Or.inl ⟨rfl, h35, h36⟩, fun r hr => by omega, hf1⟩
    (Nat.zero_le _)
  rcases hb' with h0 | ⟨-, hlt, heq⟩
  · exact by omega
  · exact ⟨c', k1 + k, e1 ;; e, by omega, hw', hf', hlt, by grind⟩
