module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterStageB2S

/-!
# WP-I, part 49: stage C1 — the halving table, the powers of two and the residues

* `halfS`: `HALF[w] = w / 2` for `w ≤ μ` (slot `39`);
* `powS`: `POW[j] = 2 ^ j` for `j < L` (slot `40`);
* `resS`: `RES[ℓ] = ℓ % k'` for `ℓ < μ` (slot `33`).

Registers `130820 … 130831`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {g : GV} {c : Config}

/-- The registers of stage C. -/
def StCRG (r : ℕ) : Prop := (130150 ≤ r ∧ r ≤ 130154) ∨ (130820 ≤ r ∧ r ≤ 130869)

/-- The registers of the halving step. -/
def HRG (r : ℕ) : Prop := 130820 ≤ r ∧ r ≤ 130823

attribute [grind =] StCRG HRG

/-- One entry of the halving table. -/
def halfBody : Stmt := block [.addN 130823 130069 130820, .storeN 130823 130821] ;;
  .ifLtN 130822 130001 (.instr (.constN 130822 1))
    (block [.constN 130822 0, .addN 130821 130821 130001]) ;;
    .instr (.addN 130820 130820 130001)

/-- **The halving table.** -/
def halfS : Stmt := block [.constN 130820 0, .constN 130821 0, .constN 130822 0,
  .addN 130824 130011 130001] ;; .whileLtN 130820 130824 halfBody

/-- One power of two. -/
def powBody : Stmt := block [.addN 130827 130070 130825, .storeN 130827 130826,
  .addN 130826 130826 130826, .addN 130825 130825 130001]

/-- **The powers of two.** -/
def powS : Stmt := block [.constN 130825 0, .constN 130826 1] ;;
  .whileLtN 130825 130017 powBody

/-- One residue. -/
def resBody : Stmt := block [.addN 130830 130063 130828, .storeN 130830 130829,
  .addN 130829 130829 130001] ;;
  .ifLtN 130829 130015 .skip (.instr (.constN 130829 0)) ;;
    .instr (.addN 130828 130828 130001)

/-- **The residues.** -/
def resS : Stmt := block [.constN 130828 0, .constN 130829 0] ;;
  .whileLtN 130828 130011 resBody

section proofs

variable {P : Polygon} {W : ℕ}

theorem halfS_exec (hw : WordsBounded W c) (hG : GR g c)
    (hW : g.END ≤ W) :
    runs P W halfS c (11 * g.μ + 20) c', WordsBounded W c' ∧
      PFr StCRG (fun a => g.base 39 ≤ a ∧ a < g.base 39 + (g.μ + 1)) c c' ∧
      ∀ w, w ≤ g.μ → c'.nmem (g.base 39 + w) = w / 2 := by
  have hU := g.U_ge; have hE := g.END_eq; have b39 := g.base_eq 39
  unfold halfS
  obtain ⟨c1, k1, e1, hk1, hw1, h20, h21, h22, h24, hf1⟩ : runsEq P W (block [.constN 130820 0, .constN 130821 0, .constN 130822 0, .addN 130824 130011 130001]) c 4 c1,
    WordsBounded W c1 ∧ c1.nreg 130820 = 0 ∧ c1.nreg 130821 = 0 ∧
      c1.nreg 130822 = 0 ∧ c1.nreg 130824 = g.μ + 1 ∧
      PFr StCRG (fun a => g.base 39 ≤ a ∧ a < g.base 39 + (g.μ + 1)) c c1 := by
    exec_block
    all_goals try (config_simp; rw [hG.rμ, hG.one]; omega)
    all_goals try omega
    refine ⟨rfl, ‹_›, by config_simp, by config_simp, by config_simp,
      by config_simp; rw [hG.rμ, hG.one], ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩
    simp only; unfold StCRG at hr
    repeat (rw [auto Machine.upd_other])
  obtain ⟨c', k, e, hk, hw', hi', hn', h21', h22', hf', hm'⟩ := forN (P := P) (W := W)
    (ri := 130820) (rn := 130824) (body := halfBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130820 = j ∧ c'.nreg 130824 = g.μ + 1 ∧
      c'.nreg 130821 = j / 2 ∧ c'.nreg 130822 = j % 2 ∧
      PFr StCRG (fun a => g.base 39 ≤ a ∧ a < g.base 39 + (g.μ + 1)) c c' ∧
      ∀ w, w < j → c'.nmem (g.base 39 + w) = w / 2)
    (g.μ + 1) 7 (by grind)
    (fun j c2 hj ⟨hw2, hi2, hn2, hh2, hp2, hf2, hm2⟩ => by
      have_hG2
      have r69 := auto hG2.rbase 39
      have r1 := hG2.one
      set Am : ℕ → Prop := fun a => g.base 39 ≤ a ∧ a < g.base 39 + (g.μ + 1) with hAm
      obtain ⟨c3, k3, e3, hk3, hw3, hf3, hm3, h20, h21, h22, h1⟩ : runsEq P W (block [.addN 130823 130069 130820, .storeN 130823 130821]) c2 2 c3,
        WordsBounded W c3 ∧ PFr HRG Am c2 c3 ∧
          c3.nmem = upd c2.nmem (g.base 39 + j) (j / 2) ∧
          c3.nreg 130820 = j ∧ c3.nreg 130821 = j / 2 ∧ c3.nreg 130822 = j % 2 ∧
          c3.nreg 130001 = 1 := by
        exec_block
        all_goals grind [PFr]
      -- the parity step
      obtain ⟨c4, k4, e4, hk4, hw4, hf4, hm4, h20'⟩ : runs P W (.ifLtN 130822 130001 (.instr (.constN 130822 1))
            (block [.constN 130822 0, .addN 130821 130821 130001])) c3 4 c4,
        WordsBounded W c4 ∧ PFr HRG Am c3 c4 ∧ c4.nmem = c3.nmem ∧ c4.nreg 130820 = j ∧
          c4.nreg 130821 = (j + 1) / 2 ∧ c4.nreg 130822 = (j + 1) % 2 ∧
          c4.nreg 130001 = 1 := by
        by_cases hp : c3.nreg 130822 < c3.nreg 130001
        · have e := auto Exec.constN (P := P) hw3 130822 1
          rw [h22, h1] at hp
          refine ⟨_, 1 + 1, auto .ifLtN_true, by omega, e.wb_right,
            ⟨by grind, rfl, rfl, rfl, by grind⟩, rfl, ?_, ?_, ?_, ?_⟩
          all_goals grind
        · rw [h22, h1] at hp
          obtain ⟨c5, k5, e5, hk5, hw5, hf5, hm5, h5a, h5b, h5c, h5d⟩ : runsEq P W (block [.constN 130822 0, .addN 130821 130821 130001]) c3 2 c5,
            WordsBounded W c5 ∧ PFr HRG Am c3 c5 ∧ c5.nmem = c3.nmem ∧
              c5.nreg 130820 = j ∧ c5.nreg 130821 = (j + 1) / 2 ∧ c5.nreg 130822 = (j + 1) % 2 ∧
              c5.nreg 130001 = 1 := by
            exec_block
            all_goals grind [PFr]
          exact ⟨c5, k5 + 2, auto .ifLtN_false, by omega, hw5, hf5, hm5,
            h5a, h5b, h5c, h5d⟩
      have e6 := auto Exec.addN (P := P) hw4 130820 130820 130001
      have hf6 : PFr HRG Am c4 { c4 with nreg := upd c4.nreg 130820 (c4.nreg 130820 +
          c4.nreg 130001) } := ⟨by grind, rfl, rfl, rfl, by grind⟩
      refine ⟨_, k3 + (k4 + 1), e3 ;; e4 ;; e6, by omega, e6.wb_right, ?_, ?_, ?_, ?_,
        hf2.trans (auto (hf3.trans (hf4.trans hf6)).mono), fun w hw => ?_⟩
      · grind
      · rw [auto (hf3.trans (hf4.trans hf6)).1 130824]; omega
      · grind
      · grind
      · rw [hm4, hm3, Machine.upd_apply]
        grind)
    (j₀ := 0) ⟨hw1, h20, h24, by rw [h21], by rw [h22], hf1, fun w hw => by omega⟩
    (Nat.zero_le _)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw', hf', by grind⟩

/-- The residue after a step. -/
theorem mod_succ_step {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (j + 1) % k = (if j % k + 1 < k then j % k + 1 else 0) ∧
    (j + 1) / k = (if j % k + 1 < k then j / k else j / k + 1) := by
  have h := Nat.div_add_mod j k
  have hr := Nat.mod_lt j hk
  by_cases h1 : j % k + 1 < k
  · rw [ite_eq_left h1, ite_eq_left h1]
    have e : j + 1 = (j % k + 1) + k * (j / k) := by omega
    constructor
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · rw [e, auto Nat.add_mul_div_left, Nat.div_eq_of_lt h1]; omega
  · rw [ite_eq_right h1, ite_eq_right h1]
    have e : j + 1 = k * (j / k + 1) := by grind
    constructor
    · rw [e, Nat.mul_mod_right]
    · rw [e, Nat.mul_div_cancel_left _ hk]

section
variable (hw : WordsBounded W c) (hG : GR g c)
include hw hG

theorem powS_exec
    (hW : g.END ≤ W) :
    runs P W powS c (6 * g.L + 4) c', WordsBounded W c' ∧
      PFr StCRG (fun a => g.base 40 ≤ a ∧ a < g.base 40 + g.L) c c' ∧
      ∀ j, j < g.L → c'.nmem (g.base 40 + j) = 2 ^ j := by
  have hE := g.END_eq; have b40 := g.base_eq 40
  have hPU := g.P_le_U; have hLU := g.L_le_U
  unfold powS
  obtain ⟨c1, k1, e1, hk1, hw1, h25, h26, hf1⟩ : runsEq P W (block [.constN 130825 0, .constN 130826 1]) c 2 c1,
    WordsBounded W c1 ∧
      c1.nreg 130825 = 0 ∧ c1.nreg 130826 = 1 ∧
      PFr StCRG (fun a => g.base 40 ≤ a ∧ a < g.base 40 + g.L) c c1 := by
    exec_block
    all_goals grind [PFr]
  obtain ⟨c', k, e, hk, hw', hi', hn', h26', hf', hm'⟩ := auto forN (P := P) (W := W)
    (ri := 130825) (rn := 130017) (body := powBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130825 = j ∧ c'.nreg 130017 = g.L ∧
      c'.nreg 130826 = 2 ^ j ∧
      PFr StCRG (fun a => g.base 40 ≤ a ∧ a < g.base 40 + g.L) c c' ∧
      ∀ i, i < j → c'.nmem (g.base 40 + i) = 2 ^ i)
    g.L 4 _
    (fun j c2 hj ⟨hw2, hi2, hn2, hp2, hf2, hm2⟩ => by
      have_hG2
      have r70 := auto hG2.rbase 40
      have r1 := hG2.one
      have hpj : 2 ^ (j + 1) ≤ 2 ^ g.L := auto Nat.pow_le_pow_right
      exec_block
      all_goals grind [PFr]) ⟨hw1, h25, (hG.frame fun r hr => auto hf1.1 r).rL, by rw [h26]; rfl, hf1, fun i hi => by omega⟩ (Nat.zero_le _)
  exact_c_12

/-- The registers of the residue step. -/
def RRG (r : ℕ) : Prop := 130828 ≤ r ∧ r ≤ 130830

attribute [grind =] RRG

theorem resS_exec (hk : 0 < g.k')
    (hkμ : g.k' ≤ g.μ) (hW : g.END ≤ W) :
    runs P W resS c (9 * g.μ + 4) c', WordsBounded W c' ∧
      PFr StCRG (fun a => g.base 33 ≤ a ∧ a < g.base 33 + g.μ) c c' ∧
      ∀ l, l < g.μ → c'.nmem (g.base 33 + l) = l % g.k' := by
  have hU := g.U_ge; have hE := g.END_eq; have b33 := g.base_eq 33
  unfold resS
  obtain ⟨c1, k1, e1, hk1, hw1, h28, h29, hf1⟩ : runsEq P W (block [.constN 130828 0, .constN 130829 0]) c 2 c1,
    WordsBounded W c1 ∧
      c1.nreg 130828 = 0 ∧ c1.nreg 130829 = 0 ∧
      PFr StCRG (fun a => g.base 33 ≤ a ∧ a < g.base 33 + g.μ) c c1 := by
    exec_block
    all_goals grind [PFr]
  obtain ⟨c', k, e, hk', hw', hi', hn', h29', hf', hm'⟩ := auto forN (W := W)
    (ri := 130828) (rn := 130011) (body := resBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130828 = j ∧ c'.nreg 130011 = g.μ ∧
      c'.nreg 130829 = j % g.k' ∧
      PFr StCRG (fun a => g.base 33 ≤ a ∧ a < g.base 33 + g.μ) c c' ∧
      ∀ l, l < j → c'.nmem (g.base 33 + l) = l % g.k')
    g.μ 7 _
    (fun j c2 hj ⟨hw2, hi2, hn2, hr2, hf2, hm2⟩ => by
      have_hG2
      have r63 := auto hG2.rbase 33
      have r1 := hG2.one
      have rk := hG2.rk'
      have hrl : j % g.k' < g.k' := Nat.mod_lt _ hk
      obtain ⟨hmod, -⟩ := mod_succ_step hk j
      set Am : ℕ → Prop := fun a => g.base 33 ≤ a ∧ a < g.base 33 + g.μ with hAm
      obtain ⟨c3, k3, e3, hk3, hw3, hf3, hm3, h28, h29, h1, hk3'⟩ : runsEq P W (block [.addN 130830 130063 130828, .storeN 130830 130829, .addN 130829 130829 130001]) c2 3 c3,
        WordsBounded W c3 ∧ PFr RRG Am c2 c3 ∧
          c3.nmem = upd c2.nmem (g.base 33 + j) (j % g.k') ∧
          c3.nreg 130828 = j ∧ c3.nreg 130829 = j % g.k' + 1 ∧
          c3.nreg 130001 = 1 ∧ c3.nreg 130015 = g.k' := by
        exec_block
        all_goals grind [PFr]
      obtain ⟨c4, k4, e4, hk4, hw4, hf4, hm4, h28'⟩ : runs P W (.ifLtN 130829 130015 .skip (.instr (.constN 130829 0))) c3 3 c4,
        WordsBounded W c4 ∧ PFr RRG Am c3 c4 ∧ c4.nmem = c3.nmem ∧ c4.nreg 130828 = j ∧
          c4.nreg 130829 = (j + 1) % g.k' ∧ c4.nreg 130001 = 1 := by
        by_cases hp : c3.nreg 130829 < c3.nreg 130015
        · refine ⟨c3, 0 + 1, .ifLtN_true hp (.skip hw3), by omega, hw3, PFr.refl c3, rfl, h28,
            ?_, h1⟩
          grind
        · have e := auto Exec.constN (P := P) hw3 130829 0
          refine ⟨_, 1 + 2, .ifLtN_false hp e, by omega, e.wb_right,
            ⟨by grind, rfl, rfl, rfl, by grind⟩, rfl, ?_, ?_, ?_⟩
          all_goals grind
      have e6 := auto Exec.addN (P := P) hw4 130828 130828 130001
      have hf6 : PFr RRG Am c4 { c4 with nreg := upd c4.nreg 130828 (c4.nreg 130828 +
          c4.nreg 130001) } := ⟨by grind, rfl, rfl, rfl, by grind⟩
      refine ⟨_, k3 + (k4 + 1), e3 ;; e4 ;; e6, by omega, e6.wb_right, ?_, ?_, ?_,
        hf2.trans (auto (hf3.trans (hf4.trans hf6)).mono), fun l hl => ?_⟩
      · grind
      · rw [auto (hf3.trans (hf4.trans hf6)).1 130011]; omega
      · grind
      · rw [hm4, hm3, Machine.upd_apply]
        grind) ⟨hw1, h28, (hG.frame fun r hr => auto hf1.1 r).rμ, by rw [h29]; simp, hf1, fun l hl => by omega⟩ (Nat.zero_le _)
  exact_c_12
