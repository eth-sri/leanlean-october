module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterStageC2

/-!
# WP-I, part 51: stage C3 — the tables of the levels

With the shift `c = k' - 1 - ρ` (register `130838`), for every level `ℓ < μ`, writing
`t = (ℓ + c) % k'`: `LBOT[ℓ] = ℓ - t` (slot `37`), `LTOP[ℓ] = ℓ + (k' - 1) - t` (slot `38`),
`BLK[ℓ] = (ℓ + c) / k'` (slot `35`), `HL[ℓ] = 1` iff `t = k' - 1` (slot `36`).
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {g : GV} {c2 c : Config} {j cs rho : ℕ}

/-- The four table entries of the level `ℓ`. -/
def lvStore : Stmt := block [.addN 130843 130067 130840, .subN 130844 130840 130841,
  .storeN 130843 130844, .addN 130843 130068 130840, .addN 130844 130840 130839,
  .subN 130844 130844 130841, .storeN 130843 130844, .addN 130843 130065 130840,
  .storeN 130843 130842, .addN 130843 130066 130840]

/-- One level. -/
def lvBody : Stmt := lvStore ;;
  .ifLtN 130841 130839 (.instr (.storeN 130843 130009)) (.instr (.storeN 130843 130001)) ;;
  .instr (.addN 130841 130841 130001) ;;
  .ifLtN 130841 130015 .skip (block [.constN 130841 0, .addN 130842 130842 130001]) ;;
    .instr (.addN 130840 130840 130001)

/-- **The level tables.** -/
def lvS : Stmt := block [.subN 130839 130015 130001, .subN 130838 130839 130836,
  .constN 130840 0, .copyN 130841 130838, .constN 130842 0] ;; .whileLtN 130840 130011 lvBody

/-- The registers of the level step. -/
def LVRG (r : ℕ) : Prop := 130840 ≤ r ∧ r ≤ 130844

attribute [grind =] LVRG

/-- The memory of the level tables. -/
def LvMem (g : GV) (a : ℕ) : Prop := g.base 35 ≤ a ∧ a < g.base 39

/-- The table entries of the level `l` for the shift `c`. -/
def LvOK (g : GV) (m : ℕ → ℕ) (c l : ℕ) : Prop :=
  m (g.base 37 + l) = l - (l + c) % g.k' ∧
  m (g.base 38 + l) = l + (g.k' - 1) - (l + c) % g.k' ∧
  m (g.base 35 + l) = (l + c) / g.k' ∧
  m (g.base 36 + l) = if (l + c) % g.k' < g.k' - 1 then 0 else 1

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
theorem lvBody_exec (hw2 : WordsBounded W c2) (hG2 : GR g c2)
    (hk : 0 < g.k') (hkμ : g.k' ≤ g.μ) (hj : j < g.μ) (hc : cs < g.k')
    (h40 : c2.nreg 130840 = j) (h41 : c2.nreg 130841 = (j + cs) % g.k')
    (h42 : c2.nreg 130842 = (j + cs) / g.k') (h39 : c2.nreg 130839 = g.k' - 1)
    (hW : g.END ≤ W) :
    runs P W lvBody c2 20 c', WordsBounded W c' ∧
      PFr LVRG (LvMem g) c2 c' ∧ c'.nreg 130840 = j + 1 ∧
      c'.nreg 130841 = (j + 1 + cs) % g.k' ∧ c'.nreg 130842 = (j + 1 + cs) / g.k' ∧
      LvOK g c'.nmem cs j ∧
      (∀ a, a ≠ g.base 37 + j → a ≠ g.base 38 + j → a ≠ g.base 35 + j → a ≠ g.base 36 + j →
        c'.nmem a = c2.nmem a) := by
  have_hU_2
  have b35 := g.base_eq 35; have b36 := g.base_eq 36; have b37 := g.base_eq 37
  have b38 := g.base_eq 38; have b39 := g.base_eq 39
  have r65 := auto hG2.rbase 35; have r66 := auto hG2.rbase 36
  have r67 := auto hG2.rbase 37; have r68 := auto hG2.rbase 38
  have rk := hG2.rk'
  have ht : (j + cs) % g.k' < g.k' := Nat.mod_lt _ hk
  have hb : (j + cs) / g.k' ≤ j + cs := Nat.div_le_self _ _
  obtain ⟨hmod, hdiv⟩ := mod_succ_step hk (j + cs)
  rw [show j + cs + 1 = j + 1 + cs by omega] at hmod hdiv
  unfold lvBody
  -- the stores
  obtain ⟨c3, k3, e3, hk3, hw3, hf3, hm3, h43, h40', h41', h42', h39', h1', h0', hk'⟩ :
      runsEq P W lvStore c2 10 c3, WordsBounded W c3 ∧
      PFr LVRG (LvMem g) c2 c3 ∧
      c3.nmem = upd (upd (upd c2.nmem (g.base 37 + j) (j - (j + cs) % g.k'))
        (g.base 38 + j) (j + (g.k' - 1) - (j + cs) % g.k')) (g.base 35 + j) ((j + cs) / g.k') ∧
      c3.nreg 130843 = g.base 36 + j ∧ c3.nreg 130840 = j ∧
      c3.nreg 130841 = (j + cs) % g.k' ∧ c3.nreg 130842 = (j + cs) / g.k' ∧
      c3.nreg 130839 = g.k' - 1 ∧ c3.nreg 130001 = 1 ∧ c3.nreg 130009 = 0 ∧
      c3.nreg 130015 = g.k' := by
    exec_block
    all_goals try (config_simp; simp only [r65, r66, r67, r68, h40, h41, h39]; omega)
    refine ⟨rfl, ‹_›, ⟨fun r hr => ?_, rfl, rfl, rfl, fun a ha => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · simp only; unfold LVRG at hr
      repeat (rw [auto Machine.upd_other])
    · unfold LvMem at ha
      grind
    all_goals (config_simp; simp only [r65, r66, r67, r68, h40, h41, h39, h42, hG2.one, hG2.zero, rk])
  -- the light flag
  set hl := if (j + cs) % g.k' < g.k' - 1 then 0 else 1 with hhl
  obtain ⟨c4, k4, e4, hk4, hw4, hf4, hm4, hr4⟩ : runs P W (.ifLtN 130841 130839 (.instr (.storeN 130843 130009)) (.instr (.storeN 130843 130001))) c3 3 c4,
    WordsBounded W c4 ∧ PFr LVRG (LvMem g) c3 c4 ∧
      c4.nmem = upd c3.nmem (g.base 36 + j) hl ∧ c4.nreg = c3.nreg := by
    by_cases hp : c3.nreg 130841 < c3.nreg 130839
    · have e := Exec.storeN (P := P) hw3 130843 130009
      refine ⟨_, 1 + 1, .ifLtN_true hp e, by omega, e.wb_right,
        ⟨by grind, rfl, rfl, rfl, fun a ha => ?_⟩, ?_⟩
      · simp only; rw [h43, Machine.upd_other _ _ _ (by unfold LvMem at ha; omega)]
      grind
    · have e := Exec.storeN (P := P) hw3 130843 130001
      refine ⟨_, 1 + 2, .ifLtN_false hp e, by omega, e.wb_right,
        ⟨by grind, rfl, rfl, rfl, fun a ha => ?_⟩, ?_⟩
      · simp only; rw [h43, Machine.upd_other _ _ _ (by unfold LvMem at ha; omega)]
      grind
  -- the step of the residue
  have e5 := auto Exec.addN (P := P) hw4 130841 130841 130001
  set c5 := { c4 with nreg := upd c4.nreg 130841 (c4.nreg 130841 + c4.nreg 130001) } with hc5
  have h5t : c5.nreg 130841 = (j + cs) % g.k' + 1 := by grind
  have h5r : keeps c5 c3 [130841] := by grind
  obtain ⟨c6, k6, e6, hk6, hw6, hm6, h6t, h6b, h6r, h6rr, h6rm, h6o⟩ : runs P W (.ifLtN 130841 130015 .skip (block [.constN 130841 0, .addN 130842 130842 130001])) c5 4 c6,
    WordsBounded W c6 ∧ c6.nmem = c5.nmem ∧ c6.nreg 130841 = (j + 1 + cs) % g.k' ∧
      c6.nreg 130842 = (j + 1 + cs) / g.k' ∧
      keeps c6 c5 [130841, 130842] ∧ sameRest c6 c5 := by
    by_cases hp : c5.nreg 130841 < c5.nreg 130015
    · rwd [h5t, h5r, hk'] at hp
      refine ⟨c5, 0 + 1, auto .ifLtN_true _ (.skip e5.wb_right),
        by omega, e5.wb_right, rfl, ?_, ?_, by omega, rfl, rfl, rfl⟩
      all_goals grind
    · have e7 := auto Exec.constN (P := P) e5.wb_right 130841 0
      have e8 := auto Exec.addN (P := P) e7.wb_right 130842 130842 130001
      refine ⟨_, (1 + (1 + 0)) + 2, .ifLtN_false hp (e7 ;; e8 ;; .skip e8.wb_right),
        by omega, e8.wb_right, rfl, ?_, ?_, by grind, rfl, rfl, rfl⟩
      all_goals grind
  have h6l : c6.nreg 130840 = j := by grind
  have h61 : c6.nreg 130001 = 1 := by grind
  have e9 := Exec.addN (P := P) hw6 130840 130840 130001 (by grind)
  have hmfin : ({ c6 with nreg := upd c6.nreg 130840 (c6.nreg 130840 + c6.nreg 130001) } :
      Config).nmem = upd c3.nmem (g.base 36 + j) hl := by
    grind
  refine ⟨_, k3 + (k4 + (1 + (k6 + 1))), e3 ;; e4 ;; e5 ;; e6 ;; e9, by omega,
    e9.wb_right, hf3.trans (hf4.trans ⟨fun r hr => ?_, h6rr, h6rm, h6o, fun a ha => ?_⟩), ?_, ?_, ?_,
    ?_, fun a h1 h2 h3 h4 => ?_⟩
  · grind
  · grind
  · grind
  · exact h6t
  · exact h6b
  · rw [hmfin]
    refine_script_2
    · rw [auto Machine.upd_other, hm3, auto Machine.upd_other,
        auto Machine.upd_other, Machine.upd_same]
    · rw [auto Machine.upd_other, hm3, auto Machine.upd_other,
        Machine.upd_same]
    · rwd [Machine.upd_other, hm3, Machine.upd_same]
    grind
  · rw [hmfin, auto Machine.upd_other, hm3, auto Machine.upd_other,
      auto Machine.upd_other, Machine.upd_other _ _ _ h1]

theorem lvS_exec (hw : WordsBounded W c) (hG : GR g c) (hk : 0 < g.k')
    (hkμ : g.k' ≤ g.μ) (hrho : c.nreg 130836 = rho) (hrk : rho < g.k')
    (hW : g.END ≤ W) :
    runs P W lvS c (22 * g.μ + 7) c', WordsBounded W c' ∧
      PFr StCRG (LvMem g) c c' ∧ c'.nreg 130838 = g.k' - 1 - rho ∧
      ∀ l, l < g.μ → LvOK g c'.nmem (g.k' - 1 - rho) l := by
  have hU := g.U_ge; set cs := g.k' - 1 - rho with hcs
  have hc : cs < g.k' := by omega
  unfold lvS
  obtain ⟨c1, k1, e1, hk1, hw1, h39, h38, h40, h41, h42, hf1⟩ : runsEq P W (block [.subN 130839 130015 130001, .subN 130838 130839 130836, .constN 130840 0,
        .copyN 130841 130838, .constN 130842 0]) c 5 c1,
    WordsBounded W c1 ∧
      c1.nreg 130839 = g.k' - 1 ∧ c1.nreg 130838 = cs ∧ c1.nreg 130840 = 0 ∧
      c1.nreg 130841 = (0 + cs) % g.k' ∧ c1.nreg 130842 = (0 + cs) / g.k' ∧
      PFr StCRG (LvMem g) c c1 := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩
    · config_simp; rw [hG.rk', hG.one]
    · config_simp; rw [hG.rk', hG.one, hrho]
    · config_simp
    · config_simp; rw [hG.rk', hG.one, hrho, Nat.mod_eq_of_lt hc]
    · config_simp; rw [Nat.div_eq_of_lt hc]
    · simp only; unfold StCRG at hr
      repeat (rw [auto Machine.upd_other])
  obtain ⟨c', k, e, hk', hw', hi', hn', h41', h42', h39', h38', hf', hm'⟩ := auto forN (W := W)
    (ri := 130840) (rn := 130011)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130840 = j ∧ c'.nreg 130011 = g.μ ∧
      c'.nreg 130841 = (j + cs) % g.k' ∧ c'.nreg 130842 = (j + cs) / g.k' ∧
      c'.nreg 130839 = g.k' - 1 ∧ c'.nreg 130838 = cs ∧ PFr StCRG (LvMem g) c c' ∧
      ∀ l, l < j → LvOK g c'.nmem cs l)
    g.μ 20 _
    (fun j c2 hj ⟨hw2, hi2, hn2, ht2, hb2, h392, h382, hf2, hm2⟩ => by
      obtain ⟨c3, k3, e3, hk3, hw3, hf3, h40', h41', h42', hok⟩ :=
        auto lvBody_exec (P := P) hw2 (hG.frame fun r hr => auto hf2.1 r)
      refine ⟨c3, k3, e3, hk3, hw3, h40', by rw [auto hf3.1]; omega,
        h41', h42', by rw [auto hf3.1]; omega,
        by rw [auto hf3.1]; omega,
        hf2.trans (auto hf3.mono),
        fun l hl => ?_⟩
      rcases Nat.lt_or_ge l j with h | h
      · have b35 := g.base_eq 35; have b36 := g.base_eq 36; have b37 := g.base_eq 37
        have b38 := g.base_eq 38
        grind [LvOK]
      grind) ⟨hw1, h40, (hG.frame fun r hr => auto hf1.1 r).rμ, h41, h42, h39, h38, hf1, by omega⟩ (Nat.zero_le _)
  exact ⟨c', k1 + k, e1 ;; e, by omega, hw', hf', h38', hm'⟩
