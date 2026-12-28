module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuR6

/-!
# WP-M (E7-B, RAM part 21): the query of the interior cutter, executed

`queryC_exec`: after the set-up (`SEnv`, slots free), `queryC cu` answers with a list `ps` of at
most `4 G γ` pieces at the address in `150010`, above the entry allocator and below the final one;
the pieces are valid pieces of the interior walk (`PcV`) and form a path of unwrapped interior keys
from `e₁ + t₁` (the start of the query) to `e₁ + ee + t₂` (its end, `ee` the normalized offset).
-/

namespace Chazelle.Core.IOrc

open Machine Programs SignK WalkKey
open ShootCut (Pc KPath)

@[expose] public section

set_option maxRecDepth 20000 in
theorem costC_one {k₂ k₃ lg Gg cl : ℕ} (h2 : k₂ = 5) (h3 : k₃ ≤ 2 * Gg + 1204 * lg + 2600)
    (hl : lg ≤ cl + 1) : k₂ + k₃ + 1 ≤ 4 * Gg + 2408 * (cl + 1) + 5300 := by omega

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

set_option hygiene false

local macro "rw_g₃" : tactic => `(tactic| (
    rw [g₃ _ (by norm_num) (by norm_num) (by decide), auto bandSet]; omega))

/-- **The query of the interior cutter.** -/
theorem queryC_exec {cu : Stmt} {G H : ℕ → ℕ}
    (hcu : CutterOK cu oracleBands G H O.gradeCtx OkModel) (c : Config) (hw : WordsBounded W c)
    (hS : SEnv P W O s c) (hfree : ∀ j, j < 4 → c.nreg (170200 + 5 * j) = 0)
    (q : QFacts P.sheared s.e₁ s.h₁ s.e₂ s.h₂)
    (hwt : P.sheared.interiorModel.arcWt (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
      (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩) ≤ s.γ)
    (hroom : c.nreg ALLOC + (172 * G s.γ + 2408 * (Nat.clog 2 s.γ + 1) + 6300) ≤ W) :
    ∃ (c' : Config) (k : ℕ) (ps : List Pc), Exec P W (queryC cu) c c' k ∧
      k ≤ 172 * G s.γ + 2408 * (Nat.clog 2 s.γ + 1) + 6300 ∧
      ps ≠ [] ∧ ps.length ≤ 4 * G s.γ ∧
      c.nreg ALLOC ≤ c'.nreg 150010 ∧ c'.nmem (c'.nreg 150010) = ps.length ∧
      c'.nreg 150010 + 1 + 7 * ps.length ≤ c'.nreg ALLOC ∧
      (∀ j (hj : j < ps.length), rdPc c'.nmem (c'.nreg 150010) j = ps[j]'hj) ∧
      KPath P.sheared.interiorModel P.sheared P.sheared.n
        ((s.e₁ : ℝ) + P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩) ps
        ((s.e₁ : ℝ) + eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂) +
          P.sheared.interiorModel.param P.sheared ⟨s.e₂, s.h₂⟩) ∧
      (∀ pc ∈ ps, PcV P P.sheared.interiorModel c'.nmem (c'.nreg ALLOC) (H s.γ) pc) ∧
      Frame ioBands c c' k := by
  have_hQ_2
  have hn := hS.n3
  have_hW
  have_he1
  obtain ⟨hpS, hxy, hmod, heen, hee, hL1, hwtL⟩ := qplan q
  set x := P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩ with hx
  set ee := eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂) with heed
  set t₂ := P.sheared.interiorModel.param P.sheared ⟨s.e₂, s.h₂⟩ with ht₂
  set V0 : ℝ := (s.e₁ : ℝ) + ((0 : ℕ) : ℝ) + x with hV0
  set V1 : ℝ := (s.e₁ : ℝ) + ee + t₂ with hV1
  have f₁ : agreesOn r c₁ c, Bnorm r = false := F₁.1
  have_S₁_2
  have_hA₁
  have T₁ : SlotSt P (H s.γ) (G s.γ) s.e₁ V0 V0 0 c₁ := by
    refine ⟨?_, by grind, by grind, fun sl hsl => ?_⟩
    · rw [auto slotsOf_nil]; rfl
    · rw [auto slotsOf_nil] at hsl; grind
  have_bandSet
  have keepSet : ∀ {d d' : Config}, FrameB Bset d d' → SEnv P W O s d → SEnv P W O s d' :=
    fun F hS' => auto hS'.keep
  have keepSetT : ∀ {d d' : Config} {V : ℝ} {k : ℕ}, FrameB Bset d d' →
      SlotSt P (H s.γ) (G s.γ) s.e₁ V0 V k d → SlotSt P (H s.γ) (G s.γ) s.e₁ V0 V k d' :=
    fun F hT => auto hT.keep
  -- the branch
  have hbr : ∃ c₂ k₂, Exec P W (branchC cu) c₁ c₂ k₂ ∧
      k₂ ≤ 4 * G s.γ + 2408 * (Nat.clog 2 s.γ + 1) + 5300 ∧
      SlotSt P (H s.γ) (G s.γ) s.e₁ V0 V1 4 c₂ ∧ SEnv P W O s c₂ ∧ Frame ioBands c₁ c₂ k₂ := by
    unfold branchC
    by_cases hL : spanL ee (nh P.sheared s.e₂ s.h₂) + 1 ≤ P.sheared.n
    · -- one sub-query
      obtain ⟨hsub, hset, hwL⟩ := plan_one q hL
      rw [← heed] at hsub hwL
      obtain_c₂_5
      have_hA₂
      obtain ⟨c₃, k₃, e₃, hk₃, T₃, S₃, F₃, g₃⟩ := sqC_exec hcu c₂ e₂.wb_right (keepSet Fs S₁)
        (b33.trans S₁.r1) (b34.trans S₁.r2) (b35.trans a31) (b36.trans a30) (b37.trans a32)
        hsub (hwL ▸ hwt) (off := 0) (by rw [Nat.add_zero, Nat.mod_eq_of_lt q.he₁]) (b := 0) (by norm_num)
        (keepSetT Fs T₁) (by grind)
      rw [show (s.e₁ : ℝ) + ((0 : ℕ) : ℝ) + (ee : ℝ) + P.sheared.interiorModel.param P.sheared
          ⟨(s.e₁ + ee) % P.sheared.n, nh P.sheared s.e₂ s.h₂⟩ = V1 by
          rw [hmod, param_nh q.he₂]; grind] at T₃
      refine ⟨c₃, _, .ifLtN_true (by rw [a32, S₁.r10, ← hQ]; omega) (e₂ ;; e₃), auto costC_one, auto T₃.mono,
        S₃, auto ((frameIO_of_frameB (fun r h => bset_io h) Fs k₂).trans F₃).mono (by simp)⟩
    · -- two sub-queries
      push Not at hL
      obtain ⟨hsubA, hsubB, hset⟩ := auto plan_two
      rw [← heed] at hsubB
      have hnγ : P.n ≤ s.γ := by omega
      have hee2 : 2 ≤ ee := by omega
      obtain ⟨c₂, k₂, e₂, hk₂, b33, b34, b35, b36, b37, Fs⟩ := auto setTwoA_exec (P := P) c₁ e₁.wb_right
      have_hA₂
      have hlogA := auto log_le_clog_succ (L := 2) (γ := s.γ)
      obtain ⟨c₃, k₃, e₃, hk₃, T₃, S₃, F₃, g₃⟩ := sqC_exec hcu c₂ e₂.wb_right (keepSet Fs S₁) (u := s.e₁)
        (L := 2) (sh₀ := s.h₁) (ee := 2) (eh := 0)
        (b33.trans S₁.r1) (b34.trans S₁.r2) b35 b36 b37
        hsubA (by omega) (off := 0) (by rw [Nat.add_zero, Nat.mod_eq_of_lt q.he₁]) (b := 0)
        (by norm_num) (keepSetT Fs T₁) (by grind)
      -- the second sub-query
      have c31 : c₃.nreg 170031 = ee := by
        rw_g₃
      have c30 : c₃.nreg 170030 = nh P.sheared s.e₂ s.h₂ := by
        rw_g₃
      have c32 : c₃.nreg 170032 = spanL ee (nh P.sheared s.e₂ s.h₂) := by
        rw_g₃
      obtain ⟨c₄, k₄, e₄, hk₄, d33, d34, d35, d36, d37, Ft⟩ := setTwoB_exec (P := P) c₃
        e₃.wb_right S₃ he1
      have S₄ := keepSet Ft S₃
      have hA₄ : c₄.nreg ALLOC ≤ c.nreg ALLOC + k₃ := by
        rw [auto bandSet]
        grind
      have hLB : spanL ee (nh P.sheared s.e₂ s.h₂) - 2 ≤ s.γ := by
        omega
      have hlogB := log_le_clog_succ hsubB.h1 hLB
      rw [show (s.e₁ : ℝ) + ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + P.sheared.interiorModel.param
          P.sheared ⟨(s.e₁ + 2) % P.sheared.n, 0⟩ = (s.e₁ : ℝ) + ((2 : ℕ) : ℝ) +
          P.sheared.interiorModel.param P.sheared ⟨(s.e₁ + 2) % P.sheared.n, 0⟩ by
          grind] at T₃
      obtain ⟨c₅, k₅, e₅, hk₅, T₅, S₅, F₅, g₅⟩ := sqC_exec hcu c₄ e₄.wb_right S₄
        (u := (s.e₁ + 2) % P.sheared.n) (sh₀ := 0)
        (by grind) d34 (by omega) (by omega) (by omega)
        hsubB hLB (off := 2) rfl (b := 2) (by norm_num) (keepSetT Ft T₃)
        (by grind)
      rw [show (s.e₁ : ℝ) + ((2 : ℕ) : ℝ) + ((ee - 2 : ℕ) : ℝ) + P.sheared.interiorModel.param
          P.sheared ⟨((s.e₁ + 2) % P.sheared.n + (ee - 2)) % P.sheared.n, nh P.sheared s.e₂ s.h₂⟩ = V1 by
          rw [show ((s.e₁ + 2) % P.sheared.n + (ee - 2)) % P.sheared.n = s.e₂ by
              rw [Nat.mod_add_mod, show s.e₁ + 2 + (ee - 2) = s.e₁ + ee by omega, hmod], param_nh q.he₂, Nat.cast_sub hee2]; grind] at T₅
      refine ⟨c₅, _, .ifLtN_false (by rw [a32, S₁.r10, ← hQ]; omega) (e₂ ;; e₃ ;; e₄ ;; e₅),
        by omega, T₅, S₅,
        auto ((((frameIO_of_frameB (fun r h => bset_io h) Fs k₂).trans F₃).trans
          (frameIO_of_frameB (fun r h => bset_io h) Ft k₄)).trans F₅).mono (by simp)⟩
  obtain ⟨c₂, k₂, e₂, hk₂, T₂, S₂, F₂⟩ := hbr
  -- the assembly
  have hlen : ((slotsOf c₂ 4).flatMap (slotPcs c₂.nmem P.sheared.n)).length ≤ 4 * G s.γ := by
    have h1 := flat_len_le (m := c₂.nmem) (n := P.sheared.n) T₂.qG
    have : (slotsOf c₂ 4).length * G s.γ ≤ 4 * G s.γ := Nat.mul_le_mul_right _ (slotsOf_length (c := c₂) (k := 4))
    omega
  have hA₂ : c₂.nreg ALLOC ≤ c.nreg ALLOC + k₁ + k₂ := by
    grind
  obtain ⟨c₃, k₃, e₃, hk₃, d10, dO, dout, dA, F₃⟩ := asmC_exec (P := P) c₂ e₂.wb_right
    (n := P.sheared.n) (by rw [S₂.r10, hQ]) S₂.r11 rfl (by omega) T₂.ok T₂.bit
    (by omega)
  set ps := (slotsOf c₂ 4).flatMap (slotPcs c₂.nmem P.sheared.n) with hps
  obtain ⟨hkp, hv, hne⟩ := slotsOK_out T₂.ok
  have hlt : V0 < V1 := by
    rw [param_nh q.he₂] at hxy
    grind
  refine ⟨c₃, _, ps, e₁ ;; e₂ ;; e₃, by omega, hne (by
        intro h
        have hok := T₂.ok
        grind [SlotsOK]), hlen,
    by grind, by grind,
    by omega, fun j hj => ?_, ?_, fun pc hpc => (hv pc hpc).keep F₃.2.2.1 F₃.2.2.2.2.2.1,
    auto (((frameIO_of_frameB (B := Bnorm) (fun r hr => io_of_band (by simp only [Bnorm, Bk, Bool.or_eq_true, decide_eq_true_eq] at hr; omega)) F₁ k₁).trans F₂).trans F₃).mono (by simp)⟩
  · rw [d10]
    obtain ⟨h1, h2⟩ := slotPcs_fields (List.getElem_mem hj)
    exact rdPc_of_words (fun f hf => dout j hj f hf) h1 h2
  grind
