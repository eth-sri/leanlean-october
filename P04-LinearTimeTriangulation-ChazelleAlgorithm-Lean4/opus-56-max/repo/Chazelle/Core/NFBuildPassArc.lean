module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildPassRam

/-!
# WP-C (BuildNF), RAM part 10: executions of the pieces of the main pass (arc part)

`arcS_exec`: the arc record at `AT + 5 A` and its weight `wtF` at `WT + A`.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs NFLoc

@[expose] public section

variable {r D H A AT WT : ℕ}

/-- The registers `arcS` writes. -/
def Barc (r : ℕ) : Bool :=
  BpzR r || decide (43121 ≤ r ∧ r < 43128) || decide (r = 43150 ∨ r = 43151 ∨ r = 43102) ||
    decide (r = 41110 ∨ r = 41111)

attribute [grind =] Barc

theorem wr_arcS : wrM Barc arcS = true := by
  decide

theorem Barc_false (h : r < 10000 ∨ (10503 ≤ r ∧ r ≤ 40000) ∨ (40100 ≤ r ∧ r < 41110) ∨
    (41120 ≤ r ∧ r < 43102) ∨ (43102 < r ∧ r < 43121) ∨ (43128 ≤ r ∧ r < 43150) ∨ 43151 < r) :
    Barc r = false := by
  simp only [Barc, show BpzR r = false by
      grind, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

section exec

variable {P : Polygon} {W : ℕ}

/-- **The arc record and its weight.** -/
theorem arcS_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (d : Config)
    (hw : WordsBounded W d) {M : Model}
    (hD : d.nreg 40000 = D) (hwf : ModelDescWF P H d.nmem D) (hM : ModelDescAt d.nmem D P.sheared M)
    (hHW : H ≤ W) (h23 : d.nreg 41023 = d.nmem D) (h19 : d.nreg 41019 = 1)
    (hA : d.nreg 43102 = A) (hAT : d.nreg 44002 = AT) (hWT : d.nreg 44007 = WT)
    (h1 : d.nreg 43011 = 1) (hlt : d.nreg 43120 ≤ 1)
    (he : d.nreg 42113 < M.W.n) (hh : d.nreg 42114 ≤ P.n)
    (hATH : H ≤ AT) (hATW : AT + 5 * A + 4 ≤ W) (hWTW : WT + A + 1 ≤ W)
    (hcI : ∀ p, p < M.W.n → (M.counted p ↔ d.nreg 44020 ≤ p ∧ p < d.nreg 44020 + d.nreg 44021)) :
    runs P W arcS d 6040 d', FrameM Barc d d' ∧ d'.nreg 43102 = A + 1 ∧
      ∃ pz, pz ≤ 1 ∧ (pz = 1 ↔ M.counted (d.nreg 42113) ∧
          M.param P.sheared ⟨d.nreg 42113, d.nreg 42114⟩ ≠ 0) ∧
        d'.nmem = upd (wr5 d.nmem (AT + 5 * A) (d.nreg 43117) (d.nreg 42110) (d.nreg 42111)
          (d.nreg 42113) (d.nreg 42114)) (WT + A)
          (wtG (d.nreg 44020) (d.nreg 44021) (d.nreg 42110) (d.nreg 42113) pz (d.nreg 43120)) := by
  -- the record
  obtain ⟨d₁, k₁, x₁, hk₁, m₁, r₁, v110, v111⟩ : runsEq P W (block [.addN 43150 43102 43102, .addN 43150 43150 43150, .addN 43150 43150 43102,
        .addN 43150 43150 44002,
        .storeN 43150 43117, .addN 43150 43150 43011, .storeN 43150 42110,
        .addN 43150 43150 43011, .storeN 43150 42111, .addN 43150 43150 43011,
        .storeN 43150 42113, .addN 43150 43150 43011, .storeN 43150 42114,
        .copyN 41110 42113, .copyN 41111 42114]) d 15 d₁,
    d₁.nmem = wr5 d.nmem (AT + 5 * A) (d.nreg 43117) (d.nreg 42110) (d.nreg 42111)
          (d.nreg 42113) (d.nreg 42114) ∧
      FrameM (fun r => decide (r = 43150 ∨ r = 41110 ∨ r = 41111)) d d₁ ∧
      d₁.nreg 41110 = d.nreg 42113 ∧ d₁.nreg 41111 = d.nreg 42114 := by
    have hfr : ∀ {d₁ k₁}, Exec P W
      (block [.addN 43150 43102 43102, .addN 43150 43150 43150, .addN 43150 43150 43102,
        .addN 43150 43150 44002,
        .storeN 43150 43117, .addN 43150 43150 43011, .storeN 43150 42110,
        .addN 43150 43150 43011, .storeN 43150 42111, .addN 43150 43150 43011,
        .storeN 43150 42113, .addN 43150 43150 43011, .storeN 43150 42114,
        .copyN 41110 42113, .copyN 41111 42114]) d d₁ k₁ →
        FrameM (fun r => decide (r = 43150 ∨ r = 41110 ∨ r = 41111)) d d₁ :=
      fun x => auto exec_frameM
    suffices H : runsEq P W (block [.addN 43150 43102 43102, .addN 43150 43150 43150, .addN 43150 43150 43102,
        .addN 43150 43150 44002,
        .storeN 43150 43117, .addN 43150 43150 43011, .storeN 43150 42110,
        .addN 43150 43150 43011, .storeN 43150 42111, .addN 43150 43150 43011,
        .storeN 43150 42113, .addN 43150 43150 43011, .storeN 43150 42114,
        .copyN 41110 42113, .copyN 41111 42114]) d 15 d₁,
      d₁.nmem = wr5 d.nmem (AT + 5 * A) (d.nreg 43117) (d.nreg 42110) (d.nreg 42111)
          (d.nreg 42113) (d.nreg 42114) ∧
      d₁.nreg 41110 = d.nreg 42113 ∧ d₁.nreg 41111 = d.nreg 42114 by
      grind
    exec_block
    all_goals first
      | (config_simp; simp only [hA, hAT, h1]; omega)
      | skip
    refine ⟨rfl, ?_, by config_simp, by config_simp⟩
    config_simp
    funext a
    simp only [hA, hAT, h1, upd_apply, wr5]
    grind
  have g₁ : keeps d₁ d [43150, 41110, 41111] := by grind
  have mH₁ : sameBelow H d₁.nmem d.nmem := fun a ha => by
    rw [m₁]; unfold wr5; ifs_omega
  obtain ⟨hM₁, hwf₁⟩ := auto desc_agree
  obtain ⟨hDW, hCW⟩ := locChainWF_of hwf₁ hHW hWn
  have hD6 := hwf.1
  obtain ⟨d₂, k₂, x₂, hk₂, f₂, pz1, pziff⟩ := auto pzR_exec hG _ d₁ x₁.wb_right
    _ hM₁
    _
    _ v110 v111 he hh hDW hCW
  have bz : ∀ r, (r < 10000 ∨ (10503 ≤ r ∧ r ≤ 40000) ∨ (40100 ≤ r ∧ r < 41110) ∨
      41120 ≤ r) → BpzR r = false := fun r hr => by
    cases hb : BpzR r
    · rfl
    · have := BpzR_true hb; omega
  -- the weight
  have hbound : d.nreg 42113 - d.nreg 44020 + d₂.nreg 41112 ≤ W := by
    by_cases hp : d₂.nreg 41112 = 1
    · have := hw.1 44021
      grind
    · have := hw.1 42113
      omega
  obtain ⟨d₃, k₃, x₃, hk₃⟩ := auto wtS_exec (P := P) d₂ x₂.wb_right
  have w₃ := x₃.wb_right
  have g₃₁ : agreesOn r d₃ d, (r < 10000 ∨ (10503 ≤ r ∧ r ≤ 40000) ∨ (40100 ≤ r ∧ r < 41110) ∨
      (41120 ≤ r ∧ r < 43121) ∨ 43128 ≤ r) → r ≠ 43150 := fun r hr hr' => by
    rw [auto (show ∀ r, (r < 43121 ∨ 43128 ≤ r) → d₃.nreg r = d₂.nreg r by grind) r, auto f₂.1, auto g₁]
  -- the weight into its table
  obtain ⟨d₄, k₄, x₄, hk₄, v₄, m₄⟩ : runsEq P W (block [.addN 43151 44007 43102, .storeN 43151 43121, .addN 43102 43102 43011]) d₃ 3 d₄,
    d₄.nreg 43102 = A + 1 ∧ d₄.nmem = upd d₃.nmem (WT + A) (d₃.nreg 43121) ∧
      keeps d₄ d₃ [43151, 43102] := by
    have r2 := auto g₃₁ 43102
    exec_block
    · rw [auto g₃₁ 44007, r2, hWT, hA]; omega
    · grind
    · refine ⟨rfl, ?_, ?_, fun r a1 a2 => ?_⟩ <;> config_simp
      all_goals grind
  refine ⟨d₄, _, x₁ ;; x₂ ;; x₃ ;; x₄, by omega, exec_frameM (x₁ ;; x₂ ;; x₃ ;; x₄) wr_arcS, v₄, d₂.nreg 41112, pz1, pziff, ?_⟩
  grind
