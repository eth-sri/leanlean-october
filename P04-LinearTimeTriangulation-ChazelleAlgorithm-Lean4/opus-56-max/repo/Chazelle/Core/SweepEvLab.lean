module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvAcc

/-!
# The sweep (WP-D), stage 3: label lists in registers (RAM)

A label list of at most four region indices is held in a count register `bN` and four registers
`bL … bL + 3`: `lblOf c bN bL`.  `addLab bN bL r` appends the value of `r` unless it is already
listed or the list is full.
-/

namespace Chazelle.Core.SweepEv

open Machine Machine.Stmt Programs SweepIo

@[expose] public section

variable {l : List ℕ} {v x r K bN bL i : ℕ}

/-- The label list held at `bN, bL`. -/
def _root_.Chazelle.Config.lblOf (c : Config) (bN bL : ℕ) : List ℕ :=
  (List.range (min (c.nreg bN) 4)).map fun i => c.nreg (bL + i)

/-- Append unless listed or full. -/
def addL (l : List ℕ) (v : ℕ) : List ℕ := if v ∈ l ∨ 4 ≤ l.length then l else l ++ [v]

theorem addL_length_le (h : l.length ≤ 4) (v : ℕ) : (addL l v).length ≤ 4 := by
  grind [addL]

theorem mem_addL : x ∈ addL l v → x ∈ l ∨ x = v := by
  grind [addL]

/-- Run `s` if the registers `r`, `x` differ. -/
def neq (r x : ℕ) (s : Stmt) : Stmt := .ifLtN r x s (.ifLtN x r s .skip)

/-- **Append the value of `r`** to the label list `bN, bL`. -/
def addLab (bN bL r : ℕ) : Stmt :=
  .ifLtN bN K1 (block [.copyN bL r, .constN bN 1])
    (neq r bL (.ifLtN bN K2 (block [.copyN (bL + 1) r, .constN bN 2])
      (neq r (bL + 1) (.ifLtN bN K3 (block [.copyN (bL + 2) r, .constN bN 3])
        (neq r (bL + 2) (.ifLtN bN K4 (block [.copyN (bL + 3) r, .constN bN 4])
          (neq r (bL + 3) .skip)))))))

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (hI : IInv W c₀ c)
include hI

theorem neq_irs {s : Stmt} {Q : Config → Prop}
    (hs : c.nreg r ≠ c.nreg x → IRS P W c₀ s c K Q) (hq : c.nreg r = c.nreg x → Q c) :
    IRS P W c₀ (neq r x s) c (K + 4) Q := by
  unfold neq
  by_cases h1 : c.nreg r < c.nreg x
  · exact auto (IRS.ifT h1 (auto hs)).mono
  · by_cases h2 : c.nreg x < c.nreg r
    · exact auto (IRS.ifF h1 (IRS.ifT h2 (auto hs))).mono
    · exact auto (IRS.ifF h1 (IRS.ifF h2 (IRS.skip (K := 0) hI (auto hq)))).mono

/-- The registers of a label list. -/
def LblR (bN bL q : ℕ) : Prop := q = bN ∨ (bL ≤ q ∧ q < bL + 4)

attribute [grind =] LblR

/-- Two copies: the result of the block `[copyN (bL + i) r, constN bN (i + 1)]`. -/
theorem lab_set_irs (hsN : IScr bN) (hsL : IScr (bL + i))
    (hne : bN ≠ bL + i) (hW : i + 1 ≤ W) :
    IRS P W c₀ (block [.copyN (bL + i) r, .constN bN (i + 1)]) c 2 (fun c' =>
      c'.nreg (bL + i) = c.nreg r ∧ c'.nreg bN = i + 1 ∧
      (agreesOn q c' c, q ≠ bL + i → q ≠ bN) ∧ c'.nmem = c.nmem) := by
  refine (IRS.block [.copyN (bL + i) r, .constN bN (i + 1)] hI ⟨hsL, ⟨hsN, hW⟩, trivial⟩).mono
    le_rfl ?_
  rintro c' rfl
  refine ⟨?_, ?_, fun q h1 h2 => ?_, rfl⟩ <;> simp only [regB, regI]
  all_goals grind

end

set_option hygiene false

local macro "refine_mono" : tactic => `(tactic| (
    refine IRS.mono (IRS.ifF (by omega) ?_) le_rfl fun _ h => h))

local macro "rintro_c_7" : tactic => `(tactic| (
    rintro c' ⟨v1, v2, v3, v4⟩
    refine ⟨by omega, ?_, by grind, v4⟩))

local macro "refine_mono_2" : tactic => `(tactic| (
    refine IRS.mono (neq_irs hI (fun _ => ?_) fun _ => (by grind)) le_rfl fun _ h => h))

local macro "refine_mono_3" : tactic => `(tactic| (
    refine IRS.mono (neq_irs hI (fun hne => ?_) fun heq => ?_) le_rfl fun _ h => h))

set_option maxRecDepth 100000 in
/-- **Appending a label.** -/
theorem addLab_irs (hI : IInv W c₀ c) (hK : Consts c) (hsN : IScr bN)
    (hsL : ∀ i, i < 4 → IScr (bL + i)) (hNL : ∀ i, i < 4 → bN ≠ bL + i)
    (_hrN : r ≠ bN) (_hrL : ∀ i, i < 4 → r ≠ bL + i)
    (hKN : ∀ k, k = K1 ∨ k = K2 ∨ k = K3 ∨ k = K4 → ¬ LblR bN bL k)
    (hN : c.nreg bN ≤ 4) (hW : 4 ≤ W) :
    IRS P W c₀ (addLab bN bL r) c 30 (fun c' => c'.nreg bN ≤ 4 ∧
      c'.lblOf bN bL = addL (c.lblOf bN bL) (c.nreg r) ∧
      (agreesOn q c' c, ¬ LblR bN bL q) ∧ c'.nmem = c.nmem) := by
  obtain ⟨-, k1, -, k4, -, k2⟩ := hK
  have lbl : ∀ c' : Config, c'.lblOf bN bL =
      (List.range (min (c'.nreg bN) 4)).map fun i => c'.nreg (bL + i) := fun _ => rfl
  have hlen : (c.lblOf bN bL).length = c.nreg bN := by grind
  -- the frame of a set
  unfold addLab
  generalize hn : c.nreg bN = n at hN hlen
  interval_cases n
  · -- empty list
    refine (IRS.ifT (by omega) (auto lab_set_irs hI hsN (auto hsL 0)
      (hNL 0 (by norm_num)))).mono (by norm_num) ?_
    rintro_c_7
    rw [lbl c', lbl c, v2, hn]
    simp only [Nat.add_zero] at v1
    simp [addL, v1]
  -- the outcome "unchanged"
  · -- one label
    refine_mono
    refine_mono_3
    · refine IRS.mono (auto IRS.ifT _ (auto lab_set_irs hI hsN
        _ (hNL 1 (by norm_num)))) (by norm_num) ?_
      rintro_c_7
      rw [lbl c', v2, show c.lblOf bN bL = [c.nreg bL] by grind]
      simp [addL, List.range_succ, show c'.nreg bL = c.nreg bL from v3 _ (by omega) fun h => auto hNL 0, v1, hne]
    grind [addL]
  · -- two labels
    have hl : c.lblOf bN bL = [c.nreg bL, c.nreg (bL + 1)] := by rw [lbl c, hn]; simp [List.range_succ]
    refine_mono
    refine_mono_3
    · refine_mono
      refine IRS.mono (neq_irs hI (fun hne' => ?_) fun heq => ?_) le_rfl fun _ h => h
      · refine IRS.mono (auto IRS.ifT _ (auto lab_set_irs hI hsN
          _ (hNL 2 (by norm_num)))) (by norm_num) ?_
        rintro_c_7
        rw [lbl c', v2, hl]
        simp [addL, List.range_succ, show c'.nreg bL = c.nreg bL from v3 _ (by omega) fun h => auto hNL 0, v3 _ (by omega) fun h => auto hNL 1 _ h.symm, v1, hne, hne']
      grind [addL]
    grind [addL]
  · -- three labels
    have hl : c.lblOf bN bL = [c.nreg bL, c.nreg (bL + 1), c.nreg (bL + 2)] := by
      rw [lbl c, hn]; simp [List.range_succ]
    refine_mono
    refine_mono_3
    · refine_mono
      refine IRS.mono (neq_irs hI (fun hne' => ?_) fun heq => ?_) le_rfl fun _ h => h
      · refine IRS.mono (K := 16 + 2) (IRS.ifF (by omega) ?_) (by norm_num)
          fun _ h => h
        refine IRS.mono (neq_irs hI (fun hne'' => ?_) fun heq => ?_) le_rfl
          fun _ h => h
        · refine IRS.mono (auto IRS.ifT _ (auto lab_set_irs hI
            hsN _ (hNL 3 (by norm_num)))) (by norm_num) ?_
          rintro_c_7
          rw [lbl c', v2, hl]
          simp [addL, List.range_succ, show c'.nreg bL = c.nreg bL from v3 _ (by omega) fun h => auto hNL 0, v3 _ (by omega) fun h => auto hNL 1 _ h.symm, v3 _ (by omega) fun h => auto hNL 2 _ h.symm, v1, hne, hne', hne'']
        grind [addL]
      grind [addL]
    grind [addL]
  · -- full
    have hfull : ∀ v, addL (c.lblOf bN bL) v = c.lblOf bN bL := fun v => by
      grind [addL]
    have hun : ∀ K, IRS P W c₀ .skip c K (fun c' => c'.nreg bN ≤ 4 ∧
        c'.lblOf bN bL = addL (c.lblOf bN bL) (c.nreg r) ∧
        (agreesOn q c' c, ¬ LblR bN bL q) ∧ c'.nmem = c.nmem) := fun K =>
      auto IRS.skip
    refine_mono
    refine_mono_2
    refine_mono
    refine_mono_2
    refine IRS.mono (K := 16 + 2) (IRS.ifF (by omega) ?_) (by norm_num) fun _ h => h
    refine_mono_2
    refine IRS.mono (K := 10 + 2) (IRS.ifF (by omega) ?_) (by norm_num) fun _ h => h
    exact by grind [neq_irs]
