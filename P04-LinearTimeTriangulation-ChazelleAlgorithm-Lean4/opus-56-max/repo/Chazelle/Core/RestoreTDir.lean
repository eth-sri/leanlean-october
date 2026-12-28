module

public import Chazelle.Auto
public import Chazelle.Core.RestoreTOps

/-!
# WP-E, the candidate test on the RAM, part 14: the turning tests (both models)

The turn from the next walk edge to the direction `σ` (and from `σ` to the previous edge) at the
candidate vertex only depends on the direction codes of the walk edges (`sgnCode_turnNext`,
`sgnCode_turnPrev`), which WP-C's `locDir` computes for both kinds of model descriptors.

* `tTurnN`, `tTurnP`: the tests, meeting `TurnOK` (`turn_ok`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim NFLoc SignK

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- The registers the turning tests write: those of `locDir`, `50000`, `50002`, `50203`,
`50210`. -/
def Bturn (r : ℕ) : Bool := Bdir r || r == 50000 || r == 50002 || r == 50203 || r == 50210

attribute [grind =] Bturn

theorem Bturn_band (r : ℕ) (h : Bturn r = true) : bandOf r ∈ primBands ∧ r ≠ ALLOC := by
  grind

/-- The tail of a turning test: `50210 := turnCode (10502) σ`. -/
def turnTail : Stmt := block [.copyN 50203 83008, .constN 50032 1] ;; turnOut

/-- **The turn after the candidate vertex.** -/
def tTurnN : Stmt :=
  block [.copyN 50000 83000, .copyN 50002 83005] ;; locDir ;; turnTail

/-- **The turn before the candidate vertex** (the previous edge is `p - 1`, or `n - 1` for
`p = 0`, which only happens in the interior model, where `n` is the input size). -/
def tTurnP : Stmt :=
  (block [.copyN 50000 83000, .constN 50032 1] ;;
    .ifLtN 83005 83023 (block [.inputSize 50002, .subN 50002 50002 50032])
      (.instr (.subN 50002 83005 50032))) ;; locDir ;; turnTail

theorem wr_tTurnN : wr Bturn tTurnN = true := by decide
theorem wr_tTurnP : wr Bturn tTurnP = true := by decide

/-- The direction procedure's precondition in a run. -/
theorem locDPre_of (hE : TGood P W M N c₀) (hI : TInv W c₀ c) {c₁ : Config}
    (h00 : c₁.nreg 50000 = c.nreg 83000) (hm : c₁.nmem = c.nmem)
    (_hA : c₁.nreg ALLOC = c.nreg ALLOC) (he : c₁.nreg 50002 < M.W.n) :
    LocDPre P W c₁ := by
  obtain ⟨hMD, hwf⟩ := hI.modelDesc hE
  obtain ⟨h6⟩ := locChainWF_of hwf (hI.hw.1 ALLOC) hE.hW
  refine ⟨hE.hG, by have := hE.hW; grind, by omega,
    by grind, M, by grind, he⟩

/-- The turn code is `1` iff the turn is positive. -/
theorem sgnCode_eq_one {x : ℝ} : sgnCode x = 1 ↔ 0 < x := by
  grind [sgnCode]

set_option hygiene false

local macro "obtain_c₃_3" : tactic => `(tactic| (
    obtain ⟨c₃, k₃, e₃, hk₃, q3⟩ : runsEq P W (block [.copyN 50203 83008,
        .constN 50032 1]) c₂ 2 c₃,
      (c₃.nreg 50203 = c₂.nreg 83008 ∧
        c₃.nreg 50032 = 1 ∧ c₃.nreg 10502 = c₂.nreg 10502) := by
      exec_block
      all_goals grind
    obtain ⟨q3a, q3b, q3c⟩ := q3
    obtain ⟨c₄, k₄, e₄, hk₄, o₄, -⟩ := auto turnOut_exec (P := P) c₃ e₃.wb_right _ q3b
      (by grind [WalkKey.dirCode])))

/-- **The turning tests meet their contract.** -/
theorem turn_ok : TurnOK tTurnN tTurnP 5200 := by
  refine ⟨fun P W M N c₀ c hE hI hroom => ?_, fun P W M N c₀ c hE hI hv hroom => ?_⟩
  · have hw := hI.hw
    obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.copyN 50000 83000, .copyN 50002 83005]) c 2 c₁,
      (c₁.nreg 50000 = c.nreg 83000 ∧ c₁.nreg 50002 = c.nreg 83005 ∧ c₁.nmem = c.nmem ∧
          c₁.nreg ALLOC = c.nreg ALLOC ∧ c₁.nreg 83008 = c.nreg 83008) := by
      exec_block
      grind
    obtain ⟨q00, q02, qm, qA, q08⟩ := q
    have i5 := auto hI.hin 83005
    have i8 := auto hI.hin 83008
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, d₂⟩ := locDir_ok P W c₁ e₁.wb_right
      (locDPre_of hE hI q00 qm qA (by rw [q02, i5]; exact hE.hxe))
    have hd := d₂ M (by rw [q00, qm]; exact (hI.modelDesc hE).1)
    rw [q02, i5] at hd
    have w₂ := e₂.wb_right
    obtain_c₃_3
    have ex : Exec P W tTurnN c c₄ (k₁ + (k₂ + (k₃ + k₄))) := e₁ ;; e₂ ;; e₃ ;; e₄
    refine ⟨c₄, _, ex, by omega, ?_, hI.prim ex.wb_right (frame_of_frameB (exec_frameB ex wr_tTurnN) Bturn_band _)⟩
    rw [o₄, q3c, q3a, hd, show c₂.nreg 83008 = c₀.nreg 83008 by
        grind, ← sgnCode_turnNext, sgnCode_eq_one]
    rfl
  · have hw := hI.hw
    have i5 := auto hI.hin 83005
    have i8 := auto hI.hin 83008
    have h23 := hI.h23
    have hxe := hE.hxe
    have hn : ∀ C : Chain, M = C.model → 6 ≤ c₀.nreg 83005 := fun C hM =>
      hE.xPosG.2.2 C hM hv
    -- the previous edge
    set n := M.W.n
    have hpe : ∃ pe, pe = (c₀.nreg 83005 + n - 1) % n ∧ pe < n ∧
        (c₀.nreg 83005 = 0 → pe = P.n - 1) ∧ (0 < c₀.nreg 83005 → pe = c₀.nreg 83005 - 1) := by
      refine ⟨_, rfl, auto Nat.mod_lt, fun h0 => ?_, fun h0 => ?_⟩
      · rcases hE.hkind with ⟨H, C, -, -, -, -, hM⟩ | hI'
        · grind
        · have : n = P.n := by
            simp only [n, hI', Polygon.interiorModel, NFLoc.interiorWalk_n]; exact shear_n _ _
          rwd [h0, this, Nat.zero_add, Nat.mod_eq_of_lt]
      · rwd [show c₀.nreg 83005 + n - 1 = (c₀.nreg 83005 - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt]
    obtain ⟨pe, hpe, hpen⟩ := hpe
    obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runs P W (block [.copyN 50000 83000, .constN 50032 1] ;;
          .ifLtN 83005 83023 (block [.inputSize 50002, .subN 50002 50002 50032])
            (.instr (.subN 50002 83005 50032))) c 6 c₁,
      (c₁.nreg 50000 = c.nreg 83000 ∧ c₁.nreg 50002 = pe ∧ c₁.nmem = c.nmem ∧
          c₁.nreg ALLOC = c.nreg ALLOC ∧ c₁.nreg 83008 = c.nreg 83008) := by
      refine spec_seq ?_
      obtain ⟨c', k', e', hk'⟩ : runsEq P W (block [.copyN 50000 83000,
          .constN 50032 1]) c 2 c',
        (c'.nreg 50000 = c.nreg 83000 ∧
          c'.nreg 50032 = 1 ∧ c'.nmem = c.nmem ∧ c'.nreg ALLOC = c.nreg ALLOC ∧
          c'.nreg 83008 = c.nreg 83008 ∧ c'.nreg 83005 = c.nreg 83005 ∧
          c'.nreg 83023 = c.nreg 83023) := by
        exec_block
        all_goals grind
      refine ⟨c', k', e', ?_⟩
      have w' := e'.wb_right
      by_cases h0 : c'.nreg 83005 < c'.nreg 83023
      · refine spec_ifLtN_true h0 ?_
        exec_block
        · have := hE.hW; grind
        grind
      · refine spec_ifLtN_false h0 (spec_instr (auto Exec.subN) fun _ => ?_)
        grind
    obtain ⟨q00, q02, qm, qA, q08⟩ := q
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, d₂⟩ := locDir_ok P W c₁ e₁.wb_right
      (auto locDPre_of)
    have hd := d₂ M (by rw [q00, qm]; exact (hI.modelDesc hE).1)
    rw [q02] at hd
    have w₂ := e₂.wb_right
    clear hw
    obtain_c₃_3
    have ex : Exec P W tTurnP c c₄ (k₁ + (k₂ + (k₃ + k₄))) := e₁ ;; e₂ ;; e₃ ;; e₄
    refine ⟨c₄, _, ex, by omega, ?_, hI.prim ex.wb_right (frame_of_frameB (exec_frameB ex wr_tTurnP) Bturn_band _)⟩
    rw [o₄, q3c, q3a, hd, show c₂.nreg 83008 = c₀.nreg 83008 by
        grind, hpe, ← sgnCode_turnPrev M hxe, sgnCode_eq_one]
    rfl
