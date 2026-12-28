module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTIntLeft
public import Chazelle.Core.RestoreTChainLeft

/-!
# WP-E, the candidate test on the RAM, part 20: the sector test of both models

`gLeft`: `leftSec` for a chain model, `iLeft` for the interior model (`gLeft_ok`:
`LeftOK gLeft 20000`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim SignK

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- The edge case of the interior sector test. -/
theorem iLeft_ok_edge (hE : TGood P W M N c₀) (hI : TInv W c₀ c) (hv : c₀.nreg 83006 ≠ 0)
    (hroom : c.nreg ALLOC + 5300 ≤ W) :
    ∃ c' k, Exec P W (.seq tTurnN fixBit) c c' k ∧ k ≤ 5300 ∧
      BitIs c' 50210 (LeftB M P c₀.xOf (c₀.nreg 83008)) ∧ TStep W c₀ c c' k := by
  obtain ⟨c₁, k₁, e₁, hk₁, t₁, s₁⟩ := auto turn_ok.1 P W M N c₀ c
  have h23 := s₁.1.h23
  have_hW1
  have hleft := left_inside_iff (σb := c₀.nreg 83008) (show 0 < M.param P.sheared c₀.xOf by
      rcases hE.hxc with h | h
      all_goals grind [Config.xOf]) hE.hxp.2.1
  unfold fixBit
  by_cases h2 : c₁.nreg 83023 < c₁.nreg 50210
  · have e₂ := auto Exec.constN (P := P) s₁.1.hw 50210 0
    refine ⟨_, _, Exec.seq e₁ (Exec.ifLtN_true h2 e₂), by omega, ⟨by grind, ?_⟩, s₁.trans (auto s₁.1.stepB e₂.wb_right (show FrameB (fun q => q == 50210) c₁ { c₁ with nreg := upd c₁.nreg 50210 0 } by grind))⟩
    grind
  · refine ⟨_, _, Exec.seq e₁ (Exec.ifLtN_false h2 (.skip s₁.1.hw)), by omega, ⟨by omega, ?_⟩, auto s₁.mono⟩
    grind

/-- **The sector test of both models.** -/
def gLeft : Stmt := .ifLtN 83021 83023 tLeft iLeft

theorem gLeft_ok : LeftOK gLeft 20000 := by
  intro P W M N c₀ c hE hI hroom
  have h21 := hI.h21
  have h23 := hI.h23
  rcases_kind_2
  · obtain ⟨c', k, ex, hk, b, s⟩ := auto tLeft_exec
    exact ⟨c', k + 1, auto .ifLtN_true, by omega, b,
      auto s.mono⟩
  · have i6 := auto hI.hin 83006
    by_cases hv : c.nreg 83006 < c.nreg 83023
    · obtain ⟨c', k, ex, hk, b, s⟩ := auto iLeft_ok_vertex
      exact ⟨c', k + 1 + 2, auto .ifLtN_false _ (.ifLtN_true hv ex),
        by omega, b, auto s.mono⟩
    · obtain ⟨c', k, ex, hk, b, s⟩ := auto iLeft_ok_edge
      exact ⟨c', k + 2 + 2, auto .ifLtN_false _ (.ifLtN_false hv ex),
        by omega, b, auto s.mono⟩
