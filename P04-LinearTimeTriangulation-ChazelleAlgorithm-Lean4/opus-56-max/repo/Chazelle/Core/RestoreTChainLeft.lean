module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTOps

/-!
# WP-E, the candidate test on the RAM, part 19: the sector test in a chain model

`tLeft`: the chain primitive `leftSec` at the candidate (the candidate point lies on the chain,
strictly inside the height band of the box).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- The copies of the sector test. -/
def lsL : List (ℕ × ℕ) := [(50200, 83020), (50201, 83005), (50202, 83006), (50203, 83008)]

/-- **The sector test at the candidate** (chain model). -/
def tLeft : Stmt := block (copies lsL) ;; leftSec

set_option hygiene false

local macro "have_q1" : tactic => `(tactic| (
    have q1 := h1 (50201, 83005) (by simp [lsL])
    have q2 := h1 (50202, 83006) (by simp [lsL])))

theorem tLeft_exec (hE : TGood P W M N c₀) (hI : TInv W c₀ c) {C : Chain}
    (hM : M = C.model) (hroom : c.nreg ALLOC + 17400 ≤ W) :
    ∃ c' k, Exec P W tLeft c c' k ∧ k ≤ 17404 ∧
      BitIs c' 50210 (LeftB M P c₀.xOf (c₀.nreg 83008)) ∧ TStep W c₀ c c' k := by
  obtain_H
  have i5 := auto hI.hin 83005
  have i6 := auto hI.hin 83006
  have hxe : c₀.nreg 83005 < C'.model.W.n := by rw [← hM']; exact hE.hxe
  have hxp : C'.model.ProperPos P.sheared P.n ⟨c₀.nreg 83005, c₀.nreg 83006⟩ := by
    rw [← hM']; exact hE.hxp
  have hy : |(C'.model.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩).2| < C'.radius := by
    have hx := hE.hxC C' hM'
    rw [hM'] at hx
    exact lt_of_le_of_lt (C'.abs_le_coordBound_of_mem_set hx).2 C'.coordBound_lt_radius
  obtain ⟨c₁, c', k, h1, -, -, ex, hk, hout, hf⟩ := callPrim leftSec_meets lsL
    (by grind [lsL])
    (by simp [lsL]) (by simp [lsL]) (by simp [lsL]) hI.hw hE.hG hE.hW
    hwf hC (fun c₁ h1 _ _ => by
      have_q1
      grind [LeftIn]) hroom
  have_q1
  have q3 := h1 (50203, 83008) (by simp [lsL])
  refine ⟨c', k, ex, by grind [lsL], ?_, hI.prim ex.wb_right hf⟩
  have := hout
  unfold LeftOut at this
  rwd [q1, q2, q3, i5, i6, hI.hin] at this
  rwa [hM']
