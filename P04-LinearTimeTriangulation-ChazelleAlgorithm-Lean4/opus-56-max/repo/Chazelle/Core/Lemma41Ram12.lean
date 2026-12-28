module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Ram11

/-!
# WP-J, part 20: the merge tree

`treeS sM`: while more than one node is left, run a level (`levelS`).  `tree_exec`: from a level of
`j ≥ 1` consecutive nodes of granularities `≤ γ₀` with `γ₀ + ⌈log₂ j⌉ ≤ Gλ`, the loop ends with a
single node, of the union of the chains and of granularity exactly `Gλ` (when `j ≥ 2`), within
`totCost` steps.  The invariant is `TreeSt`.
-/

namespace Chazelle.Core.L41

open Machine Programs Finset

@[expose] public section

variable {j As hp hX Gl a L : ℕ}

/-- **The merge tree.** -/
def treeS (sM : Stmt) : Stmt := .whileLtN 160024 160014 (levelS sM)

/-- The cost bound of the merge tree (with `f` levels of fuel). -/
def totCost (κ F G H : ℕ → ℕ) (Gl : ℕ) : ℕ → List Shp → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, ns, γ₀ => if ns.length ≤ 1 then 0 else
      lvCost κ F G H ns γ₀ + 2 + totCost κ F G H Gl f (pairUp ns (lvTgt Gl ns.length γ₀))
        (lvTgt Gl ns.length γ₀)

/-- **The state of the merge tree** at a level `ns` with granularity bound `γ₀`. -/
def TreeSt (P : Polygon) (W : ℕ) (X : MemCtx) (cs : Config) (As hp hX Gl a L : ℕ)
    (ns : List Shp) (γ₀ : ℕ) (c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 160014 = ns.length ∧ c.nreg 160033 = γ₀ ∧
    (∃ B, c.nreg 160066 = B ∧ B + 2 * ns.length ≤ c.nreg ALLOC ∧
      LevelAt P c.nmem (c.nreg ALLOC) B hp ns) ∧
    Consec ns ∧ 1 ≤ ns.length ∧ (nd ns 0).1 = a ∧ (ns.map fun x => x.2.1).sum = L ∧
    (∀ k, k < ns.length → (nd ns k).2.2 ≤ γ₀) ∧ (∀ k, k < ns.length → 1 ≤ (nd ns k).2.2) ∧
    (ns.length = 1 → (nd ns 0).2.2 = Gl) ∧ γ₀ + Nat.clog 2 ns.length ≤ Gl ∧
    As ≤ c.nreg ALLOC ∧ sameBelow As c.nmem cs.nmem ∧
    sameBelow As c.rmem cs.rmem ∧ c.output = cs.output ∧
    (agreesOn r c cs, bandOf r ∉ mergeBands ∪ oracleBands → ¬ LvRG r → r ≠ ALLOC) ∧
    (∀ r, bandOf r ∉ mergeBands ∪ oracleBands → ¬ LvRG r → c.rreg r = cs.rreg r) ∧
    X.holds P c.nmem hX (c.nreg ALLOC) ∧ X.cap P c.nmem hX = X.cap P cs.nmem hX

theorem clog_half (hj : 2 ≤ j) : Nat.clog 2 j = Nat.clog 2 ((j + 1) / 2) + 1 := by
  rwd [Nat.clog_of_two_le, show j + 2 - 1 = j + 1 by omega]

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 16000000 in
/-- **The merge tree on the RAM.** -/
theorem tree_exec (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = P.sheared → Ok P C.model)
    {cs : Config}
    (s32 : cs.nreg 160032 = Gl) (s00 : cs.nreg 160000 = hX)
    (s24 : cs.nreg 160024 = 1) (s80 : cs.nreg 160080 = 2) (s81 : cs.nreg 160081 = 5)
    (s83 : cs.nreg 160083 = 3) (s84 : cs.nreg 160084 = 4)
    (hGcap : Gl ≤ X.cap P cs.nmem hX) (hGW : Gl ≤ W) :
    ∀ (f : ℕ) (ns : List Shp) (γ₀ : ℕ) (c : Config), ns.length ≤ f →
      TreeSt P W X cs As hp hX Gl a L ns γ₀ c →
      c.nreg ALLOC + totCost κ F G H Gl f ns γ₀ ≤ W →
      ∃ c' k ns' γ', Exec P W (treeS sM) c c' k ∧ k ≤ totCost κ F G H Gl f ns γ₀ + 2 ∧
        c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧ ns'.length = 1 ∧
        TreeSt P W X cs As hp hX Gl a L ns' γ' c' := by
  have_hAl
  intro f
  induction f with
  | zero =>
    intro ns γ₀ c hf hst _
    have := hst.2.2.2.2.2.1; omega
  | succ f ih =>
    intro ns γ₀ c hf hst hbud
    obtain ⟨hw, h14, h33, ⟨B, h66, hB, hL⟩, hc, hj1, ha, hsum, hγ, hγ1, hone, hclog, hAs, hm,
      hrm, ho, hr, hrr, hX', hcap'⟩ := hst
    have cr : agreesOn r c cs, 160000 ≤ r → r < 170000 → ¬ LvRG r := fun r a b h =>
      auto hr r (bandOK_l41 a b)
    by_cases hlen : ns.length ≤ 1
    · -- the loop ends
      refine ⟨c, 2, ns, γ₀, .whileLtN_false ?_ hw, by omega, by omega, by omega,
        ⟨hw, h14, h33, by grind, hc, hj1, ha, hsum, hγ, hγ1, hone, hclog, hAs, hm, hrm,
          ho, hr, hrr, hX', hcap'⟩⟩
      grind
    · -- one level
      have hj2 : 2 ≤ ns.length := by omega
      set t := lvTgt Gl ns.length γ₀ with ht
      have hcl := clog_half hj2
      have hfl : fuseLoss = 1 := rfl
      have htg : γ₀ + fuseLoss ≤ t := by
        rw [ht]; unfold lvTgt; split_ifs <;> omega
      obtain ⟨c1, k1, e1, hk1, hw1, hA1, hA1', l14, l33, ⟨B'⟩, lm, lrm, lo, lr, lrr,
          lX, lcap⟩ :=
        auto level_exec hG hWh hWn hMM hXc hOk hw (A0 := c.nreg ALLOC) (B := B) (hp := hp) (hX := hX)
          (γ₀ := γ₀) (Gl := Gl) (ns := ns) hj2 rfl h66 h14 h33 _ _ _ _ _ _ _
          hL hc hB hγ hγ1 hX' _ htg _ (by grind [totCost])
      have hlen' := pairUp_length ns t
      obtain ⟨c', k, ns', γ', e', hk', hA', h1', hst'⟩ :=
        auto ih (pairUp ns t) t c1 _ (by
          refine ⟨hw1, l14, l33, by grind, consec_pairUp t hc, by omega,
            by rw [auto nd_pairUp_zero ns t]; omega, by rw [pairUp_sum]; omega,
            pairUp_gran hγ (by omega), pairUp_gran_pos hγ1 (by omega), fun h => ?_, ?_, by omega,
            by grind,
            by grind, by grind,
            by grind,
            by grind, lX, by omega⟩
          · rwd [nd_pairUp_merge]
            simp only [ht]; unfold lvTgt; rwd [ite_eq_left]
          · rw [hlen', ht]; unfold lvTgt; split_ifs with h3
            · rw [show (ns.length + 1) / 2 = 1 by omega, Nat.clog_one_right]; omega
            omega) (by grind [totCost])
      refine ⟨c', k1 + 2 + k, ns', γ', .whileLtN_true ?_ e1 e', ?_, by omega, h1', hst'⟩
      all_goals grind [totCost]
