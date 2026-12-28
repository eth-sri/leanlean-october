module

public import Chazelle.Auto
public import Chazelle.Core.ClusterSplitExec

/-!
# WP-I, part 41: the split driver on the RAM

`driverStmt`: while the stack is not empty (`0 < tp`), run `splitBody`.  `driver_exec`: from a
memory with the static facts and the driver invariant, the driver ends with an empty stack; its
cost is paid by the potential `120 Σ_{stack} |P| size |P| + splitC L k · (2 μ / s - nsp)`.
-/

namespace Chazelle.Core.Cluster

open Machine Programs Chazelle.Separator Chazelle.Separator.CombMap

@[expose] public section

variable {S : SS} {m : ℕ → ℕ} {stk : List (ℕ × ℕ)} {fin : Finset (ℕ × ℕ)} {D : Finset ℕ}
  {nsp A0 U : ℕ}

/-- The split driver. -/
def driverStmt : Stmt := .whileLtN 130009 130701 splitBody

/-- The size potential of a list of segments. -/
def segPot (l : List (ℕ × ℕ)) : ℕ := (l.map fun p => len p * Nat.size (len p)).sum

section body

variable {μ N : ℕ} {F : Type} [Fintype F] [DecidableEq F] {M : CombMap (Fin μ) F (Fin N)}
  {T : SpanTree M} {a : F → Fin N} {ha : ∀ g, M.face (a g) = g}
  {C : CoTree (starTree T a ha)} {R : BTree} {first : Fin μ → Fin N} {preE slot : ℕ → ℕ}
  {upT : ℕ → ℕ} {k c : ℕ} {P : Polygon} {W : ℕ}

section
variable (hD : DInv M T k c S m stk fin D nsp)
include hD

omit [Fintype F] [DecidableEq F] in
/-- The number of splits is at most `2 μ / s`. -/
theorem DInv.nsp_le
    (hs : 0 < S.s) :
    nsp ≤ 2 * μ / S.s := by
  rw [Nat.le_div_iff_mul_le hs]
  have := hD.sinv.pot2
  omega

omit [Fintype F] [DecidableEq F] in
/-- The stack in memory is the list of the invariant. -/
theorem DInv.stk_eq :
    stkList m S.bSTK (2 * stk.length / 2) = stk := by
  rw [show 2 * stk.length / 2 = stk.length by omega]
  exact hD.stack.symm

end

/-- **The split driver.** -/
theorem driver_exec {cf : Config} (hw : WordsBounded W cf)
    (hR : S.Regs cf) (hSF : SFacts M T a ha C R first preE slot upT k c S A0 U W cf.nmem)
    (hD : DInv M T k c S cf.nmem stk fin D nsp)
    (htp : cf.nreg 130701 = 2 * stk.length) (hnsp : cf.nreg 130704 = nsp)
    (hk : 0 < k) (hs : 0 < S.s) :
    runs P W driverStmt cf (120 * segPot stk + splitC S.L k * (2 * μ / S.s - nsp) + 2) cf',
      WordsBounded W cf' ∧ S.Regs cf' ∧
      (∃ fin' D' nsp', DInv M T k c S cf'.nmem [] fin' D' nsp') ∧
      cf'.nreg 130701 = 0 ∧ StaticEq A0 U cf.nmem cf'.nmem ∧
      (agreesOn r cf' cf, ¬ SplitRG r → r ≠ 130701 → r ≠ 130704) ∧
      sameRest cf' cf := by
  let I : Config → Prop := fun c' => WordsBounded W c' ∧ S.Regs c' ∧
    StaticEq A0 U cf.nmem c'.nmem ∧
    (agreesOn r c' cf, ¬ SplitRG r → r ≠ 130701 → r ≠ 130704) ∧
    c'.rreg = cf.rreg ∧ c'.rmem = cf.rmem ∧ c'.output = cf.output ∧
    ∃ stk' fin' D' nsp', DInv M T k c S c'.nmem stk' fin' D' nsp' ∧
      c'.nreg 130701 = 2 * stk'.length ∧ c'.nreg 130704 = nsp'
  let Φ : Config → ℕ := fun c' =>
    120 * segPot (stkList c'.nmem S.bSTK (c'.nreg 130701 / 2)) +
      splitC S.L k * (2 * μ / S.s - c'.nreg 130704)
  have hΦ : ∀ c' stk' fin' D' nsp', DInv M T k c S c'.nmem stk' fin' D' nsp' →
      c'.nreg 130701 = 2 * stk'.length → c'.nreg 130704 = nsp' →
      Φ c' = 120 * segPot stk' + splitC S.L k * (2 * μ / S.s - nsp') := by
    grind [DInv.stk_eq]
  obtain ⟨cf', K, e, ⟨hw', hR', hst', hfr', hrr', hrm', ho', stk', fin', D', nsp', hD', htp',
      hnsp'⟩, htest, hK⟩ := auto Exec.whileLtN_potential (W := W) (b := 130701) I Φ _ (fun c1 hI1 htest => by
      obtain ⟨hw1, hR1, hst1, hfr1, hrr1, hrm1, ho1, stk1, fin1, D1, nsp1, hD1, htp1, hnsp1⟩ := hI1
      have hSF1 := hSF.of_static hst1
      rw [hR1.zero, htp1] at htest
      obtain ⟨⟨lo⟩, rest, rfl⟩ : ∃ p rest, stk1 = p :: rest := by
        cases stk1 with
        | nil => grind
        | cons p rest => grind
      obtain ⟨c2, K2, e2, hK2, hw2, hR2, ⟨news, fin2, D2, hD2, htp2, hpot2⟩, hnsp2, hst2⟩ := auto splitBody_exec (P := P)
      refine ⟨c2, K2, e2, by grind [StaticEq], ?_⟩
      rw [auto hΦ c2, auto hΦ c1]
      have hle := hD2.nsp_le hs
      unfold segPot
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      unfold len at hpot2 ⊢
      simp only at hpot2 ⊢
      have hmul : splitC S.L k * (2 * μ / S.s - nsp1) =
          splitC S.L k * (2 * μ / S.s - (nsp1 + 1)) + splitC S.L k := by
        rw [show 2 * μ / S.s - nsp1 = (2 * μ / S.s - (nsp1 + 1)) + 1 by omega, Nat.mul_add,
          Nat.mul_one]
      omega)
    ⟨hw, hR, StaticEq.refl _ _ _, fun _ _ _ _ => rfl, rfl, rfl, rfl, stk, fin, D, nsp, hD, htp,
      hnsp⟩
  rw [hR'.zero, htp'] at htest
  have hnil : stk' = [] := by
    cases stk' with
    | nil => rfl
    | cons p rest => grind
  subst hnil
  refine ⟨cf', K, e, ?_, hw', hR', ⟨fin', D', nsp', hD'⟩, by rw [htp']; rfl, hst', hfr', hrr',
    hrm', ho'⟩
  rw [auto hΦ cf] at hK
  exact hK
