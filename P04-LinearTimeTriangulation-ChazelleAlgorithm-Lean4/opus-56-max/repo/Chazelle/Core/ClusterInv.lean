module

public import Chazelle.Auto
public import Chazelle.Core.ClusterStageA

/-!
# WP-I, part 45: inverting a permutation of `[0, n)`

`invStmt`: `OUT[IN[i]] := i` for `i < n` (registers `130800` `IN`, `130801` `OUT`, `130802` `n`,
scratch `130803 … 130805`).  If `IN` is injective on `[0, n)` with values in `[0, n)`, then
`OUT[IN[i]] = i` for all `i < n`.

Also `BTree.OK.congr`: well-formedness only depends on the queue and the parents in range.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {bI bO n g : ℕ} {R R' : BTree}

/-- One entry of the inversion. -/
def invBody : Stmt := block [.addN 130804 130800 130803, .loadN 130805 130804,
  .addN 130804 130801 130805, .storeN 130804 130803, .addN 130803 130803 130001]

/-- **The inverse permutation.** -/
def invStmt : Stmt := .instr (.constN 130803 0) ;; .whileLtN 130803 130802 invBody

/-- The registers of the inversion. -/
def InvRG (r : ℕ) : Prop := 130803 ≤ r ∧ r ≤ 130805

attribute [grind =] InvRG

section proofs

variable {P : Polygon} {W : ℕ}

theorem invStmt_exec {c : Config} (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
 (hI : c.nreg 130800 = bI) (hO : c.nreg 130801 = bO) (hn : c.nreg 130802 = n)
    (hlt : ∀ i, i < n → c.nmem (bI + i) < n)
    (hinj : ∀ i j, i < n → j < n → c.nmem (bI + i) = c.nmem (bI + j) → i = j)
    (hd : bO + n ≤ bI ∨ bI + n ≤ bO) (hwI : bI + n ≤ W) (hwO : bO + n ≤ W) (hwn : n + 1 ≤ W) :
    runs P W invStmt c (7 * n + 3) c', WordsBounded W c' ∧
      PFr InvRG (fun a => bO ≤ a ∧ a < bO + n) c c' ∧
      ∀ i, i < n → c'.nmem (bO + c.nmem (bI + i)) = i := by
  have e0 := auto Exec.constN (P := P) hw 130803 0
  set c1 := { c with nreg := upd c.nreg 130803 0 }
  have hf1 : PFr InvRG (fun a => bO ≤ a ∧ a < bO + n) c c1 :=
    auto PFr.nreg (PFr.refl c)
  obtain ⟨c', k, e, hk, hw', hi', hn', hf', hI'⟩ := auto forN (P := P) (W := W) (ri := 130803)
    (rn := 130802) (body := invBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130803 = j ∧ c'.nreg 130802 = n ∧
      PFr InvRG (fun a => bO ≤ a ∧ a < bO + n) c c' ∧
      ∀ i, i < j → c'.nmem (bO + c.nmem (bI + i)) = i)
    n 5 _
    (fun j c2 hj ⟨hw2, hi2, hn2, hf2, hm2⟩ => by
      have r0 := hf2.1
      have rI := (r0 130800 (by unfold InvRG; omega)).trans hI
      have rO := (r0 130801 (by unfold InvRG; omega)).trans hO
      have mI : c2.nmem (bI + j) = c.nmem (bI + j) := auto hf2.2.2.2.2
      have hv := hlt j hj
      exec_block
      all_goals try (config_simp; simp only [rI, rO, (r0 130001 (by unfold InvRG; omega)).trans hone, hi2, mI]; omega)
      refine ⟨le_refl _, ‹_›, by grind, by grind, ?_,
        fun i hi => ?_⟩
      all_goals grind [PFr])
    (j₀ := 0) ⟨e0.wb_right, by simp [c1], by simp [c1, hn], hf1, fun i hi => by omega⟩
    (Nat.zero_le _)
  exact ⟨c', 1 + k, e0 ;; e, by omega, hw', hf', hI'⟩

end proofs

namespace BTree

/-- Well-formedness only reads the queue and the parents in range. -/
theorem OK.congr (hR : R.OK) (hn : R'.n = R.n) (hq : ∀ i, i < R.n → R'.q i = R.q i)
    (hp : ∀ g, g < R.n → g ≠ R.q 0 → R'.par g = R.par g) : R'.OK := by
  refine ⟨by rw [hn]; exact hR.n_pos, fun i hi => ?_, fun i hi j hj h => ?_, fun i h0 hi => ?_⟩
  · rw [hn] at hi ⊢; rw [hq i hi]; exact hR.q_lt i hi
  · rw [hn] at hi hj; rw [hq i hi, hq j hj] at h; exact hR.q_inj i hi j hj h
  · rw [hn] at hi
    obtain ⟨j, hj, hqj⟩ := hR.par_lt i h0 hi
    refine ⟨j, hj, ?_⟩
    rw [auto hq j, hq i hi, hp _ (hR.q_lt i hi) fun h => by
        have := hR.q_inj i hi 0 hR.n_pos h; omega]
    omega

/-- The parent function only reads the queue head and the parents. -/
theorem up_congr (hq0 : R'.q 0 = R.q 0)
    (hp : ∀ g, g < R.n → g ≠ R.q 0 → R'.par g = R.par g) (hg : g < R.n) :
    R'.up g = R.up g := by
  grind [root, up]
