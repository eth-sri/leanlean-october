module

public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterPhase1Exec

/-!
# WP-I, part 69: the second phase — definitions and helper facts

`phase2 = regsS; stkS; driverStmt; flagS; labS; outS; bumpS`.
-/

namespace Chazelle.Core.Cluster

open Programs

@[expose] public section

variable {s μ L B E A : ℕ} {bo m m' bo' : ℕ → ℕ}

/-- The registers holding the driver layout. -/
def RegsR (r : ℕ) : Prop := r = 130001 ∨ r = 130009 ∨ (130320 ≤ r ∧ r ≤ 130345) ∨
  (130601 ≤ r ∧ r ≤ 130620) ∨ (130632 ≤ r ∧ r ≤ 130655) ∨ (130674 ≤ r ∧ r ≤ 130700)

attribute [grind =] RegsR

theorem SS.Regs.of_frameR {S : SS} {c c' : Config} (h : S.Regs c)
    (hr : agreesOn r c' c, RegsR r) : S.Regs c' := by
  obtain_h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hr _ (by unfold RegsR; omega)]; assumption)

/-- **The potential of the initial stack.** -/
theorem segPot_segL (hL : ∀ b, cntBelow bo μ b < 2 ^ L) (j : ℕ) :
    segPot (segL s μ bo j) ≤ L * cntLt bo μ j := by
  induction j with
  | zero => simp [segL, segPot]
  | succ j ih =>
    rw [cntLt_succ]
    simp only [segL, segPot, List.map_append, List.sum_append] at ih ⊢
    have hlen : len (cntLt bo μ j, cntLt bo μ (j + 1)) = cntBelow bo μ j := len_seg j
    have : cntBelow bo μ j * Nat.size (cntBelow bo μ j) ≤ L * cntBelow bo μ j := by
      rw [Nat.mul_comm L]; exact Nat.mul_le_mul_left _ (Nat.size_le.mpr (hL j))
    grind [optSeg]

/-- The stored graph only reads the map. -/
theorem memGraph_congr (hA : sameBelow A m' m)
    (hB : B + 2 < A) (hO : m B + 2 * E ≤ A) (hV : m (B + 2) + 2 * E ≤ A)
    (hopp : ∀ d, d < 2 * E → m (m B + d) < 2 * E) :
    memGraph m' B μ E = memGraph m B μ E := by
  have hmd : ∀ u v, MemDart m' B E u v ↔ MemDart m B E u v := by grind [MemDart]
  grind [memGraph]

theorem segL_congr (h : sameBelow μ bo bo') (j : ℕ) :
    segL s μ bo j = segL s μ bo' j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [segL, ih, cntLt_congr h]
