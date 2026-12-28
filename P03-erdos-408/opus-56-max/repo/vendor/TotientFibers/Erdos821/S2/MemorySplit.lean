module

public import Erdos821.S2.RankExpansion
public import Erdos821.P3Tail.MemoryTail

/-! Exact cutoff decomposition with finite-support convergence and the concrete tail bound. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem distinct_history_guard_hasFiniteSupport {β } [Zero β]
    (A : Model F P J m) (n : ℕ) (guard : MemoryHistory A n → Prop)
    (f : MemoryHistory A n → β) :
    Function.HasFiniteSupport (fun H : MemoryHistory A n =>
      if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0) := by
  apply (@Set.toFinite (MemoryHistory A n) {H | H.Valid ∧ H.DistinctBirths}
        (MemoryHistory.valid_distinct_finite A n)).subset
  intro H hH
  change (if H.Valid ∧ H.DistinctBirths ∧ guard H then f H else 0) ≠ 0 at hH
  grind

variable (A : Model F P J m) (n B : ℕ) (rho : ℝ)

def memoryTailExpression (theta)  :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0

theorem distinctMemoryExpression_norm_le_cutoff (v theta CG CE) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ i s,
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      ∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t ≤
        CG * P.memoryWeight v s)
    (hE : ∀ i s,
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      ∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t ≤
        CE * P.memoryWeight v s) :
    ‖distinctMemoryExpression A n rho theta‖ ≤
      ‖truncatedDistinctMemoryExpression A n B rho theta‖ +
        2 ^ ((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) - (B : ℤ)) *
          CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n := by
  rw [show distinctMemoryExpression A n rho theta = truncatedDistinctMemoryExpression A n B rho theta + memoryTailExpression A n B rho theta by
      unfold distinctMemoryExpression truncatedDistinctMemoryExpression memoryTailExpression
      rw [← (show Summable (fun H : MemoryHistory A n => if H.Valid ∧ H.Truncated B ∧ H.DistinctBirths then H.Weight rho theta else 0) by
          apply summable_of_hasFiniteSupport
          convert distinct_history_guard_hasFiniteSupport A n (fun H => H.Truncated B)
            (fun H => H.Weight rho theta) using 1
          grind).tsum_add
        (by
            apply summable_of_hasFiniteSupport
            convert distinct_history_guard_hasFiniteSupport A n (fun H => ¬ H.Truncated B)
              (fun H => H.Weight rho theta) using 1
            grind)]
      grind]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl ((show ‖memoryTailExpression A n B rho theta‖ ≤ ∑' H : MemoryHistory A n, if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0 by
      let f (H : MemoryHistory A n) : ℂ :=
        if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then H.Weight rho theta else 0
      have hs : Summable (fun H => ‖f H‖) := by
        simpa only [f, apply_ite norm, norm_zero] using by
            apply summable_of_hasFiniteSupport
            convert distinct_history_guard_hasFiniteSupport A n (fun H => ¬ H.Truncated B)
              (fun H => ‖H.Weight rho theta‖) using 1
            grind
      simpa only [memoryTailExpression, f, apply_ite norm, norm_zero] using norm_tsum_le_tsum_norm hs).trans
    (MemoryTailTask_proof F P J m n A rho v theta CG CE hv hCG hCE hG hE B))
