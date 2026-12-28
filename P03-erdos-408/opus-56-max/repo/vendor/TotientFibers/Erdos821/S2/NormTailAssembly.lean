module

public import Erdos821.S2.MemorySplit
public import Erdos821.S2.MomentCRT

/-! Pointwise scalar assembly of cutoff, tail and physical CRT estimates. -/

public section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem full_memory_norm_le_two (A : Model F P J m) (n B : ℕ)
    (rho v theta CG CE U V) (hv : 1 ≤ v) (hCG : 0 ≤ CG) (hCE : 0 ≤ CE)
    (hG : ∀ i s,
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t) ∧
      ∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t * P.memoryWeight v t ≤
        CG * P.memoryWeight v s)
    (hE : ∀ (i : Fin n) (s : P.MemoryState (J + F.ell)),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t) ∧
      ∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t * P.memoryWeight v t ≤
        CE * P.memoryWeight v s)
    (hTrunc : ‖truncatedDistinctMemoryExpression A n B rho theta‖ ≤ U)
    (hCost : CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ V)
    (hGain : 2 ^ ((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) - (B : ℤ)) * V ≤ U) :
    ‖distinctMemoryExpression A n rho theta‖ ≤ 2 * U := by
  have hpow : 0 ≤ (2 : ℝ) ^
      ((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) - (B : ℤ)) :=
    by positivity
  have ht : (2 : ℝ) ^
        (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
        CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n ≤ U := by
    nlinarith
  exact (distinctMemoryExpression_norm_le_cutoff A n B rho v theta CG CE hv hCG hCE hG hE).trans
    ((add_le_add hTrunc ht).trans_eq (by ring))
