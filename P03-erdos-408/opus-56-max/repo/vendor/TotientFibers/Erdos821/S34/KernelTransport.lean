module

public import Erdos821.S34.FrameBridge
public import Erdos821.S34.CellCosts

@[expose] public noncomputable section

namespace Erdos821.S34Core

open Blueprint.Analytic

variable (G : PrimeGroups) (k : Fin G.size → ℕ)

section
variable (Q : ℕ) (h ξ : ℝ) (f : Tuple G k → ℂ)

def cellTransposeApply (D)  :=
  expect G k (fun X => cellKernel G k Q h ξ (product G k D) (product G k X) * f X)

theorem cellTransposeApply_eq :
    cellTransposeApply G k Q h ξ f = fun D => star (cellApply G k Q h ξ (fun X => star (f X)) D) := by
  funext D
  simp only [cellTransposeApply, cellApply, expect, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro X _
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    congrArg (fun z => tupleWeight G k X * z * f X) (show star (cellKernel G k Q h ξ (product G k X) (product G k D)) = cellKernel G k Q h ξ (product G k D) (product G k X) by
        by_cases hc : cell h (product G k X) = cell h (product G k D)
        · unfold cellKernel
          rw [hc]
          split_ifs
          · simp [mul_comm]
          · simp
        · simp [cellKernel, hc, Ne.symm hc]).symm

end

theorem tupleNorm_star (f) :
    tupleNorm G k (fun X => star (f X)) = tupleNorm G k f := by
  simp only [tupleNorm, norm_star]
