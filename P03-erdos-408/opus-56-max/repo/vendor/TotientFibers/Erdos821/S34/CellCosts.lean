module

public import Erdos821.S34.CellSup
public import Erdos821.S34.OwnedLeafProofs

public section

namespace Erdos821.S34Core

open Blueprint.Analytic

variable (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ) (h ξ : ℝ)

theorem kernel_log_localization (hh : 0 < h) (D X)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    |Real.log D - Real.log X| < h := by
  have heq : cell h D = cell h X := by
    unfold cellKernel at hne
    split_ifs at hne with hc
    · exact hc.1
    · exact False.elim (hne rfl)
  have hDlo := Int.floor_le (Real.log D / h)
  have hDhi := Int.lt_floor_add_one (Real.log D / h)
  change ⌊Real.log D / h⌋ = ⌊Real.log X / h⌋ at heq
  rw [heq] at hDlo hDhi
  have hDlo' := (le_div_iff₀ hh).mp hDlo
  have hDhi' := (div_lt_iff₀ hh).mp hDhi
  have hXlo' := (le_div_iff₀ hh).mp (Int.floor_le (Real.log X / h))
  have hXhi' := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (Real.log X / h))
  grind

theorem kernel_l1_bound (hξ : 0 < ξ) (X) :
    ∑ D : Tuple G k, tupleWeight G k D * ‖cellKernel G k Q h ξ (product G k D) X‖ ≤
      Q ^ 2 := by
  let ν := cellMass G k h (cell h X)
  have hw (D : Tuple G k) : 0 ≤ tupleWeight G k D :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k D
  by_cases hret : ξ ≤ ν
  · have hν := hξ.trans_le hret
    have hpoint (D : Tuple G k) :
        ‖cellKernel G k Q h ξ (product G k D) X‖ ≤
          if cell h (product G k D) = cell h X then Q ^ 2 / ν else 0 := by
      by_cases hm : cell h (product G k D) = cell h X
      · rw [ite_eq_left hm, show cellKernel G k Q h ξ (product G k D) X = cellKernel G k Q h ν (product G k D) X by simp [cellKernel, hm, show ξ ≤ cellMass G k h (cell h X) from hret, ν]]
        exact cell_kernel_sup_proof G k Q h ν hν (product G k D) X
      · simp [cellKernel, hm]
    calc
      _ ≤ _ :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hpoint D) (hw D)
      _ = _ := by
        dsimp [ν, cellMass]
        rw [Finset.mul_sum]
        grind
      _ = _ := div_mul_cancel₀ _ hν.ne'
  · have hz (D : Tuple G k) : cellKernel G k Q h ξ (product G k D) X = 0 := by
      simp only [cellKernel]
      grind
    simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero]
    positivity
