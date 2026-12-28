module

public import Erdos821.P4Char.Basic
public import Erdos821.S34.CharacterTasks
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes

public section

namespace Erdos821.S34Core

theorem primitiveCharacterTask_proof : PrimitiveCharacterTask :=
  ⟨Erdos821.P4Char.count_part, Erdos821.P4Char.norm_part⟩

end Erdos821.S34Core

namespace Erdos821.Blueprint.Analytic

theorem cell_kernel_sup_proof : Erdos821.Blueprint.Analytic.cell_kernel_sup_statement := by
  intro G k Q h ξ hξ D X
  have hcount := Erdos821.S34Core.primitiveCharacterTask_proof.1 Q
  have hchar := Erdos821.S34Core.primitiveCharacterTask_proof.2
  unfold cellKernel
  split_ifs with hc
  · have hν := hξ.trans_le hc.2
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            calc
              _ ≤ _ := norm_sum_le _ _
              _ ≤ ∑ _ ∈ primitiveCharacters Q, 1 := by
                apply Finset.sum_le_sum
                intro χ _
                rw [norm_mul, norm_star]
                simpa  using mul_le_mul (hchar Q χ D) (hchar Q χ X)
                  (norm_nonneg _) (by norm_num)
              _ = (primitiveCharacters Q).card := by simp
              _ ≤ Q ^ 2 := by exact_mod_cast hcount) (inv_nonneg.mpr hν.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa  using one_div_le_one_div_of_le hξ hc.2) (sq_nonneg _)
      _ = _ := by ring
  · simp only [norm_zero]
    positivity
