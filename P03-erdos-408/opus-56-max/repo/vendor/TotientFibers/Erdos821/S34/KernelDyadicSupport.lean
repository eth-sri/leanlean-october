module

public import Erdos821.S34.KernelTransport
public import Erdos821.S34.ProductSupport

public section

namespace Erdos821.S34Core

open Blueprint.Analytic

variable (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ) (h ξ U : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
include hh hh2

theorem kernel_dyadic_localization
    (D X : ℕ) (hD : 0 < D) (hX : 0 < X)
    (hlo : U ≤ X) (hhi : X ≤ 2 * U)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    U / 2 ≤ D ∧ D ≤ 4 * U := by
  have hloc := abs_lt.mp (kernel_log_localization G k Q h ξ hh D X hne)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hu : Real.log D ≤ Real.log X + Real.log 2 := by linarith
  have hel := Real.exp_le_exp.mpr (show Real.log X - Real.log 2 ≤ Real.log D by linarith)
  have heu := Real.exp_le_exp.mpr hu
  rw [Real.exp_sub, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at hel
  rw [Real.exp_add, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at heu
  grind

theorem transpose_apply_dyadic_support
    (f) (hf : ∀ X, f X ≠ 0 → U ≤ product G k X ∧ product G k X ≤ 2 * U)
    (D) (hne : cellTransposeApply G k Q h ξ f D ≠ 0) :
    U / 2 ≤ product G k D ∧ product G k D ≤ 4 * U := by
  obtain ⟨X, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hF : f X ≠ 0 := by
    grind
  exact kernel_dyadic_localization G k Q h ξ U hh hh2 _ _
    (tuple_product_pos G k D) (tuple_product_pos G k X) (hf X hF).1 (hf X hF).2 (by grind)
