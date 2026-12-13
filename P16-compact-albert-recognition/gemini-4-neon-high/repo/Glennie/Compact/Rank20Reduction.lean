module

public import Glennie.Compact.FlowFamily
public import Glennie.Compact.Rank20Certificate
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Glennie.Compact.Rank20

open Glennie.Compact.FlowFamily

noncomputable section
set_option autoImplicit false

theorem toMatrix'_rowLedgerDeriv (T : Fin 3 → Fin 3 → Albert) :
    LinearMap.toMatrix' ((rowLedgerDeriv T : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) :
      (Fin 20 → ℝ) →ₗ[ℝ] (Fin 20 → ℝ)) = Matrix.of (jacobianEntry T) := by
  ext r n
  rw [LinearMap.toMatrix'_apply, Matrix.of_apply, ContinuousLinearMap.coe_coe,
    rowLedgerDeriv_single]

theorem exists_equiv_of_det_ne_zero (T : Fin 3 → Fin 3 → Albert)
    (h : (Matrix.of (jacobianEntry T)).det ≠ 0) :
    ∃ e : (Fin 20 → ℝ) ≃L[ℝ] (Fin 20 → ℝ),
      (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) = rowLedgerDeriv T := by
  have hdet : (rowLedgerDeriv T).det ≠ 0 := fun h0 =>
    h (by rw [← toMatrix'_rowLedgerDeriv, LinearMap.det_toMatrix']; exact h0)
  exact ⟨(rowLedgerDeriv T).toContinuousLinearEquivOfDetNeZero hdet,
    (rowLedgerDeriv T).coe_toContinuousLinearEquivOfDetNeZero hdet⟩

theorem hasStrictFDerivAt_rowLedger_of_equiv (T : Fin 3 → Fin 3 → Albert)
    (e : (Fin 20 → ℝ) ≃L[ℝ] (Fin 20 → ℝ))
    (he : (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) = rowLedgerDeriv T) :
    HasStrictFDerivAt (rowLedger T) (e : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ)) 0 :=
  he ▸ hasStrictFDerivAt_rowLedger T

end
end Glennie.Compact.Rank20
