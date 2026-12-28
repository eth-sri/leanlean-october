import GS.Topo
open Matrix NormedSpace
namespace GS
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem exp_unit {X : Matrix n n 𝕜} (h : star X = -X) : exp X ∈ unitary _ := by
  have h : star (exp X) = (exp X)⁻¹ := by rw [star_eq_conjTranspose, ← exp_conjTranspose, ← Matrix.exp_neg, ← h]; rfl
  have := (isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp X)
  exact Unitary.mem_iff.2 ⟨h ▸ nonsing_inv_mul _ this, h ▸ mul_nonsing_inv _ this⟩

open scoped Matrix.Norms.Operator in
theorem exp_aux : Continuous (exp : Matrix n n 𝕜 → _) ∧ HasFDerivAt (exp : Matrix n n 𝕜 → _) (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)) 0 :=
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n 𝕜)
  ⟨exp_continuous, hasFDerivAt_exp_zero⟩

theorem exp_facts : Continuous (exp : Matrix n n 𝕜 → _) ∧ HasFDerivAt (exp : Matrix n n 𝕜 → _) (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)) 0 := exp_aux
end GS
