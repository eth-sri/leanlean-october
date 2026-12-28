import GS.Refl
open Matrix
namespace GS
open UnitaryGeometry

section
variable {𝕜 : Type*} [RCLike 𝕜]
variable {k b : ℕ}
/-- the blocks of a matrix with consecutive equal block sizes -/
def blk (M : Matrix (Fin (k*b)) (Fin (k*b)) 𝕜) (i j : Fin k) : Matrix (Fin b) (Fin b) 𝕜 := of fun r s => M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s))

theorem blk_mul (M N : Matrix (Fin (k*b)) (Fin (k*b)) 𝕜) (i j) : blk (M * N) i j = ∑ l, blk M i l * blk N l j := by
  ext r s
  simp [blk, mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]

theorem blk_one (i j) : blk (1 : Matrix (Fin (k*b)) (Fin (k*b)) 𝕜) i j = if i = j then 1 else 0 := by
  ext r s
  split_ifs with h <;> simp [blk, one_apply, h]
end

theorem unit_map {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ} : X.map Complex.ofReal ∈ unitary (Matrix n n ℂ) ↔ X ∈ unitary _ := by
  have h (A : Matrix n n ℝ) : A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := rfl
  have h' : star (X.map Complex.ofReal) = (star X).map Complex.ofReal := by ext; simp
  rw [Unitary.mem_iff, Unitary.mem_iff, h', h, h, ← map_mul, ← map_mul, ← map_one Complex.ofRealHom.mapMatrix]
  have : Function.Injective (Complex.ofRealHom.mapMatrix (m := n)) := Matrix.map_injective Complex.ofReal_injective
  rw [this.eq_iff, this.eq_iff]

theorem bd_exp {𝕜 : Type*} [RCLike 𝕜] {B : Matrix (Fin 6) (Fin 6) 𝕜} (h : Sp (·.1 / 2) B) : B = !![B 0 0, B 0 1, 0, 0, 0, 0; B 1 0, B 1 1, 0, 0, 0, 0; 0, 0, B 2 2, B 2 3, 0, 0; 0, 0, B 3 2, B 3 3, 0, 0; 0, 0, 0, 0, B 4 4, B 4 5; 0, 0, 0, 0, B 5 4, B 5 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h _ _ (by decide)

set_option maxHeartbeats 1000000 in
theorem core {P B₂ B₃ : CMat 6} (hP : P = fun i j => (M4.P i j : ℂ)) (s₂ : Sp (·.1 / 2) B₂) (s₃ : Sp (·.1 / 2) B₃) :
    P * B₃ * P * B₂ * P =
    !![B₃ 0 0 * B₂ 0 0, B₃ 0 1 * B₂ 2 3, B₃ 0 0 * B₂ 0 1, 0, B₃ 0 1 * B₂ 2 2, 0;
      B₃ 2 3 * B₂ 1 0, 0, B₃ 2 3 * B₂ 1 1, B₃ 2 2 * B₂ 4 4, 0, B₃ 2 2 * B₂ 4 5;
      0, B₃ 4 4 * B₂ 3 3, 0, B₃ 4 5 * B₂ 5 4, B₃ 4 4 * B₂ 3 2, B₃ 4 5 * B₂ 5 5;
      B₃ 1 0 * B₂ 0 0, B₃ 1 1 * B₂ 2 3, B₃ 1 0 * B₂ 0 1, 0, B₃ 1 1 * B₂ 2 2, 0;
      B₃ 3 3 * B₂ 1 0, 0, B₃ 3 3 * B₂ 1 1, B₃ 3 2 * B₂ 4 4, 0, B₃ 3 2 * B₂ 4 5;
      0, B₃ 5 4 * B₂ 3 3, 0, B₃ 5 5 * B₂ 5 4, B₃ 5 4 * B₂ 3 2, B₃ 5 5 * B₂ 5 5] := by
  have hP : P = !![1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, M4.P]
  rw [hP, bd_exp s₂, bd_exp s₃]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_six]
end GS
