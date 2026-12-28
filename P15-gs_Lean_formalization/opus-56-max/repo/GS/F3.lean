import GS.F2
open Matrix
namespace GS
open UnitaryGeometry

/-- squared entry sizes of a 2×2-block-diagonal unitary matrix -/
theorem sizes {B : CMat 6} (h : Sp (·.1 / 2) B) (u : B ∈ unitary _) : ∃ X Y Z : ℝ, (0 ≤ X ∧ X ≤ 1) ∧ (0 ≤ Y ∧ Y ≤ 1) ∧ (0 ≤ Z ∧ Z ≤ 1) ∧
    (‖B 0 0‖ ^ 2 = X ∧ ‖B 0 1‖ ^ 2 = 1 - X ∧ ‖B 1 0‖ ^ 2 = 1 - X ∧ ‖B 1 1‖ ^ 2 = X) ∧
    (‖B 2 2‖ ^ 2 = Y ∧ ‖B 2 3‖ ^ 2 = 1 - Y ∧ ‖B 3 2‖ ^ 2 = 1 - Y ∧ ‖B 3 3‖ ^ 2 = Y) ∧
    ‖B 4 4‖ ^ 2 = Z ∧ ‖B 4 5‖ ^ 2 = 1 - Z ∧ ‖B 5 4‖ ^ 2 = 1 - Z ∧ ‖B 5 5‖ ^ 2 = Z := by
  have r i : ∑ j, ‖B i j‖ ^ 2 = 1 := by
    have := congr($((Unitary.mem_iff.1 u).2) i i)
    simp [mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    exact_mod_cast this
  have c j : ∑ i, ‖B i j‖ ^ 2 = 1 := by
    have := congr($((Unitary.mem_iff.1 u).1) j j)
    simp [mul_apply, Complex.conj_mul'] at this
    exact_mod_cast this
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3; have r4 := r 4; have r5 := r 5
  have c0 := c 0; have c2 := c 2; have c4 := c 4
  rw [bd_exp h] at r0 r1 r2 r3 r4 r5 c0 c2 c4
  simp [Fin.sum_univ_six] at r0 r1 r2 r3 r4 r5 c0 c2 c4
  refine ⟨‖B 0 0‖ ^ 2, ‖B 2 2‖ ^ 2, ‖B 4 4‖ ^ 2, ?_⟩
  and_intros <;> first | positivity | linarith [sq_nonneg ‖B 0 1‖, sq_nonneg ‖B 2 3‖, sq_nonneg ‖B 4 5‖]

theorem no_table {X Y Z U V W : ℝ} (hX : 0 ≤ X ∧ X ≤ 1) (hY : 0 ≤ Y ∧ Y ≤ 1) (hV : 0 ≤ V ∧ V ≤ 1) (hW : 0 ≤ W ∧ W ≤ 1)
    (h00 : (1 - X) * (1 - V) * (1 - Y) * (1 - U) = 27 / 128) (h02 : (1 - X) * V * Y * (1 - W) = 18 / 128) (h10 : Z * V * (1 - X) * U = 27 / 128)
    (h11 : (1 - Z) * (1 - W) * (1 - X) * (1 - U) = 18 / 128) (h21 : Y * U * Z * (1 - W) = 27 / 128) (h22 : (1 - Y) * (1 - W) * (1 - Z) * (1 - V) = 27 / 128) : False := by
  have a : ((1 - X) * V) ^ 2 = (3 / 8) ^ 2 := by linear_combination -(128 / 27) * ((1 - X) * V) ^ 2 * h21 + (128 / 27) * ((1 - X) * V * Y * (1 - W)) * h10 + h02
  have b : (Y * (1 - W)) ^ 2 = (3 / 8) ^ 2 := by linear_combination -(128 / 27) * (Y * (1 - W)) ^ 2 * h10 + (128 / 27) * ((1 - X) * V * Y * (1 - W)) * h21 + h02
  have c : ((1 - V) * (1 - Y)) ^ 2 = (9 / 16) ^ 2 := by linear_combination -(128 / 18) * ((1 - V) * (1 - Y)) ^ 2 * h11 + (128 / 18) * ((1 - X) * (1 - V) * (1 - Y) * (1 - U)) * h22 + (27 / 18) * h00
  have nn {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ 1 - x := by linarith [h.2]
  rw [sq_eq_sq₀ (by have := nn hX; have := hV.1; positivity) (by norm_num)] at a
  rw [sq_eq_sq₀ (by have := nn hW; have := hY.1; positivity) (by norm_num)] at b
  rw [sq_eq_sq₀ (by have := nn hV; have := nn hY; positivity) (by norm_num)] at c
  nlinarith [mul_nonneg hX.1 hV.1, mul_nonneg hY.1 hW.1]
end GS
