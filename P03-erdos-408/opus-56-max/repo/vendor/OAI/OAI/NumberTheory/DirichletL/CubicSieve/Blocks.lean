module

public import OAI.NumberTheory.DirichletL.CubicSieve.Operator
public import Mathlib.Tactic.Positivity

public section

namespace OAI.SevenEighths.CubicSieve

variable {a b n : Type*} [Fintype a] [Fintype b] [Fintype n]
  [DecidableEq n]

section
variable (A : Matrix a n ℂ)

theorem squaredNorm_nonneg : 0 ≤ squaredNorm A := sq_nonneg _

theorem masked_energy_le (coef phase : n → ℂ)
    (hphase : ∀ j, ‖phase j‖ ≤ 1) :
    ∑ i, ‖∑ j, A i j * (coef j * phase j)‖ ^ 2 ≤
      squaredNorm A * ∑ j, ‖coef j‖ ^ 2 := by
  apply (energy_le_squaredNorm A (fun j => coef j * phase j)).trans
  apply mul_le_mul_of_nonneg_left _ (squaredNorm_nonneg A)
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) (hphase j)

end

theorem cube_family_block_energy_le {c } [Fintype c]
    (A : Matrix a n ℂ) (B : Matrix b n ℂ) (coef : n → ℂ) (mask : c → n → ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ k j, ‖B k j‖ ≤ 1)
    (hmask : ∀ l j, ‖mask l j‖ ≤ 1) :
    ∑ l, ∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * mask l j‖ ^ 2 ≤
      (Fintype.card c : ℝ) *
        min ((Fintype.card b : ℝ) * squaredNorm A)
          ((Fintype.card a : ℝ) * squaredNorm B) * ∑ j, ‖coef j‖ ^ 2 := by
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      exact show ∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * (mask l) j‖ ^ 2 ≤ min ((Fintype.card b : ℝ) * squaredNorm A) ((Fintype.card a : ℝ) * squaredNorm B) * ∑ j, ‖coef j‖ ^ 2 by
          have hleft :
              ∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * (mask l) j‖ ^ 2 ≤
                Fintype.card b * squaredNorm A * ∑ j, ‖coef j‖ ^ 2 := by
            calc
              _ ≤ ∑ k : b, squaredNorm A * ∑ j, ‖coef j‖ ^ 2 := by
                apply Finset.sum_le_sum
                intro k _
                have h := masked_energy_le A coef (fun j => star (B k j) * (mask l) j) (by
                  intro j
                  rw [norm_mul, norm_star]
                  exact (mul_le_mul_of_nonneg_right (hB k j) (norm_nonneg _)).trans (by grind))
                grind
              _ = _ := by simp [mul_assoc]
          have hright :
              ∑ k, ∑ i, ‖∑ j, A i j * star (B k j) * coef j * (mask l) j‖ ^ 2 ≤
                Fintype.card a * squaredNorm B * ∑ j, ‖coef j‖ ^ 2 := by
            rw [Finset.sum_comm]
            calc
              _ ≤ ∑ i : a, squaredNorm (fun k j => star (B k j)) * ∑ j, ‖coef j‖ ^ 2 := by
                apply Finset.sum_le_sum
                intro i _
                have h := masked_energy_le (fun k j => star (B k j)) coef
                  (fun j => A i j * (mask l) j) (by
                    intro j
                    rw [norm_mul]
                    exact (mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)).trans (by grind))
                grind
              _ = _ := by
                rw [show squaredNorm (fun k j => star (B k j)) = squaredNorm B by
                    unfold squaredNorm
                    rw [operator_conjugate_norm]]
                simp [mul_assoc]
          grind
    _ = _ := by simp [mul_assoc]
