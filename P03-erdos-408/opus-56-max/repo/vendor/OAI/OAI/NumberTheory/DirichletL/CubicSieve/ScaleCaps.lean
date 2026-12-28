module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.CommonMasks
public import OAI.NumberTheory.DirichletL.Eisenstein.QuotientTopology

public section

namespace OAI

open MulChar Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace CanonicalQuadraticSieve

open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson

theorem coprime_pair_error_energy {n : Type} [Fintype n]
    (cols : n → Ideal O) (a : n → ℂ) (E) (hE : 0≤E)
    (error : n → n → ℂ) (herr : ∀ j k, ‖error j k‖≤E) :
    ‖∑ j, ∑ k, if IsCoprime (cols j) (cols k) then star (a j)*a k*error j k else 0‖ ≤
      (Fintype.card n:ℝ)*E*∑ j, ‖a j‖^2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun _ => 1)
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  calc
    _ ≤ ∑ j, ∑ k, ‖if IsCoprime (cols j) (cols k) then star (a j)*a k*error j k else 0‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · simp only [norm_mul,norm_star]
        exact mul_le_mul_of_nonneg_left (herr j k) (by positivity)
      · simp only [norm_zero]
        positivity
    _ = _ := by
        simp only [pow_two,Finset.sum_mul,Finset.mul_sum,mul_assoc]
        apply Finset.sum_congr rfl
        grind
    _ ≤ _ := mul_le_mul_of_nonneg_right hcs hE
    _ = _ := by ring
