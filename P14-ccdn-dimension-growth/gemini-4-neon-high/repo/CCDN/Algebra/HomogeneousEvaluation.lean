/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousMonomials
import CCDN.Algebra.RowSelection

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix

lemma homogeneous_eq_sum_coeff {K : Type*} [CommSemiring K] {n M : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous M) :
    f = ∑ j, monomial (homogeneousMonomials n M j) (f.coeff (homogeneousMonomials n M j)) := by
  classical
  ext p; by_cases hp : p.degree = M
  · obtain ⟨j, rfl⟩ := homogeneousMonomials_surjective n M p hp
    simp [coeff_monomial, (homogeneousMonomials_injective n M).eq_iff]
  · rw [hf.coeff_eq_zero hp, coeff_sum]
    exact (Finset.sum_eq_zero fun j _ => by rw [coeff_monomial, ite_eq_right]; exact fun h => hp (h ▸ homogeneousMonomials_degree n M j)).symm

theorem homogeneous_independent_evaluation_rows {n d M t : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hdM : d ≤ M)
    (points : Fin t → (Fin (n + 1) → ℤ)) (hzero : ∀ i, eval (points i) f = 0) :
    ∃ (s : ℕ) (a : Fin s → Fin t), Function.Injective a ∧
      LinearIndependent ℚ ((evaluationMatrix (homogeneousMonomials n M) (points ∘ a)).map ((↑) : ℤ → ℚ)).row ∧
      Submodule.span ℚ (Set.range ((evaluationMatrix (homogeneousMonomials n M) (points ∘ a)).map ((↑) : ℤ → ℚ)).row) =
      Submodule.span ℚ (Set.range ((evaluationMatrix (homogeneousMonomials n M) points).map ((↑) : ℤ → ℚ)).row) ∧
      s < (n + M).choose M := by
  let A := (evaluationMatrix (homogeneousMonomials n M) points).map ((↑) : ℤ → ℚ)
  let F := f * X (0 : Fin (n + 1)) ^ (M - d)
  have hF : F.IsHomogeneous M := by simpa only [Nat.add_sub_of_le hdM] using hf.mul (isHomogeneous_X_pow (0 : Fin (n + 1)) (M - d))
  let v := fun j => F.coeff (homogeneousMonomials n M j)
  have hv : (fun j => (v j : ℚ)) ≠ 0 := fun h => mul_ne_zero hf0 (pow_ne_zero (M - d) (X_ne_zero (0 : Fin (n + 1)))) (by
    change F = 0
    rw [homogeneous_eq_sum_coeff F hF]
    have hz : ∀ j, v j = 0 := fun j => by have hj : (v j : ℚ) = 0 := congrFun h j; exact_mod_cast hj
    simp only [show ∀ j, F.coeff (homogeneousMonomials n M j) = 0 from hz, monomial_zero, Finset.sum_const_zero])
  have hkQ : A *ᵥ (fun j => (v j : ℚ)) = 0 := funext fun i => by
    have hi : (evaluationMatrix (homogeneousMonomials n M) points *ᵥ v) i = 0 := by
      rw [← eval_polynomialOfCoefficients, show polynomialOfCoefficients (homogeneousMonomials n M) v = F from (homogeneous_eq_sum_coeff F hF).symm]
      simp only [F, eval_mul, hzero i, zero_mul]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢; exact_mod_cast hi
  obtain ⟨s, a, ha, hlin, hspan, hlt⟩ := exists_independent_spanning_rows_lt A _ hv hkQ
  exact ⟨s, a, ha, hlin, hspan, hlt⟩

end
end CCDN
