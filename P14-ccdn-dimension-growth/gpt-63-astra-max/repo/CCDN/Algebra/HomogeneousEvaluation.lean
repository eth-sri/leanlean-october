/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousMonomials

/-! Homogeneous equations give nonzero relations on the complete
homogeneous evaluation matrix . -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix

/-- A homogeneous polynomial of degree `M` in `n + 1` variables is the sum of its terms over
the degree-`M` monomials enumerated by `homogeneousMonomials n M`. -/
lemma homogeneous_eq_sum_coeff {K : Type*} [CommSemiring K] {n M : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous M) :
    f = ∑ j, monomial (homogeneousMonomials n M j) (f.coeff (homogeneousMonomials n M j)) := by
  ext p
  by_cases hp : p.degree = M
  · obtain ⟨j, rfl⟩ := homogeneousMonomials_surjective n M p hp
    simp [coeff_monomial, (homogeneousMonomials_injective n M).eq_iff]
  · have hc := hf.coeff_eq_zero hp
    simp_all

lemma homogeneous_evaluation_kernel {n M t : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous M)
    (points : Fin t → (Fin (n + 1) → ℤ)) (hzero : ∀ i, eval (points i) f = 0) :
    evaluationMatrix (homogeneousMonomials n M) points *ᵥ
      (fun j => f.coeff (homogeneousMonomials n M j)) = 0 := by
  have he : polynomialOfCoefficients (homogeneousMonomials n M)
      (fun j => f.coeff (homogeneousMonomials n M j)) = f :=
    (homogeneous_eq_sum_coeff f hf).symm
  ext i
  rw [← eval_polynomialOfCoefficients, he]
  exact hzero i

end
end CCDN
