/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateCoefficientMatrix
import CCDN.Noether.ClosedFormHeight
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

def BivariateParameterDegreeBound {K τ : Type*} [CommRing K]
    (f : (MvPolynomial τ K)[X][X]) (D : ℕ) : Prop :=
  ∀ i j, ((f.coeff i).coeff j).totalDegree ≤ D

lemma matrix_det_parameterDegree {K τ ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial τ K)) (D : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card ι * D := by
  classical
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_))
  exact (Finset.sum_le_sum fun i _ => hM (s i) i).trans (by simp)

theorem closedForm_minor_parameterDegree {K τ : Type*} [CommRing K]
    (d r : ℕ) (f : (MvPolynomial τ K)[X][X]) (D : ℕ)
    (hf : BivariateParameterDegreeBound f D)
    (a : Fin r → ℕ × ℕ) (c : Fin r → ClosedFormColumns d) :
    (((closedFormCoefficientMatrix d f).submatrix a c).det).totalDegree ≤ r * D := by
  have hsub {p q : (MvPolynomial τ K)[X][X]} (hp : BivariateParameterDegreeBound p D)
      (hq : BivariateParameterDegreeBound q D) : BivariateParameterDegreeBound (p - q) D := fun i j => by
    simp only [coeff_sub]; exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hp i j) (hq i j))
  have hmul {p : (MvPolynomial τ K)[X][X]} (hp : BivariateParameterDegreeBound p D) (x : K) (m n : ℕ) :
      BivariateParameterDegreeBound (monomial m (monomial n (MvPolynomial.C x)) * p) D := fun i j => by
    rw [coeff_monomial_mul_at]; split_ifs
    · rw [coeff_monomial_mul_at]; split_ifs
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hp (i - m) (j - n))
      · simp
    · simp
  have hdi : BivariateParameterDegreeBound ((bivariateCoefficientDerivative _) f) D := fun i j => by
    rw [coeff_bivariateCoefficientDerivative, coeff_derivative,
      show (j : MvPolynomial τ K) + 1 = MvPolynomial.C ((j : K) + 1) by simp]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa only [MvPolynomial.totalDegree_C, Nat.add_zero] using hf i (j + 1))
  have hdo : BivariateParameterDegreeBound f.derivative D := fun i j => by
    rw [coeff_derivative, show (i : (MvPolynomial τ K)[X]) + 1 = C (MvPolynomial.C ((i : K) + 1)) by simp, coeff_mul_C]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa only [MvPolynomial.totalDegree_C, Nat.add_zero] using hf (i + 1) j)
  simpa only [Fintype.card_fin] using matrix_det_parameterDegree ((closedFormCoefficientMatrix d f).submatrix a c) D
    fun i j => by
      change (((closedFormOperator f (closedFormPair _ d (Pi.single (c j) 1))).coeff (a i).1).coeff (a i).2).totalDegree ≤ _
      cases hcj : c j with
      | inl k =>
        rw [closedFormPair_single_inl]
        change (((((bivariateCoefficientDerivative _) (monomial k.1.val (monomial k.2.val 1))) * f -
          monomial k.1.val (monomial k.2.val 1) * (bivariateCoefficientDerivative _) f -
          (0 : (MvPolynomial τ K)[X][X]).derivative * f + 0 * f.derivative).coeff (a i).1).coeff (a i).2).totalDegree ≤ _
        simp only [map_zero, zero_mul, sub_zero, add_zero, bivariateCoefficientDerivative_monomial, one_mul]
        simpa only [map_natCast, map_one] using (hsub (hmul hf (k.2.val : K) k.1.val (k.2.val - 1))
          (hmul hdi (1 : K) k.1.val k.2.val)) (a i).1 (a i).2
      | inr k =>
        rw [closedFormPair_single_inr]
        change ((((bivariateCoefficientDerivative _) 0 * f - 0 * (bivariateCoefficientDerivative _) f -
          (monomial k.1.val (monomial k.2.val 1)).derivative * f +
          monomial k.1.val (monomial k.2.val 1) * f.derivative).coeff (a i).1).coeff (a i).2).totalDegree ≤ _
        simp only [map_zero, zero_mul, sub_self, zero_sub, bivariate_derivative_monomial, one_mul]
        rw [neg_add_eq_sub]
        simpa only [map_natCast, map_one] using (hsub (hmul hdo (1 : K) k.1.val k.2.val)
          (hmul hf (k.1.val : K) (k.1.val - 1) k.2.val)) (a i).1 (a i).2

end
end CCDN
