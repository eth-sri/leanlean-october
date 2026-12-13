/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateClosedForms

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix

abbrev BivariateGrid (d : ℕ) := Fin d × Fin d
abbrev ClosedFormColumns (d : ℕ) := BivariateGrid d ⊕ BivariateGrid d

def bivariateGridPolynomial (R : Type*) [CommRing R] (d : ℕ) :
    (BivariateGrid d → R) →ₗ[R] R[X][X] where
  toFun v := ∑ i, monomial i.1.val (monomial i.2.val (v i))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_monomial]

lemma bivariateGridPolynomial_coeff {R : Type*} [CommRing R] {d : ℕ}
    (v : BivariateGrid d → R) (i j : Fin d) :
    ((bivariateGridPolynomial R d v).coeff i.val).coeff j.val = v (i, j) := by
  classical simp [bivariateGridPolynomial, coeff_monomial, Fintype.sum_prod_type, Fin.val_inj]

lemma bivariateGridPolynomial_degree_lt {R : Type*} [CommRing R] {d : ℕ}
    (v : BivariateGrid d → R) : (bivariateGridPolynomial R d v).degree < d := by
  classical
  rw [degree_lt_iff_coeff_zero]; intro n hn
  simp only [bivariateGridPolynomial, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial, ite_eq_right]; omega

def closedFormPair (R : Type*) [CommRing R] (d : ℕ) :
    (ClosedFormColumns d → R) →ₗ[R] R[X][X] × R[X][X] where
  toFun v := (bivariateGridPolynomial R d (fun i => v (.inl i)),
    bivariateGridPolynomial R d (fun i => v (.inr i)))
  map_add' _ _ := Prod.ext ((bivariateGridPolynomial R d).map_add _ _) ((bivariateGridPolynomial R d).map_add _ _)
  map_smul' a _ := Prod.ext ((bivariateGridPolynomial R d).map_smul a _) ((bivariateGridPolynomial R d).map_smul a _)

lemma closedFormPair_injective {R : Type*} [CommRing R] (d : ℕ) :
    Function.Injective (closedFormPair R d) := fun _ _ h => funext fun i => by
  cases i with
  | inl i => simpa only [closedFormPair, LinearMap.coe_mk, AddHom.coe_mk, bivariateGridPolynomial_coeff] using
      congrArg (fun p : R[X][X] => (p.coeff i.1.val).coeff i.2.val) (congrArg Prod.fst h)
  | inr i => simpa only [closedFormPair, LinearMap.coe_mk, AddHom.coe_mk, bivariateGridPolynomial_coeff] using
      congrArg (fun p : R[X][X] => (p.coeff i.1.val).coeff i.2.val) (congrArg Prod.snd h)

def closedFormOperator {R : Type*} [CommRing R] (f : R[X][X]) :
    (R[X][X] × R[X][X]) →ₗ[R] R[X][X] where
  toFun u := (bivariateCoefficientDerivative R) u.1 * f -
    u.1 * (bivariateCoefficientDerivative R) f - u.2.derivative * f + u.2 * f.derivative
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]; ring
  map_smul' a u := by
    change (bivariateCoefficientDerivative R) (a • u.1) * f - (a • u.1) * (bivariateCoefficientDerivative R) f -
      (a • u.2).derivative * f + (a • u.2) * f.derivative = a • _
    rw [(bivariateCoefficientDerivative R).map_smul]
    simp only [derivative_smul, smul_mul_assoc, smul_sub, smul_add]

def bivariateCoefficients (R : Type*) [CommRing R] : R[X][X] →ₗ[R] (ℕ × ℕ → R) where
  toFun f i := (f.coeff i.1).coeff i.2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma bivariateCoefficients_injective {R : Type*} [CommRing R] :
    Function.Injective (bivariateCoefficients R) := fun _ _ h => by ext i j; exact congrFun h (i, j)

def closedFormCoefficientMatrix {R : Type*} [CommRing R] (d : ℕ) (f : R[X][X]) :
    Matrix (ℕ × ℕ) (ClosedFormColumns d) R :=
  LinearMap.toMatrix' ((bivariateCoefficients R).comp ((closedFormOperator f).comp (closedFormPair R d)))

theorem closedFormCoefficientMatrix_kernel {R : Type*} [CommRing R] (d : ℕ) (f : R[X][X])
    (v : ClosedFormColumns d → R) :
    closedFormCoefficientMatrix d f *ᵥ v = 0 ↔ closedFormOperator f (closedFormPair R d v) = 0 := by
  rw [show closedFormCoefficientMatrix d f *ᵥ v = bivariateCoefficients R (closedFormOperator f (closedFormPair R d v)) from
    congrArg (fun u => u v) (Matrix.toLin'_toMatrix' ((bivariateCoefficients R).comp ((closedFormOperator f).comp (closedFormPair R d))))]
  exact bivariateCoefficients_injective.eq_iff' (map_zero _)

end
end CCDN
