/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CoefficientwiseHomogeneous
public import CCDN.Noether.EulerUniversalForms
public import CCDN.Noether.UniversalHomogeneousForm
import CCDN.Noether.EulerPairSpecialization
import CCDN.Noether.UniversalPlaneWitness

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def ambientEulerEntryLinear (R σ : Type*) [CommRing R] (k : ℕ)
    (row : ℕ × ℕ) (col : EulerColumns k) :
    MvPolynomial σ R →ₗ[R] MvPolynomial (PlaneParameters σ) R :=
  ((eulerCoefficientEntryLinear (R := MvPolynomial (PlaneParameters σ) R) k row col).restrictScalars R).comp
    (universalPlanePolynomialLinear R σ)

lemma ambientEulerEntryLinear_apply {R σ : Type*} [CommRing R] (k : ℕ)
    (row : ℕ × ℕ) (col : EulerColumns k) (f : MvPolynomial σ R) :
    ambientEulerEntryLinear R σ k row col f =
      eulerClosedFormCoefficientMatrix k (universalPlanePolynomial f) row col := rfl

lemma ambientEulerEntryLinear_map {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ) (row : ℕ × ℕ) (col : EulerColumns k) (f : MvPolynomial σ R) :
    ambientEulerEntryLinear S σ k row col (MvPolynomial.map φ f) =
      MvPolynomial.map φ (ambientEulerEntryLinear R σ k row col f) := by
  simp only [ambientEulerEntryLinear_apply, universalPlanePolynomial_map]
  exact (congrFun (congrFun (eulerClosedFormCoefficientMatrix_map (MvPolynomial.map φ) k (universalPlanePolynomial f)) row) col).symm

def ambientNoetherParameterMinor (σ : Type*) [Fintype σ] [DecidableEq σ]
    (k : ℕ) (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ) (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) :
    MvPolynomial (PlaneParameters σ) (MvPolynomial (Sym σ (k + 2)) ℤ) :=
  ((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial (universalHomogeneousForm σ (k + 2)))).submatrix rows cols).det

def ambientNoetherForm (σ : Type*) [Fintype σ] [DecidableEq σ]
    (k : ℕ) (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ)
    (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) (m : PlaneParameters σ →₀ ℕ) :
    MvPolynomial (Sym σ (k + 2)) ℤ :=
  (ambientNoetherParameterMinor σ k rows cols).coeff m

theorem ambientNoetherForm_homogeneous (σ : Type*) [Fintype σ] [DecidableEq σ]
    (k : ℕ) (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ)
    (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) (m : PlaneParameters σ →₀ ℕ) :
    (ambientNoetherForm σ k rows cols m).IsHomogeneous ((k + 2) ^ 2 - 1) :=
  CoefficientwiseHomogeneous.det _ (fun i j => by
    change CoefficientwiseHomogeneous (ambientEulerEntryLinear _ σ k (rows i) (cols j) (universalHomogeneousForm σ (k + 2))) 1
    rw [universalHomogeneousForm_linear_expansion, map_sum]
    apply CoefficientwiseHomogeneous.sum
    intro t _
    rw [map_smul, ambientEulerEntryLinear_map, smul_eq_C_mul]
    simpa only [add_zero] using (CoefficientwiseHomogeneous.C_of_isHomogeneous (isHomogeneous_X ℤ t)).mul
      (CoefficientwiseHomogeneous.map_C (ambientEulerEntryLinear ℤ σ k (rows i) (cols j)
        (monomial (homogeneousCoefficientExponent σ (k + 2) t) (1 : ℤ))))) m

theorem ambientNoetherForm_specialize {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (f : MvPolynomial σ R) (hf : f.IsHomogeneous (k + 2))
    (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ)
    (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) (m : PlaneParameters σ →₀ ℕ) :
    homogeneousCoefficientSpecialization (k + 2) f (ambientNoetherForm σ k rows cols m) =
      (((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial f)).submatrix rows cols).det).coeff m := by
  have hm : MvPolynomial.map (homogeneousCoefficientSpecialization (k + 2) f)
      (ambientNoetherParameterMinor σ k rows cols) =
      ((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial f)).submatrix rows cols).det := by
    rw [ambientNoetherParameterMinor, eulerClosedForm_minor_map, ← universalPlanePolynomial_map,
      universalHomogeneousForm_specialize _ f hf]
  rw [← hm, coeff_map]; rfl

end
end CCDN
