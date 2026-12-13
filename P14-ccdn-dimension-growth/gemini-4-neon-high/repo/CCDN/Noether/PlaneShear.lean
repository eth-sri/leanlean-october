/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.VecNotation
import CCDN.Noether.BivariateTotalDegree

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def planeShearHom (R : Type*) [CommRing R] (a : R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0, X 1 + C a * X 0]

lemma planeShearHom_comp {R : Type*} [CommRing R] (a b : R) :
    (planeShearHom R a).comp (planeShearHom R b) = planeShearHom R (a + b) :=
  MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [planeShearHom]; ring

@[simp]
lemma planeShearHom_zero (R : Type*) [CommRing R] : planeShearHom R 0 = AlgHom.id R _ :=
  MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [planeShearHom]

def planeShear (R : Type*) [CommRing R] (a : R) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (planeShearHom R a) (planeShearHom R (-a))
    (by rw [planeShearHom_comp, add_neg_cancel, planeShearHom_zero])
    (by rw [planeShearHom_comp, neg_add_cancel, planeShearHom_zero])

lemma planeShear_totalDegree {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) (f : MvPolynomial (Fin 2) R) : (planeShear R a f).totalDegree = f.totalDegree := by
  have hle (b : R) (g : MvPolynomial (Fin 2) R) : (planeShear R b g).totalDegree ≤ g.totalDegree := by
    classical
    conv_lhs => rw [g.as_sum, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    have hm' : planeShear R b (monomial m (g.coeff m)) = C (g.coeff m) * (X 0) ^ m 0 * (X 1 + C b * X 0) ^ m 1 := by
      change aeval ![X 0, X 1 + C b * X 0] (monomial m _) = _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [algebraMap_eq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hx : (X 1 + C b * X 0 : MvPolynomial (Fin 2) R).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (by simp) (by simpa using totalDegree_mul (C b : MvPolynomial (Fin 2) R) (X 0)))
    have h₁ := totalDegree_mul (C (g.coeff m) : MvPolynomial (Fin 2) R) ((X 0) ^ m 0)
    have h₂ := totalDegree_mul (C (g.coeff m) * (X 0) ^ m 0 : MvPolynomial (Fin 2) R) ((X 1 + C b * X 0) ^ m 1)
    have h₄ : ((X 1 + C b * X 0 : MvPolynomial (Fin 2) R) ^ m 1).totalDegree ≤ m 1 :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) hx)
    simp only [totalDegree_C, totalDegree_X_pow, zero_add] at h₁
    have hs : m.sum (fun _ e => e) = m 0 + m 1 := by conv_lhs => rw [bivariate_exponent_eq m]; exact bivariate_exponent_sum _ _
    have hd := le_totalDegree hm
    rw [hm']; omega
  have h := hle (-a) (planeShear R a f)
  rw [show planeShear R (-a) (planeShear R a f) = f from (planeShear R a).symm_apply_apply f] at h
  exact le_antisymm (hle a f) h

lemma planeShear_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (planeShear R a f) = planeShear S (φ a) (MvPolynomial.map φ f) :=
  RingHom.congr_fun (show (MvPolynomial.map φ).comp (planeShear R a).toRingHom =
      (planeShear S (φ a)).toRingHom.comp (MvPolynomial.map φ) from
    MvPolynomial.ringHom_ext (fun _ => by simp [planeShear, planeShearHom])
      (fun i => by fin_cases i <;> simp [planeShear, planeShearHom])) f

end
end CCDN
