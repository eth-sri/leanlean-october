/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateCoefficientMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import CCDN.Noether.BivariateFactorForms

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix

def bivariateMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    R[X][X] →+* S[X][X] := Polynomial.mapRingHom (Polynomial.mapRingHom φ)

@[simp]
lemma bivariateMap_coeff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R[X][X]) (i j : ℕ) :
    ((bivariateMap φ f).coeff i).coeff j = φ ((f.coeff i).coeff j) := by simp [bivariateMap]

lemma bivariateMap_derivative {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R[X][X]) :
    bivariateMap φ f.derivative = (bivariateMap φ f).derivative :=
  (Polynomial.derivative_map _ _).symm

lemma bivariateMap_coefficientDerivative {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R[X][X]) :
    bivariateMap φ ((bivariateCoefficientDerivative R) f) =
      (bivariateCoefficientDerivative S) (bivariateMap φ f) := by
  ext i; simp [bivariateMap, Polynomial.derivative_map]

lemma bivariateMap_closedFormOperator {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R[X][X]) (u : R[X][X] × R[X][X]) :
    bivariateMap φ (closedFormOperator f u) =
      closedFormOperator (bivariateMap φ f) (bivariateMap φ u.1, bivariateMap φ u.2) := by
  change bivariateMap φ (_ - _ - _ + _) = _
  simp only [map_add, map_sub, map_mul, bivariateMap_coefficientDerivative,
    bivariateMap_derivative, closedFormOperator, LinearMap.coe_mk, AddHom.coe_mk]

theorem closedFormCoefficientMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (f : R[X][X]) :
    (closedFormCoefficientMatrix d f).map φ = closedFormCoefficientMatrix d (bivariateMap φ f) := by
  classical
  ext i j
  change φ (((closedFormOperator f (closedFormPair R d (Pi.single j 1))).coeff i.1).coeff i.2) = _
  rw [← bivariateMap_coeff, bivariateMap_closedFormOperator]
  suffices hp : (bivariateMap φ (closedFormPair R d (Pi.single j 1)).1,
      bivariateMap φ (closedFormPair R d (Pi.single j 1)).2) = closedFormPair S d (Pi.single j 1) by
    rw [hp]; rfl
  exact Prod.ext
    (by simp [closedFormPair, bivariateGridPolynomial, bivariateMap, Pi.single_apply])
    (by simp [closedFormPair, bivariateGridPolynomial, bivariateMap, Pi.single_apply])

def InBivariateGrid {R : Type*} [CommRing R] (d : ℕ) (f : R[X][X]) : Prop :=
  ∀ i j, d ≤ i ∨ d ≤ j → (f.coeff i).coeff j = 0

lemma bivariateGridPolynomial_coeff_zero {R : Type*} [CommRing R] (d : ℕ)
    (v : BivariateGrid d → R) (i j : ℕ) (h : d ≤ i ∨ d ≤ j) :
    ((bivariateGridPolynomial R d v).coeff i).coeff j = 0 := by
  classical
  simp only [bivariateGridPolynomial, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [coeff_monomial]; split_ifs with he
  · rw [coeff_monomial, ite_eq_right]; omega
  · simp

theorem bivariateGridPolynomial_reconstruct {R : Type*} [CommRing R]
    (d : ℕ) (f : R[X][X]) (hf : InBivariateGrid d f) :
    bivariateGridPolynomial R d (fun i => (f.coeff i.1.val).coeff i.2.val) = f := by
  ext i j
  by_cases hi : i < d
  · by_cases hj : j < d
    · exact bivariateGridPolynomial_coeff _ ⟨i, hi⟩ ⟨j, hj⟩
    · rw [bivariateGridPolynomial_coeff_zero d _ i j (Or.inr (by omega)), hf i j (Or.inr (by omega))]
  · rw [bivariateGridPolynomial_coeff_zero d _ i j (Or.inl (by omega)), hf i j (Or.inl (by omega))]

lemma closedFormOperator_gradient {F : Type*} [Field F] (f : F[X][X]) :
    closedFormOperator f (f.derivative, (bivariateCoefficientDerivative F) f) = 0 := by
  change (bivariateCoefficientDerivative F) f.derivative * f -
    f.derivative * (bivariateCoefficientDerivative F) f -
    ((bivariateCoefficientDerivative F) f).derivative * f +
    (bivariateCoefficientDerivative F) f * f.derivative = 0
  rw [derivative_bivariateCoefficientDerivative]; ring

theorem closedForm_rank_drop_of_two_forms {F : Type*} [Field F]
    (d : ℕ) (f : F[X][X]) (u w : F[X][X] × F[X][X])
    (hu₁ : InBivariateGrid d u.1) (hu₂ : InBivariateGrid d u.2)
    (hw₁ : InBivariateGrid d w.1) (hw₂ : InBivariateGrid d w.2)
    (hu : closedFormOperator f u = 0) (hw : closedFormOperator f w = 0)
    (hu0 : u ≠ 0) (hind : ∀ a : F, a • u ≠ w) :
    (closedFormCoefficientMatrix d f).rank + 2 ≤ 2 * d ^ 2 := by
  let v := Sum.elim (fun i : BivariateGrid d => (u.1.coeff i.1.val).coeff i.2.val)
    (fun i : BivariateGrid d => (u.2.coeff i.1.val).coeff i.2.val)
  let z := Sum.elim (fun i : BivariateGrid d => (w.1.coeff i.1.val).coeff i.2.val)
    (fun i : BivariateGrid d => (w.2.coeff i.1.val).coeff i.2.val)
  have hv : closedFormPair F d v = u :=
    Prod.ext (bivariateGridPolynomial_reconstruct d u.1 hu₁) (bivariateGridPolynomial_reconstruct d u.2 hu₂)
  have hz : closedFormPair F d z = w :=
    Prod.ext (bivariateGridPolynomial_reconstruct d w.1 hw₁) (bivariateGridPolynomial_reconstruct d w.2 hw₂)
  let V := (closedFormCoefficientMatrix d f).mulVecLin.ker
  let v' : V := ⟨v, (closedFormCoefficientMatrix_kernel d f v).mpr (hv.symm ▸ hu)⟩
  let z' : V := ⟨z, (closedFormCoefficientMatrix_kernel d f z).mpr (hz.symm ▸ hw)⟩
  have hv0 : v' ≠ 0 := fun hh => hu0 (by rw [← hv, show v = v'.1 from rfl, hh, Submodule.coe_zero, map_zero])
  have hi : LinearIndependent F ![v', z'] := (LinearIndependent.pair_iff' hv0).mpr fun a ha =>
    hind a (by rw [← hv, ← hz, ← (closedFormPair F d).map_smul, show a • v = (a • v').1 from rfl, ha])
  have hdim : 2 ≤ Module.finrank F V := by simpa using hi.fintype_card_le_finrank
  have he := (closedFormCoefficientMatrix d f).mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank F (ClosedFormColumns d → F) = 2 * d ^ 2 by
    simp [ClosedFormColumns, BivariateGrid, pow_two, two_mul]] at he
  change (closedFormCoefficientMatrix d f).rank + Module.finrank F V = _ at he; omega

end
end CCDN
