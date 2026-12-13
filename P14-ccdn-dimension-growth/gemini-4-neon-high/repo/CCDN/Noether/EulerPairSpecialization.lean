/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.EulerPairBasis
import CCDN.Noether.EulerPairBasisValues
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Module

lemma eulerPairCoordinates_basis_left {R : Type*} [CommRing R] (k : ℕ) (i : EulerLowIndex k) :
    eulerPairCoordinates R k (eulerPairBasis R k (.inl i)) =
      (monomial ((Finsupp.degreeLeEquivSym (Fin 2) k).symm i).val 1, 0) := by
  simp [eulerPairCoordinates, eulerPairBasis, Basis.prod_apply, eulerLowBasis_apply]

lemma eulerPairCoordinates_basis_right {R : Type*} [CommRing R] (k : ℕ) (i : EulerLowIndex k) :
    eulerPairCoordinates R k (eulerPairBasis R k (.inr (.inl i))) =
      (0, monomial ((Finsupp.degreeLeEquivSym (Fin 2) k).symm i).val 1) := by
  simp [eulerPairCoordinates, eulerPairBasis, Basis.prod_apply, eulerLowBasis_apply]

lemma eulerPairCoordinates_basis_radial {R : Type*} [CommRing R] (k : ℕ) (i : EulerTopIndex k) :
    eulerPairCoordinates R k (eulerPairBasis R k (.inr (.inr i))) =
      (X 1 * monomial ((degreeEqEquivSym (Fin 2) k).symm i).val 1,
        -(X 0 * monomial ((degreeEqEquivSym (Fin 2) k).symm i).val 1)) := by
  simp [eulerPairCoordinates, eulerPairBasis, Basis.prod_apply, eulerTopBasis_apply]

theorem eulerClosedFormCoefficientMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ) (f : Polynomial (Polynomial R)) :
    (eulerClosedFormCoefficientMatrix k f).map φ = eulerClosedFormCoefficientMatrix k (bivariateMap φ f) := by
  ext i j
  change φ (((closedFormOperator f (eulerBivariatePair R k (eulerPairBasis R k j))).coeff i.1).coeff i.2) = _
  rw [← bivariateMap_coeff, bivariateMap_closedFormOperator]
  have hc : (map φ (eulerPairCoordinates R k (eulerPairBasis R k j)).1,
      map φ (eulerPairCoordinates R k (eulerPairBasis R k j)).2) =
      eulerPairCoordinates S k (eulerPairBasis S k j) := by
    rcases j with j | j | j
    · rw [eulerPairCoordinates_basis_left, eulerPairCoordinates_basis_left]; simp
    · rw [eulerPairCoordinates_basis_right, eulerPairCoordinates_basis_right]; simp
    · rw [eulerPairCoordinates_basis_radial, eulerPairCoordinates_basis_radial]; simp
  have hb : (bivariateMap φ (eulerBivariatePair R k (eulerPairBasis R k j)).1,
      bivariateMap φ (eulerBivariatePair R k (eulerPairBasis R k j)).2) =
      eulerBivariatePair S k (eulerPairBasis S k j) := by
    simp only [eulerBivariatePair, LinearMap.comp_apply, LinearMap.prodMap_apply,
      AlgEquiv.toLinearMap_apply, bivariatePolynomialEquiv_map]
    exact Prod.ext (congrArg (bivariatePolynomialEquiv S) (congrArg Prod.fst hc))
      (congrArg (bivariatePolynomialEquiv S) (congrArg Prod.snd hc))
  rw [hb]; rfl

theorem eulerClosedForm_minor_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k r : ℕ) (f : Polynomial (Polynomial R))
    (a : Fin r → ℕ × ℕ) (c : Fin r → EulerColumns k) :
    φ (((eulerClosedFormCoefficientMatrix k f).submatrix a c).det) =
      ((eulerClosedFormCoefficientMatrix k (bivariateMap φ f)).submatrix a c).det := by
  rw [φ.map_det]
  change (((eulerClosedFormCoefficientMatrix k f).map φ).submatrix a c).det = _
  rw [eulerClosedFormCoefficientMatrix_map]

end
end CCDN
