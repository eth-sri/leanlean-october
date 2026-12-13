/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.EulerFactorKernel
public import CCDN.Noether.EulerUniversalForms
import CCDN.Noether.EulerPairBasisValues
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

def eulerPolynomialFromCoefficients {R : Type*} [CommRing R]
    (d : ℕ) (c : EulerLowIndex d → R) : R[X][X] :=
  ∑ i, c i • eulerCoefficientMonomial R d i

lemma eulerPolynomialFromCoefficients_degree {R : Type*} [CommRing R]
    (d : ℕ) (c : EulerLowIndex d → R) :
    bivariateTotalDegree (eulerPolynomialFromCoefficients d c) ≤ d := by
  classical
  let u : MvPolynomial.restrictTotalDegree (Fin 2) R d := ∑ i, c i • eulerLowBasis R d i
  rw [show eulerPolynomialFromCoefficients d c = bivariatePolynomialEquiv R u.val by
    simp only [u, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul,
      eulerLowBasis_apply, eulerCoefficientMonomial, eulerPolynomialFromCoefficients]]
  change ((bivariatePolynomialEquiv R).symm (bivariatePolynomialEquiv R u.val)).totalDegree ≤ _
  rw [AlgEquiv.symm_apply_apply]; exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp u.property

private lemma bivariateMap_smul {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (f : R[X][X]) :
    bivariateMap φ (a • f) = φ a • bivariateMap φ f := by
  simp [bivariate_smul_eq_constant_mul, bivariateMap]

abbrev EulerFactorParameters (a b : ℕ) := EulerLowIndex a ⊕ EulerLowIndex b

def genericEulerFactorLeft (a b : ℕ) : (MvPolynomial (EulerFactorParameters a b) ℤ)[X][X] :=
  eulerPolynomialFromCoefficients a (fun i => MvPolynomial.X (Sum.inl i))

def genericEulerFactorRight (a b : ℕ) : (MvPolynomial (EulerFactorParameters a b) ℤ)[X][X] :=
  eulerPolynomialFromCoefficients b (fun i => MvPolynomial.X (Sum.inr i))

def genericEulerFactorSpecialization {R : Type*} [CommRing R] (a b : ℕ)
    (g h : R[X][X]) : MvPolynomial (EulerFactorParameters a b) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (eulerCoefficientData a g) (eulerCoefficientData b h))

lemma genericEulerFactorLeft_specialize {R : Type*} [CommRing R]
    (a b : ℕ) (g h : R[X][X]) (hg : bivariateTotalDegree g ≤ a) :
    bivariateMap (genericEulerFactorSpecialization a b g h) (genericEulerFactorLeft a b) = g := by
  simpa only [genericEulerFactorLeft, eulerPolynomialFromCoefficients, map_sum, bivariateMap_smul,
    eulerCoefficientMonomial_map, genericEulerFactorSpecialization, MvPolynomial.eval₂Hom_X', Sum.elim_inl] using
    eulerCoefficientData_reconstruct a g hg

lemma genericEulerFactorRight_specialize {R : Type*} [CommRing R]
    (a b : ℕ) (g h : R[X][X]) (hh : bivariateTotalDegree h ≤ b) :
    bivariateMap (genericEulerFactorSpecialization a b g h) (genericEulerFactorRight a b) = h := by
  simpa only [genericEulerFactorRight, eulerPolynomialFromCoefficients, map_sum, bivariateMap_smul,
    eulerCoefficientMonomial_map, genericEulerFactorSpecialization, MvPolynomial.eval₂Hom_X', Sum.elim_inr] using
    eulerCoefficientData_reconstruct b h hh

lemma eulerFactorPair_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b : ℕ) (g h : R[X][X]) :
    (bivariateMap φ (eulerFactorPair a b g h).1, bivariateMap φ (eulerFactorPair a b g h).2) =
      eulerFactorPair a b (bivariateMap φ g) (bivariateMap φ h) := by
  simp only [eulerFactorPair, map_sub, bivariateMap_smul, map_natCast, map_mul,
    bivariateMap_derivative, bivariateMap_coefficientDerivative]

theorem genericEulerFactorPair_ne_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    eulerFactorPair a b (genericEulerFactorLeft a b) (genericEulerFactorRight a b) ≠ 0 := fun hz => by
  let φ := genericEulerFactorSpecialization a b (X ^ a : ℚ[X][X]) 1
  have he := eulerFactorPair_map φ a b (genericEulerFactorLeft a b) (genericEulerFactorRight a b)
  have hg : bivariateTotalDegree (X ^ a : ℚ[X][X]) ≤ a := by
    rw [← bivariatePolynomialEquiv_X_zero (R := ℚ), ← map_pow]
    change ((bivariatePolynomialEquiv ℚ).symm (bivariatePolynomialEquiv ℚ (MvPolynomial.X 0 ^ a))).totalDegree ≤ _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.totalDegree_X_pow]
  have hh : bivariateTotalDegree (1 : ℚ[X][X]) ≤ b := by
    simp only [bivariateTotalDegree, map_one, MvPolynomial.totalDegree_one]; omega
  rw [genericEulerFactorLeft_specialize a b _ _ hg, genericEulerFactorRight_specialize a b _ _ hh, hz] at he
  have hfst := congrArg Prod.fst he.symm
  simp only [Prod.fst_zero, map_zero, eulerFactorPair, one_mul, derivative_one, mul_zero, smul_zero, sub_zero] at hfst
  exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Polynomial.derivative_ne_zero.mpr (by simpa only [natDegree_X_pow] using Nat.ne_of_gt ha)) hfst

end
end CCDN
