/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.ClosedFormScaling
public import CCDN.Noether.EulerPairBasis
import CCDN.Noether.EulerPairBasisValues
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Module

def eulerCoefficientMonomial (R : Type*) [CommRing R] (d : ℕ) (i : EulerLowIndex d) :
    Polynomial (Polynomial R) :=
  bivariatePolynomialEquiv R (monomial ((Finsupp.degreeLeEquivSym (Fin 2) d).symm i).val 1)

def eulerCoefficientData {R : Type*} [CommRing R] (d : ℕ)
    (f : Polynomial (Polynomial R)) (i : EulerLowIndex d) : R :=
  ((bivariatePolynomialEquiv R).symm f).coeff ((Finsupp.degreeLeEquivSym (Fin 2) d).symm i).val

theorem eulerCoefficientData_reconstruct {R : Type*} [CommRing R] (d : ℕ)
    (f : Polynomial (Polynomial R)) (hf : bivariateTotalDegree f ≤ d) :
    ∑ i, eulerCoefficientData d f i • eulerCoefficientMonomial R d i = f := by
  let u : restrictTotalDegree (Fin 2) R d :=
    ⟨(bivariatePolynomialEquiv R).symm f, (mem_restrictTotalDegree _ _ _).mpr hf⟩
  have hrepr (i : EulerLowIndex d) : (eulerLowBasis R d).repr u i = eulerCoefficientData d f i := by
    classical simp only [eulerLowBasis, u, eulerCoefficientData]; rfl
  have hh := congrArg (fun v : restrictTotalDegree (Fin 2) R d =>
    bivariatePolynomialEquiv R v.val) ((eulerLowBasis R d).sum_repr u)
  simpa only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, hrepr,
    eulerLowBasis_apply, AlgEquiv.apply_symm_apply, eulerCoefficientMonomial, u] using hh

lemma eulerCoefficientMonomial_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (i : EulerLowIndex d) :
    bivariateMap φ (eulerCoefficientMonomial R d i) = eulerCoefficientMonomial S d i := by
  simp only [eulerCoefficientMonomial, bivariatePolynomialEquiv_map, map_monomial, map_one]

def eulerCoefficientEntryLinear {R : Type*} [CommRing R] (k : ℕ)
    (row : ℕ × ℕ) (col : EulerColumns k) : Polynomial (Polynomial R) →ₗ[R] R :=
  (LinearMap.proj row).comp ((bivariateCoefficients R).comp
    ({ toFun := fun f => closedFormOperator f (eulerBivariatePair R k (eulerPairBasis R k col))
       map_add' := fun f g => by simp only [closedFormOperator, LinearMap.coe_mk, AddHom.coe_mk, map_add, mul_add]; ring
       map_smul' := fun a f => closedFormOperator_smul_equation a f _ } :
      Polynomial (Polynomial R) →ₗ[R] Polynomial (Polynomial R)))

end
end CCDN
