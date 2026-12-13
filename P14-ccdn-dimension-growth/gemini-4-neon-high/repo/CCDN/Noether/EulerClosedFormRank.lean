/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateTotalDegree
public import CCDN.Noether.EulerClosedForms
public import CCDN.Noether.EulerPairSpace
import CCDN.Noether.ClosedFormScaling
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

def eulerBivariatePair (R : Type*) [CommRing R] (k : ℕ) :
    EulerPairSpace R k →ₗ[R] R[X][X] × R[X][X] :=
  ((bivariatePolynomialEquiv R).toLinearMap.prodMap (bivariatePolynomialEquiv R).toLinearMap).comp
    (eulerPairCoordinates R k)

def eulerClosedFormOperator {R : Type*} [CommRing R] (k : ℕ) (f : R[X][X]) :
    EulerPairSpace R k →ₗ[R] R[X][X] :=
  (closedFormOperator f).comp (eulerBivariatePair R k)

theorem eulerClosedFormOperator_injective_of_constant_leading
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (k : ℕ) (f : F[X][X]) (hf : Irreducible f) (a : F) (ha : a ≠ 0)
    (hl : f.leadingCoeff = C a) (hdeg : f.natDegree = k + 2) :
    Function.Injective (eulerClosedFormOperator k f) := by
  let f' := a⁻¹ • f
  have hm := bivariate_monic_normalize a ha f hl
  have hi := (bivariate_irreducible_smul_iff a⁻¹ (inv_ne_zero ha) f).mpr hf
  have hd : f'.natDegree = k + 2 := by rw [natDegree_smul f (inv_ne_zero ha), hdeg]
  have hzero (u : EulerPairSpace F k) (hu : eulerClosedFormOperator k f' u = 0) : u = 0 := by
    let p := (eulerBivariatePair F k u).1; let q := (eulerBivariatePair F k u).2
    have hdeg_lt (r : F[X][X]) (hr : bivariateTotalDegree r ≤ k + 1) : r.degree < f'.degree := by
      rw [degree_eq_natDegree hi.ne_zero, hd]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast lt_of_le_of_lt ((bivariate_natDegree_le_totalDegree r).trans hr) (by omega))
    have hp := hdeg_lt p (by simpa only [p, eulerBivariatePair, bivariateTotalDegree, LinearMap.comp_apply,
      LinearMap.prodMap_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] using eulerPairCoordinates_fst_degree k u)
    have hq := hdeg_lt q (by simpa only [q, eulerBivariatePair, bivariateTotalDegree, LinearMap.comp_apply,
      LinearMap.prodMap_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] using eulerPairCoordinates_snd_degree k u)
    have hc : bivariateTotalDegree (bivariateEulerContraction F (p, q)) ≤ k + 1 := by
      simp only [p, q, bivariateEulerContraction, eulerBivariatePair, LinearMap.comp_apply,
        LinearMap.prodMap_apply, AlgEquiv.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← bivariatePolynomialEquiv_X_zero, ← bivariatePolynomialEquiv_X_one, ← map_mul, ← map_mul, ← map_add]
      simpa only [bivariateTotalDegree, AlgEquiv.symm_apply_apply] using eulerPairCoordinates_contraction_degree k u
    have he : (bivariateEulerContraction F (p, q)).coeff f'.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := (bivariate_natDegree_le_totalDegree _).trans hc; omega)
    obtain ⟨hp0, hq0⟩ := bivariate_euler_closed_form_eq_zero f' p q hi hm (by omega) hp hq hu he
    exact eulerPairCoordinates_injective k (Prod.ext
      ((bivariatePolynomialEquiv F).injective (by simpa [p, eulerBivariatePair] using hp0))
      ((bivariatePolynomialEquiv F).injective (by simpa [q, eulerBivariatePair] using hq0)))
  intro u v huv
  refine sub_eq_zero.mp (hzero (u - v) ?_)
  change closedFormOperator (a⁻¹ • f) (eulerBivariatePair F k (u - v)) = 0
  rw [closedFormOperator_smul_equation, map_sub, map_sub, show closedFormOperator f (eulerBivariatePair F k u) =
    closedFormOperator f (eulerBivariatePair F k v) from huv, sub_self, smul_zero]

end
end CCDN
